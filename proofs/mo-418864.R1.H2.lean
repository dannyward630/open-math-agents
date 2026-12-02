import OMAReductions.R_mo_418864_R1
import Mathlib

/-!
Proof of `mo-418864.R1.H2`: lifting a multiplicative congruence `a ^ k ≡ b [ZMOD p ^ s]`
to `a ^ k' ≡ b [ZMOD p ^ m]` for every `m`, under the exact `p`-adic order hypothesis
`v_p(a ^ (p - 1) - 1) = s` with odd prime `p > 2` and `s > 0`.
-/

namespace OMA.Mo418864R1H2

private lemma pow_exact_step {p n : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hn : 0 < n)
    {y u : ℤ} (hu : ¬ (p : ℤ) ∣ u) (hy : y = 1 + u * (p : ℤ) ^ n) :
    ∃ u' : ℤ, ¬ (p : ℤ) ∣ u' ∧ y ^ p = 1 + u' * (p : ℤ) ^ (n + 1) := by
  let P : ℤ := (p : ℤ) ^ n
  let f : ℕ → ℤ := fun r => (u * P) ^ r * (1 : ℤ) ^ (p - r) * (p.choose r : ℤ)
  have hbin : y ^ p = ∑ r ∈ Finset.range (p + 1), f r := by
    rw [hy, add_comm 1 (u * P), add_pow]
  have hsplit1 : ∑ r ∈ Finset.range (p + 1), f r =
      (∑ r ∈ Finset.range p, f (r + 1)) + f 0 :=
    Finset.sum_range_succ' f p
  have hsplit2 : ∑ r ∈ Finset.range p, f (r + 1) =
      (∑ r ∈ Finset.range (p - 1), f (r + 2)) + f 1 := by
    conv_lhs => rw [show p = (p - 1) + 1 by omega]
    exact Finset.sum_range_succ' (fun r => f (r + 1)) (p - 1)
  have hf0 : f 0 = 1 := by simp [f]
  have hf1 : f 1 = u * (p : ℤ) ^ (n + 1) := by
    simp [f, P, pow_succ]
    ring
  have hdvd_tail : (p : ℤ) ^ (n + 2) ∣ ∑ r ∈ Finset.range (p - 1), f (r + 2) := by
    refine Finset.dvd_sum fun r hr => ?_
    have hr_lt : r < p - 1 := Finset.mem_range.mp hr
    have hk_le : r + 2 ≤ p := by omega
    have hk_ge : 2 ≤ r + 2 := by omega
    simp only [f, one_pow, mul_one]
    rcases eq_or_lt_of_le hk_le with hkp | hlt
    · rw [hkp]
      have hdvd_p : (p : ℤ) ^ (n + 2) ∣ P ^ p := by
        change (p : ℤ) ^ (n + 2) ∣ ((p : ℤ) ^ n) ^ p
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by nlinarith)
      exact dvd_mul_of_dvd_left (by rw [mul_pow]; exact dvd_mul_of_dvd_right hdvd_p _) _
    · have hch : (p : ℤ) ∣ (p.choose (r + 2) : ℤ) := by
        exact_mod_cast hp.dvd_choose_self (by omega) hlt
      have hP2 : (p : ℤ) ^ (2 * n) ∣ P ^ (r + 2) := by
        change (p : ℤ) ^ (2 * n) ∣ ((p : ℤ) ^ n) ^ (r + 2)
        rw [← pow_mul]
        exact pow_dvd_pow (p : ℤ) (by nlinarith : 2 * n ≤ n * (r + 2))
      have hmul : (p : ℤ) ^ (2 * n + 1) ∣ (u * P) ^ (r + 2) * (p.choose (r + 2) : ℤ) := by
        rw [pow_succ, mul_pow]
        refine mul_dvd_mul ?_ hch
        exact dvd_mul_of_dvd_right hP2 _
      exact (pow_dvd_pow (p : ℤ) (by omega : n + 2 ≤ 2 * n + 1)).trans hmul
  obtain ⟨v, hv⟩ := hdvd_tail
  refine ⟨u + (p : ℤ) * v, ?_, ?_⟩
  · intro hdiv
    apply hu
    have hsub : (p : ℤ) ∣ (u + (p : ℤ) * v) - (p : ℤ) * v := dvd_sub hdiv (dvd_mul_right _ _)
    simpa using hsub
  · rw [hbin, hsplit1, hsplit2, hf0, hf1, hv]
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    ring

private lemma pow_exact_iter {a : ℤ} {p s : ℕ} (hp : p.Prime) (hp2 : 2 < p) (hs : 0 < s)
    (hFermat : a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ s])
    (hExact : ¬ a ^ (p - 1) ≡ 1 [ZMOD (p : ℤ) ^ (s + 1)]) :
    ∀ j : ℕ, ∃ u : ℤ, ¬ (p : ℤ) ∣ u ∧
      (a ^ (p - 1)) ^ (p ^ j) = 1 + u * (p : ℤ) ^ (s + j) := by
  intro j
  induction j with
  | zero =>
    obtain ⟨u, hu⟩ := Int.modEq_iff_dvd.mp hFermat.symm
    have hpow : a ^ (p - 1) = 1 + u * (p : ℤ) ^ s := by linarith
    refine ⟨u, ?_, ?_⟩
    · intro hpu
      obtain ⟨q, rfl⟩ := hpu
      apply hExact
      rw [Int.modEq_iff_dvd]
      refine ⟨-q, ?_⟩
      rw [hpow, pow_succ]
      ring
    · simpa using hpow
  | succ j ih =>
    obtain ⟨u, hu, heq⟩ := ih
    obtain ⟨u', hu', hstep⟩ := pow_exact_step hp hp2 (Nat.add_pos_left hs j) hu heq
    refine ⟨u', hu', ?_⟩
    rw [pow_succ, pow_mul, hstep, add_assoc]

private lemma binom_linear_modEq {p n : ℕ} (hn : 0 < n) (g u : ℤ)
    (hg : g = 1 + u * (p : ℤ) ^ n) :
    ∀ t : ℕ, g ^ t ≡ 1 + (t : ℤ) * u * (p : ℤ) ^ n [ZMOD (p : ℤ) ^ (n + 1)] := by
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    have hmul : g ^ (t + 1) ≡ (1 + (t : ℤ) * u * (p : ℤ) ^ n) * g [ZMOD (p : ℤ) ^ (n + 1)] := by
      conv_lhs => rw [pow_succ]
      exact ih.mul_right g
    have hrem : (p : ℤ) ^ (n + 1) ∣
        (1 + ((t + 1 : ℕ) : ℤ) * u * (p : ℤ) ^ n) - (1 + (t : ℤ) * u * (p : ℤ) ^ n) * g := by
      have hid : (1 + ((t + 1 : ℕ) : ℤ) * u * (p : ℤ) ^ n) -
          (1 + (t : ℤ) * u * (p : ℤ) ^ n) * (1 + u * (p : ℤ) ^ n) =
          -((t : ℤ) * u ^ 2) * (p : ℤ) ^ (2 * n) := by
        push_cast
        rw [show 2 * n = n + n by omega, pow_add]
        ring
      rw [hg, hid]
      exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) (by omega : n + 1 ≤ 2 * n)) _
    exact hmul.trans (Int.modEq_iff_dvd.mpr hrem)

private lemma lift_one_step {a b u : ℤ} {p n k : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hpa : ¬ (p : ℤ) ∣ a) (hu : ¬ (p : ℤ) ∣ u)
    (hk : a ^ k ≡ b [ZMOD (p : ℤ) ^ n])
    {g : ℕ} (hg : a ^ g = 1 + u * (p : ℤ) ^ n) :
    ∃ k' : ℕ, a ^ k' ≡ b [ZMOD (p : ℤ) ^ (n + 1)] := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨d, hd⟩ := Int.modEq_iff_dvd.mp hk
  have hb : b = a ^ k + d * (p : ℤ) ^ n := by linarith
  have haZ : (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have huZ : (u : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have hcoeffZ : ((a ^ k * u : ℤ) : ZMod p) ≠ 0 := by
    push_cast
    exact mul_ne_zero (pow_ne_zero k haZ) huZ
  let t0 : ZMod p := (d : ZMod p) * (((a ^ k * u : ℤ) : ZMod p))⁻¹
  let t : ℕ := t0.val
  have htZ : (t : ZMod p) = t0 := ZMod.natCast_zmod_val t0
  have hzero : ((d - a ^ k * u * (t : ℤ) : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [show (a : ZMod p) ^ k * (u : ZMod p) = ((a ^ k * u : ℤ) : ZMod p) by push_cast; rfl]
    rw [htZ]
    dsimp [t0]
    rw [mul_left_comm, mul_inv_cancel₀ hcoeffZ, mul_one, sub_self]
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hzero
  refine ⟨k + t * g, ?_⟩
  have hpow : a ^ (k + t * g) = a ^ k * (a ^ g) ^ t := by
    rw [pow_add, mul_comm t g, pow_mul]
  have hmod1 : a ^ (k + t * g) ≡
      a ^ k * (1 + (t : ℤ) * u * (p : ℤ) ^ n) [ZMOD (p : ℤ) ^ (n + 1)] := by
    rw [hpow]
    exact Int.ModEq.mul_left _ (binom_linear_modEq hn (a ^ g) u hg t)
  have hmod2 : a ^ k * (1 + (t : ℤ) * u * (p : ℤ) ^ n) ≡ b [ZMOD (p : ℤ) ^ (n + 1)] := by
    rw [Int.modEq_iff_dvd]
    refine ⟨q, ?_⟩
    rw [hb, pow_succ]
    calc
      a ^ k + d * (p : ℤ) ^ n - a ^ k * (1 + (t : ℤ) * u * (p : ℤ) ^ n) =
          (d - a ^ k * u * (t : ℤ)) * (p : ℤ) ^ n := by ring
      _ = (p : ℤ) * q * (p : ℤ) ^ n := by rw [hq]
      _ = (p : ℤ) ^ n * (p : ℤ) * q := by ring
  exact hmod1.trans hmod2

end OMA.Mo418864R1H2

theorem OMA.solution : OMA.R_mo_418864_R1.H2 := by
  intro a b p s hp hp2 hs hpa _ hFermat hExact hBase m
  have hlift : ∀ j : ℕ, ∃ k : ℕ, a ^ k ≡ b [ZMOD (p : ℤ) ^ (s + j)] := by
    intro j
    induction j with
    | zero => simpa using hBase
    | succ j ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨u, hu, hg⟩ := OMA.Mo418864R1H2.pow_exact_iter hp hp2 hs hFermat hExact j
      rw [← pow_mul] at hg
      exact OMA.Mo418864R1H2.lift_one_step hp (Nat.add_pos_left hs j) hpa hu hk hg
  rcases le_or_gt m s with hms | hsm
  · obtain ⟨k, hk⟩ := hBase
    exact ⟨k, hk.of_dvd (pow_dvd_pow (p : ℤ) hms)⟩
  · obtain ⟨k, hk⟩ := hlift (m - s)
    exact ⟨k, by simpa [Nat.add_sub_of_le hsm.le] using hk⟩
