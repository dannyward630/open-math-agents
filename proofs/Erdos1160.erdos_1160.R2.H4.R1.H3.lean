import OMAReductions.R_Erdos1160_erdos_1160_R2_H4_R1
import Mathlib.Algebra.Category.Grp.FiniteGrp
import Mathlib.Algebra.Group.TransferInstance
import Mathlib.CategoryTheory.IsomorphismClasses
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Sylow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.RingTheory.ZMod.UnitsCyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Zify
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Algebra.Module.ZMod
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.Data.Sym.Card
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.GroupTheory.Frattini
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Data.Fintype.Sum

/-!
# Counting finite groups by isomorphism class

The multiplication-table encoding and representative choice are adapted from
the proof by @julianibarz of the solvable odd-order bound in Left to Solve PR #75544.
That proof credits @wispiANt in PR #18023 for the finite-class encoding.
-/

namespace Erdos1160OrderClasses

open CategoryTheory

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def cls (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def orderClasses (n : ℕ) : Set IsoClass := cls '' {G : FiniteGrp.{0} | Nat.card G = n}

theorem cls_eq_of_mulEquiv {X Y : FiniteGrp.{0}} (e : X ≃* Y) : cls X = cls Y :=
  Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp) e.toGrpIso⟩

noncomputable def classMulEquiv {X Y : FiniteGrp.{0}} (h : cls X = cls Y) : X ≃* Y :=
  ((inducedFunctor FiniteGrp.toGrp).mapIso (Classical.choice (Quotient.exact h))).groupIsoToMulEquiv

/-- Multiplication-table encoding, adapted from @wispiANt's finite_classes in PR #18023. -/
theorem orderClasses_finite (n : ℕ) : (orderClasses n).Finite := by
  classical
  let T := {m : Fin n → Fin n → Fin n // ∃ s : Group (Fin n), s.mul = m}
  let model (t : T) := @FiniteGrp.of (Fin n) t.property.choose inferInstance
  let c (t : T) := cls (model t)
  have cover : orderClasses n ⊆ Set.range c := by
    rintro _ ⟨G, hG, rfl⟩
    let e : Fin n ≃ G := ((Nat.equivFinOfCardPos (α := G) Nat.card_pos.ne').trans
      (finCongr hG)).symm
    let law : Group (Fin n) := e.group
    let t : T := ⟨law.mul, law, rfl⟩
    refine ⟨t, cls_eq_of_mulEquiv ?_⟩
    let f : model t ≃* G :=
      { toEquiv := e
        map_mul' := fun a b =>
          (congrArg e (congrFun (congrFun t.property.choose_spec a) b)).trans
            (e.apply_symm_apply (e a * e b)) }
    exact f
  exact (Set.finite_range c).subset cover

noncomputable def representative {n : ℕ} (x : orderClasses n) : FiniteGrp.{0} :=
  Classical.choose x.property

theorem representative_cls {n : ℕ} (x : orderClasses n) : cls (representative x) = x.val :=
  (Classical.choose_spec x.property).2

theorem representative_card {n : ℕ} (x : orderClasses n) : Nat.card (representative x) = n :=
  (Classical.choose_spec x.property).1


/-- The same quotient cardinality used in the statement of Erdős 1160. -/
noncomputable def count (n : ℕ) : ℕ := (orderClasses n).ncard

instance (n : ℕ) : Finite (orderClasses n) := (orderClasses_finite n).to_subtype

theorem count_eq_card (n : ℕ) : count n = Nat.card (orderClasses n) := rfl

end Erdos1160OrderClasses

namespace Erdos1160LargePrime

universe u v

private theorem card_hom_of_cyclic_domain
    (G : Type u) (C : Type v) [Group G] [Finite G] [IsCyclic G]
    [Group C] [Finite C] [IsCyclic C] :
    Nat.card (G →* C) ≤ Nat.card G := by
  classical
  let := Fintype.ofFinite C
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := G)
  let ev (f : G →* C) : {c : C // c ^ orderOf x = 1} :=
    ⟨f x, by rw [← map_pow, pow_orderOf_eq_one, map_one]⟩
  have hev : Function.Injective ev := by
    intro f g h
    have he : f x = g x := congrArg Subtype.val h
    ext y
    obtain ⟨k, rfl⟩ := hx y
    rw [map_zpow, map_zpow, he]
  refine (Nat.card_le_card_of_injective ev hev).trans ?_
  rw [← orderOf_eq_card_of_forall_mem_zpowers hx]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  exact IsCyclic.card_pow_eq_one_le (orderOf_pos x)

private theorem card_hom_of_comm_domain
    (C : Type v) [CommGroup C] [Finite C] [IsCyclic C] (n : ℕ) :
    ∀ (G : Type u) [CommGroup G] [Finite G], Nat.card G = n →
      Nat.card (G →* C) ≤ Nat.card G := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hG
    classical
    by_cases hs : Subsingleton G
    · let : Subsingleton G := hs
      let : IsCyclic G := isCyclic_of_subsingleton
      exact card_hom_of_cyclic_domain G C
    · have : Nontrivial G := not_subsingleton_iff_nontrivial.mp hs
      obtain ⟨x, hx⟩ := exists_ne (1 : G)
      let H := Subgroup.zpowers x
      have hH : 1 < Nat.card H := by
        rw [Nat.card_zpowers]
        have hpos := orderOf_pos x
        have hne : orderOf x ≠ 1 := fun h => hx (orderOf_eq_one_iff.mp h)
        omega
      let res := MonoidHom.domRestrictHom H C
      let : Finite (G →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      let : Finite (H →* C) := Finite.of_injective DFunLike.coe DFunLike.coe_injective
      have hQpos : 0 < Nat.card (G ⧸ H) := Nat.card_pos
      have hGprod := H.card_eq_card_quotient_mul_card_subgroup
      have hQlt : Nat.card (G ⧸ H) < n := by
        rw [← hG, hGprod]
        calc
          _ = Nat.card (G ⧸ H) * 1 := (mul_one _).symm
          _ < _ := Nat.mul_lt_mul_of_pos_left hH hQpos
      have hker : Nat.card res.ker ≤ Nat.card (G ⧸ H) := by
        rw [Nat.card_congr (MonoidHom.domRestrictHomKerEquiv C H).toEquiv]
        exact ih _ hQlt (G ⧸ H) rfl
      have hrange : Nat.card res.range ≤ Nat.card H := by
        refine (Nat.card_le_card_of_injective Subtype.val Subtype.val_injective).trans ?_
        exact card_hom_of_cyclic_domain H C
      rw [res.ker.card_eq_card_quotient_mul_card_subgroup,
        Nat.card_congr (QuotientGroup.quotientKerEquivRange res).toEquiv, hGprod,
        mul_comm (Nat.card res.range)]
      exact Nat.mul_le_mul hker hrange

/-- A finite group has at most its own order many homomorphisms into a fixed
finite cyclic group. -/
theorem card_hom_to_cyclic
    (G : Type u) (C : Type v) [Group G] [Finite G]
    [CommGroup C] [Finite C] [IsCyclic C] :
    Nat.card (G →* C) ≤ Nat.card G := by
  have hsurj : Function.Surjective (Abelianization.of : G → Abelianization G) :=
    QuotientGroup.mk_surjective
  let : Finite (Abelianization G) := Finite.of_surjective _ hsurj
  rw [Nat.card_congr (Abelianization.lift (G := G) (A := C))]
  exact (card_hom_of_comm_domain C _ (Abelianization G) rfl).trans
    (Nat.card_le_card_of_surjective Abelianization.of hsurj)

end Erdos1160LargePrime

namespace Erdos1160LargePrime

/-- In the large-prime branch of Erdős 1160 the Sylow p-subgroup is normal
and has order p. -/
theorem exists_normal_prime_subgroup
    (G : Type*) [Group G] [Finite G] {a p : ℕ}
    (ha : 1 ≤ a) (hp : p.Prime) (hlarge : 2 ^ a < p)
    (hG : Nat.card G = 2 ^ a * p) :
    ∃ N : Subgroup G, N.Normal ∧ Nat.card N = p ∧ N.index = 2 ^ a := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := p) (G := G)
  have ht : 2 ≤ (2 : ℕ) ^ a := by
    simpa using Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) ha
  have hpne : p ≠ 2 := by omega
  have hcp : Nat.card P = p := by
    rw [P.card_eq_multiplicity, hG,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hp.ne_zero,
      Nat.prime_two.factorization_pow, hp.factorization, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_of_ne hpne, Finsupp.single_eq_same,
      zero_add, pow_one]
  have hi : (P : Subgroup G).index = 2 ^ a := by
    have h := (P : Subgroup G).card_mul_index
    rw [hcp, hG, mul_comm (2 ^ a) p] at h
    exact Nat.eq_of_mul_eq_mul_left hp.pos h
  have hsmall : Nat.card (Sylow p G) < p := by
    have hl := Nat.le_of_dvd (show 0 < (2 : ℕ) ^ a by positivity) (hi ▸ P.card_dvd_index)
    exact hl.trans_lt hlarge
  have hcard := card_sylow_modEq_one p G
  change Nat.card (Sylow p G) % p = 1 % p at hcard
  rw [Nat.mod_eq_of_lt hsmall, Nat.mod_eq_of_lt hp.one_lt] at hcard
  let : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hcard).1
  exact ⟨P, P.normal_of_subsingleton, hcp, hi⟩

/-- The groups in the large-prime branch are semidirect products with cyclic kernel. -/
theorem exists_cyclic_semidirect_product
    (G : Type*) [Group G] [Finite G] {a p : ℕ}
    (ha : 1 ≤ a) (hp : p.Prime) (hlarge : 2 ^ a < p)
    (hG : Nat.card G = 2 ^ a * p) :
    ∃ (N P : Subgroup G) (φ : P →* MulAut N),
      IsCyclic N ∧ Nat.card N = p ∧ Nat.card P = 2 ^ a ∧
        Nonempty ((SemidirectProduct N P φ) ≃* G) := by
  obtain ⟨N, hnormal, hN, _⟩ := exists_normal_prime_subgroup G ha hp hlarge hG
  let : N.Normal := hnormal
  let : Fact p.Prime := ⟨hp⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨P⟩ := Sylow.nonempty (p := 2) (G := G)
  have htwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa using Nat.pow_le_pow_right (show 0 < (2 : ℕ) by decide) ha
  have hpne : p ≠ 2 := by omega
  have hP : Nat.card P = 2 ^ a := by
    rw [P.card_eq_multiplicity, hG,
      Nat.factorization_mul (pow_ne_zero _ (by decide)) hp.ne_zero,
      Nat.prime_two.factorization_pow, hp.factorization, Finsupp.coe_add,
      Pi.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hpne.symm, add_zero]
  have hcop : Nat.Coprime p (2 ^ a) :=
    ((Nat.coprime_primes hp Nat.prime_two).mpr hpne).pow_right a
  have hcomp : N.IsComplement' (P : Subgroup G) := by
    apply Subgroup.isComplement'_of_coprime
    · rw [hN, hP, hG, mul_comm]
    · rwa [hN, hP]
  exact ⟨N, P, _, isCyclic_of_prime_card hN, hN, hP, ⟨SemidirectProduct.mulEquivSubgroup hcomp⟩⟩

/-- The presentation-count upper exponent fits under the lower exponent from
the class-two construction at order 2^(2a+1). -/
theorem exponent_comparison (a : ℕ) (ha : 4 ≤ a) :
    (a ^ 3 - a) / 6 + a + ((a + 1) ^ 2 + a ^ 2) ≤
      a * (a * (a + 1) / 2 - 1) + a * (a + 1) := by
  let D := a * (a + 1) / 2
  have heven : 2 ∣ a * (a + 1) := even_iff_two_dvd.mp (Nat.even_mul_succ_self a)
  have hD : 2 * D = a * (a + 1) := by
    dsimp [D]
    exact Nat.mul_div_cancel' heven
  have hprod : 4 ≤ a * (a + 1) := by
    exact ha.trans (by simpa using Nat.mul_le_mul_left a (show 1 ≤ a + 1 by omega))
  have hDpos : 1 ≤ D := by omega
  have hdsub : 2 * (D - 1) + 2 = a * (a + 1) := by omega
  have hT : 2 * (a * (D - 1) + a * (a + 1)) = a ^ 3 + 3 * a ^ 2 := by
    have q := congrArg (fun x : ℕ => a * x) hdsub
    nlinarith only [q]
  have hpol : 3 * a ^ 2 + 17 * a + 6 ≤ 2 * a ^ 3 := by
    let t := a - 4
    have ht : a = t + 4 := by dsimp [t]; omega
    rw [ht]
    calc
      _ ≤ 3 * (t + 4) ^ 2 + 17 * (t + 4) + 6 +
          (2 * t ^ 3 + 21 * t ^ 2 + 55 * t + 6) := Nat.le_add_right _ _
      _ = _ := by ring
  have hdiv := Nat.mul_div_le (a ^ 3 - a) 6
  have hdiv' : 6 * ((a ^ 3 - a) / 6) + a ≤ a ^ 3 := by
    have hl : a ≤ a ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) a
    omega
  change (a ^ 3 - a) / 6 + a + ((a + 1) ^ 2 + a ^ 2) ≤
    a * (D - 1) + a * (a + 1)
  nlinarith only [hT, hpol, hdiv']

/-- Exact integer comparison for the order-128 class-two family. -/
theorem order128_small_case :
    128 * (20160 * 168) ≤ (63 * 62 * 60) * 2 ^ 12 := by decide

end Erdos1160LargePrime

namespace Erdos1160LargePrime

open Erdos1160OrderClasses

private theorem card_prime_kernel_actions (P K : Type) [Group P] [Finite P] [Group K]
    [Finite K] {p : ℕ} (hp : p.Prime) (hK : Nat.card K = p) :
    Nat.card (P →* MulAut K) ≤ Nat.card P := by
  let : Fact p.Prime := ⟨hp⟩
  let : IsCyclic K := isCyclic_of_prime_card hK
  let : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  let : IsCyclic (ZMod (Nat.card K))ˣ := ZMod.isCyclic_units_prime (hK ▸ hp)
  rw [Nat.card_congr (IsCyclic.mulAutMulEquiv K).monoidHomCongrRightEquiv]
  exact card_hom_to_cyclic P (ZMod (Nat.card K))ˣ

/-- The prime-kernel branch has at most one group per complement and action. -/
theorem count_large_prime_upper {a p : ℕ} (ha : 1 ≤ a) (hp : p.Prime) (hlarge : 2^a < p) :
    count (2^a*p) ≤ 2^a * count (2^a) := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  let K := Multiplicative (ZMod p)
  have hK : Nat.card K = p := by simp [K]
  let I := orderClasses (2^a)
  let P (i : I) := representative i
  let Action (i : I) := P i →* MulAut K
  let : Fintype I := Fintype.ofFinite I
  let (i : I) : Finite (Action i) :=
    Finite.of_injective
      (fun f : Action i => fun x : P i => fun y : K => f x y)
      (fun _ _ h => MonoidHom.ext fun x => MulEquiv.ext fun y => congrFun (congrFun h x) y)
  let F (s : Sigma Action) : orderClasses (2^a*p) := by
    let : Finite (SemidirectProduct K (P s.1) s.2) :=
      Finite.of_equiv _ SemidirectProduct.equivProd.symm
    refine ⟨cls (FiniteGrp.of (SemidirectProduct K (P s.1) s.2)), _, ?_, rfl⟩
    change Nat.card (SemidirectProduct K (P s.1) s.2) = 2^a*p
    rw [SemidirectProduct.card, hK, representative_card s.1, mul_comm]
  have hf : Function.Surjective F := by
    intro x
    obtain ⟨G, hG, hGx⟩ := x.property
    obtain ⟨N, Q, φ, _, hN, hQ, ⟨e⟩⟩ := exists_cyclic_semidirect_product G ha hp hlarge hG
    let i : I := ⟨cls (FiniteGrp.of Q), FiniteGrp.of Q, hQ, rfl⟩
    let fg : Q ≃* P i := classMulEquiv (representative_cls i).symm
    let fn : N ≃* K := mulEquivOfPrimeCardEq hN hK
    let ψ : Action i := (MulAut.congr fn).toMonoidHom.comp (φ.comp fg.symm.toMonoidHom)
    refine ⟨⟨i, ψ⟩, Subtype.ext ?_⟩
    exact (cls_eq_of_mulEquiv ((SemidirectProduct.congr' fn fg).symm.trans e)).trans hGx
  rw [count_eq_card, count_eq_card]
  refine (Nat.card_le_card_of_surjective F hf).trans ?_
  rw [Nat.card_sigma, Nat.card_eq_fintype_card]
  calc
    _ ≤ ∑ i : I, 2^a := Finset.sum_le_sum fun i _ => by
      have h := card_prime_kernel_actions (P i) K hp hK
      simpa [Action, P, representative_card] using h
    _ = _ := by simp [I, mul_comm]

end Erdos1160LargePrime

/-
# Higman's lower bound for binary groups

Class-two construction by @KevinBigham, as adapted in @julianibarz's
Lean proof in Left to Solve PR #75544. This local version uses the same
quotient-cardinality definition from `Erdos1160OrderClasses`.
-/

namespace Erdos1160H3Proof

open CategoryTheory Erdos1160OrderClasses

private abbrev UpperPairs (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

private lemma card_upperPairs (d : ℕ) : Fintype.card (UpperPairs d) = d * (d + 1) / 2 := by
  classical
  have h1 : Fintype.card (UpperPairs d) =
      (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).card := by
    rw [Fintype.card_subtype]
  rw [h1]
  have hfiber : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).card =
      ∑ j : Fin d, ((Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).filter
        (fun p => p.2 = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp
    · intro j₁ _ j₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_filter] at hp₁ hp₂
      exact hne (hp₁.2.symm.trans hp₂.2)
  rw [hfiber]
  have hslice : ∀ j : Fin d,
      ((Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).filter
        (fun p => p.2 = j)).card = j.val + 1 := by
    intro j
    have heq : (Finset.univ.filter (fun p : Fin d × Fin d => p.1 ≤ p.2)).filter
        (fun p => p.2 = j) = (Finset.Iic j).image (fun i : Fin d => (i, j)) := by
      ext ⟨i, j'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_Iic, Prod.mk.injEq]
      constructor
      · rintro ⟨hij, rfl⟩
        exact ⟨i, hij, rfl, rfl⟩
      · rintro ⟨i', hi', rfl, rfl⟩
        exact ⟨hi', rfl⟩
    rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    have hIic : (Finset.Iic j).card = (Finset.range (j.val + 1)).card := by
      refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_Iic] at hi
        simp only [Finset.mem_range]
        exact Nat.lt_succ_of_le hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext h
      · intro a ha
        simp only [Finset.mem_range] at ha
        exact ⟨⟨a, Nat.lt_of_lt_of_le ha j.isLt⟩,
          by simp [Finset.mem_Iic, Fin.le_def, Nat.le_of_lt_succ ha], rfl⟩
    rw [hIic, Finset.card_range]
  simp_rw [hslice]
  have hsum : ∑ j : Fin d, (j.val + 1) = ∑ i ∈ Finset.range (d + 1), i := by
    rw [Finset.sum_range_succ']
    simp only [add_zero]
    rw [Fin.sum_univ_eq_sum_range (fun x => x + 1) d]
  rw [hsum, Finset.sum_range_id]
  simp [Nat.mul_comm]

private abbrev Param (d k : ℕ) := UpperPairs d → (Fin k → ZMod 2)

private lemma card_param (d k : ℕ) : Fintype.card (Param d k) = 2 ^ (k * (d * (d + 1) / 2)) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, card_upperPairs, ← pow_mul]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> rfl

private lemma vec_add_self {n : ℕ} (u : Fin n → ZMod 2) : u + u = 0 :=
  funext fun i => zmod2_add_self (u i)

private def beta {d k : ℕ} (B : Param d k) (v₁ v₂ : Fin d → ZMod 2) : Fin k → ZMod 2 :=
  fun r => ∑ p : UpperPairs d, v₁ p.1.1 * v₂ p.1.2 * B p r

private lemma beta_zero_left {d k : ℕ} (B : Param d k) (v : Fin d → ZMod 2) :
    beta B 0 v = 0 := by
  funext r
  simp [beta]

private lemma beta_zero_right {d k : ℕ} (B : Param d k) (v : Fin d → ZMod 2) :
    beta B v 0 = 0 := by
  funext r
  simp [beta]

private lemma beta_add_left {d k : ℕ} (B : Param d k) (v₁ v₂ v₃ : Fin d → ZMod 2) :
    beta B (v₁ + v₂) v₃ = beta B v₁ v₃ + beta B v₂ v₃ := by
  funext r
  simp only [beta, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma beta_add_right {d k : ℕ} (B : Param d k) (v₁ v₂ v₃ : Fin d → ZMod 2) :
    beta B v₁ (v₂ + v₃) = beta B v₁ v₂ + beta B v₁ v₃ := by
  funext r
  simp only [beta, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private structure C2G {d k : ℕ} (B : Param d k) where
  v : Fin d → ZMod 2
  w : Fin k → ZMod 2

private lemma C2G.ext_iff {d k : ℕ} {B : Param d k} {x y : C2G B} :
    x = y ↔ x.v = y.v ∧ x.w = y.w := by
  cases x; cases y; simp

private def C2G.equivProd {d k : ℕ} (B : Param d k) :
    C2G B ≃ (Fin d → ZMod 2) × (Fin k → ZMod 2) where
  toFun x := (x.v, x.w)
  invFun p := ⟨p.1, p.2⟩
  left_inv x := by cases x; rfl
  right_inv p := by cases p; rfl

private instance instFintypeC2G {d k : ℕ} (B : Param d k) : Fintype (C2G B) :=
  Fintype.ofEquiv _ (C2G.equivProd B).symm

private lemma card_C2G {d k : ℕ} (B : Param d k) : Nat.card (C2G B) = 2 ^ (d + k) := by
  rw [Nat.card_eq_fintype_card, Fintype.card_congr (C2G.equivProd B), Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin, pow_add]

private instance instGroupC2G {d k : ℕ} (B : Param d k) : Group (C2G B) where
  one := ⟨0, 0⟩
  mul x y := ⟨x.v + y.v, x.w + y.w + beta B x.v y.v⟩
  inv x := ⟨x.v, x.w + beta B x.v x.v⟩
  mul_assoc x y z := by
    change (⟨(x.v + y.v) + z.v,
      (x.w + y.w + beta B x.v y.v) + z.w + beta B (x.v + y.v) z.v⟩ : C2G B) =
      ⟨x.v + (y.v + z.v),
        x.w + (y.w + z.w + beta B y.v z.v) + beta B x.v (y.v + z.v)⟩
    rw [C2G.ext_iff]
    refine ⟨add_assoc _ _ _, ?_⟩
    simp only [beta_add_left, beta_add_right]
    abel
  one_mul x := by
    change (⟨0 + x.v, 0 + x.w + beta B 0 x.v⟩ : C2G B) = x
    rw [C2G.ext_iff]
    simp [beta_zero_left]
  mul_one x := by
    change (⟨x.v + 0, x.w + 0 + beta B x.v 0⟩ : C2G B) = x
    rw [C2G.ext_iff]
    simp [beta_zero_right]
  inv_mul_cancel x := by
    change (⟨x.v + x.v, (x.w + beta B x.v x.v) + x.w + beta B x.v x.v⟩ : C2G B) = ⟨0, 0⟩
    rw [C2G.ext_iff]
    refine ⟨vec_add_self x.v, ?_⟩
    dsimp only
    have h1 : x.w + beta B x.v x.v + x.w + beta B x.v x.v =
        (x.w + x.w) + (beta B x.v x.v + beta B x.v x.v) := by abel
    rw [h1, vec_add_self x.w, vec_add_self (beta B x.v x.v), add_zero]

private def basisV (d : ℕ) (i : Fin d) : Fin d → ZMod 2 :=
  fun t => if t = i then 1 else 0

private def basisW (k : ℕ) (r : Fin k) : Fin k → ZMod 2 :=
  fun s => if s = r then 1 else 0

private lemma beta_basisV_of_le {d k : ℕ} (B : Param d k) {i j : Fin d} (hij : i ≤ j) :
    beta B (basisV d i) (basisV d j) = B ⟨(i, j), hij⟩ := by
  funext r
  unfold beta
  rw [Finset.sum_eq_single (⟨(i, j), hij⟩ : UpperPairs d)]
  · simp [basisV]
  · intro p _ hp
    have hne : p.1.1 ≠ i ∨ p.1.2 ≠ j := by
      by_contra h
      push Not at h
      apply hp
      exact Subtype.ext (Prod.ext h.1 h.2)
    rcases hne with h1 | h2
    · simp [basisV, h1]
    · simp [basisV, h2]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma beta_basisV_of_lt_rev {d k : ℕ} (B : Param d k) {i j : Fin d} (hij : i < j) :
    beta B (basisV d j) (basisV d i) = 0 := by
  funext r
  unfold beta
  apply Finset.sum_eq_zero
  intro p _
  by_cases h1 : p.1.1 = j
  · by_cases h2 : p.1.2 = i
    · have hle : j ≤ i := h1 ▸ h2 ▸ p.2
      exact absurd (lt_of_lt_of_le hij hle) (lt_irrefl _)
    · simp [basisV, h2]
  · simp [basisV, h1]

private lemma sq_basisV {d k : ℕ} (B : Param d k) (i : Fin d) :
    (⟨basisV d i, 0⟩ : C2G B) * ⟨basisV d i, 0⟩ = ⟨0, B ⟨(i, i), le_rfl⟩⟩ := by
  change (⟨basisV d i + basisV d i, 0 + 0 + beta B (basisV d i) (basisV d i)⟩ : C2G B) = _
  rw [C2G.ext_iff]
  exact ⟨vec_add_self _, by simp [beta_basisV_of_le]⟩

private lemma comm_basisV {d k : ℕ} (B : Param d k) {i j : Fin d} (hij : i < j) :
    ((⟨basisV d j, 0⟩ : C2G B) * ⟨basisV d i, 0⟩)⁻¹ *
      ((⟨basisV d i, 0⟩ : C2G B) * ⟨basisV d j, 0⟩) = ⟨0, B ⟨(i, j), hij.le⟩⟩ := by
  rw [inv_mul_eq_iff_eq_mul]
  change (⟨basisV d i + basisV d j, 0 + 0 + beta B (basisV d i) (basisV d j)⟩ : C2G B) =
    ⟨basisV d j + basisV d i + 0,
      0 + 0 + beta B (basisV d j) (basisV d i) + B ⟨(i, j), hij.le⟩ +
        beta B (basisV d j + basisV d i) 0⟩
  rw [C2G.ext_iff]
  refine ⟨by dsimp only; rw [add_zero, add_comm], ?_⟩
  dsimp only
  rw [beta_basisV_of_le B hij.le, beta_basisV_of_lt_rev B hij, beta_zero_right]
  simp

private lemma mul_zero_w {d k : ℕ} (B : Param d k) (w₁ w₂ : Fin k → ZMod 2) :
    (⟨0, w₁⟩ : C2G B) * ⟨0, w₂⟩ = ⟨0, w₁ + w₂⟩ := by
  change (⟨0 + 0, w₁ + w₂ + beta B 0 0⟩ : C2G B) = _
  rw [C2G.ext_iff]
  simp [beta_zero_left]

private lemma zero_w_eq_list_prod {d k : ℕ} (B : Param d k) (w : Fin k → ZMod 2) :
    (⟨0, w⟩ : C2G B) =
      ((List.finRange k).map fun r =>
        if w r = 1 then (⟨0, basisW k r⟩ : C2G B) else 1).prod := by
  have haux : ∀ l : List (Fin k), l.Nodup →
      (l.map fun r => if w r = 1 then (⟨0, basisW k r⟩ : C2G B) else 1).prod =
        ⟨0, fun t => if t ∈ l then w t else 0⟩ := by
    intro l hl
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.not_mem_nil, ↓reduceIte]
      rfl
    | cons a l ih =>
      rw [List.nodup_cons] at hl
      rw [List.map_cons, List.prod_cons, ih hl.2]
      by_cases hwa : w a = 1
      · rw [if_pos hwa, mul_zero_w, C2G.ext_iff]
        refine ⟨rfl, funext fun t => ?_⟩
        simp only [Pi.add_apply, basisW, List.mem_cons]
        by_cases hta : t = a
        · subst hta
          simp [hl.1, hwa]
        · simp [hta]
      · rw [if_neg hwa, one_mul, C2G.ext_iff]
        refine ⟨rfl, funext fun t => ?_⟩
        simp only [List.mem_cons]
        by_cases hta : t = a
        · subst hta
          have hwa0 : w t = 0 := by
            generalize hz : w t = z at hwa ⊢
            fin_cases z
            · rfl
            · exact absurd rfl hwa
          simp [hl.1, hwa0]
        · simp [hta]
  rw [haux (List.finRange k) (List.nodup_finRange k), C2G.ext_iff]
  exact ⟨rfl, funext fun t => by simp [List.mem_finRange]⟩

private def centralElem2 (H : Type*) [Group H] : Subgroup H where
  carrier := {c : H | c ∈ Subgroup.center H ∧ c * c = 1}
  one_mem' := ⟨Subgroup.one_mem _, mul_one 1⟩
  mul_mem' {a b} ha hb := by
    refine ⟨Subgroup.mul_mem _ ha.1 hb.1, ?_⟩
    have hba : b * a = a * b := Subgroup.mem_center_iff.mp ha.1 b
    calc
      a * b * (a * b) = a * (b * a) * b := by group
      _ = a * (a * b) * b := by rw [hba]
      _ = (a * a) * (b * b) := by group
      _ = 1 := by rw [ha.2, hb.2, mul_one]
  inv_mem' {a} ha := by
    have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right ha.2
    rw [hinv]
    exact ha

private instance centralElem2_normal (H : Type*) [Group H] : (centralElem2 H).Normal where
  conj_mem n hn g := by
    have hgn : g * n = n * g := Subgroup.mem_center_iff.mp hn.1 g
    have hconj : g * n * g⁻¹ = n := by rw [hgn, mul_inv_cancel_right]
    rw [hconj]
    exact hn

private lemma zero_w_mem_centralElem2 {d k : ℕ} (B : Param d k) (w : Fin k → ZMod 2) :
    (⟨0, w⟩ : C2G B) ∈ centralElem2 (C2G B) := by
  refine ⟨Subgroup.mem_center_iff.mpr fun x => ?_, ?_⟩
  · change (⟨x.v + 0, x.w + w + beta B x.v 0⟩ : C2G B) = ⟨0 + x.v, w + x.w + beta B 0 x.v⟩
    rw [C2G.ext_iff]
    simp [beta_zero_left, beta_zero_right, add_comm]
  · rw [mul_zero_w, vec_add_self]
    rfl

private lemma map_mem_centralElem2 {G H : Type*} [Group G] [Group H] (φ : G ≃* H)
    {x : G} (hx : x ∈ centralElem2 G) : φ x ∈ centralElem2 H := by
  refine ⟨Subgroup.mem_center_iff.mpr fun y => ?_, ?_⟩
  · have h := Subgroup.mem_center_iff.mp hx.1 (φ.symm y)
    have h' := congrArg φ h
    simp only [map_mul, MulEquiv.apply_symm_apply] at h'
    exact h'
  · rw [← map_mul, hx.2, map_one]

private lemma sq_shift_centralElem2 {H : Type*} [Group H] (x : H) {c : H}
    (hc : c ∈ centralElem2 H) : (x * c) * (x * c) = x * x := by
  have hcx : x * c = c * x := Subgroup.mem_center_iff.mp hc.1 x
  calc
    x * c * (x * c) = x * (c * x) * c := by group
    _ = x * (x * c) * c := by rw [← hcx]
    _ = x * x * (c * c) := by group
    _ = x * x := by rw [hc.2, mul_one]

private lemma comm_shift_centralElem2 {H : Type*} [Group H] (x y : H) {c₁ c₂ : H}
    (hc₁ : c₁ ∈ centralElem2 H) (hc₂ : c₂ ∈ centralElem2 H) :
    ((y * c₂) * (x * c₁))⁻¹ * ((x * c₁) * (y * c₂)) = (y * x)⁻¹ * (x * y) := by
  rw [inv_mul_eq_iff_eq_mul]
  have h1 : ∀ z : H, z * c₁ = c₁ * z := fun z => Subgroup.mem_center_iff.mp hc₁.1 z
  have h2 : ∀ z : H, z * c₂ = c₂ * z := fun z => Subgroup.mem_center_iff.mp hc₂.1 z
  have hprod1 : (y * c₂) * (x * c₁) = (c₂ * c₁) * (y * x) := by
    calc
      (y * c₂) * (x * c₁) = (c₂ * y) * (c₁ * x) := by rw [h2 y, h1 x]
      _ = c₂ * (y * c₁) * x := by group
      _ = c₂ * (c₁ * y) * x := by rw [h1 y]
      _ = (c₂ * c₁) * (y * x) := by group
  have hprod2 : (x * c₁) * (y * c₂) = (c₂ * c₁) * (x * y) := by
    calc
      (x * c₁) * (y * c₂) = (c₁ * x) * (c₂ * y) := by rw [h1 x, h2 y]
      _ = c₁ * (x * c₂) * y := by group
      _ = c₁ * (c₂ * x) * y := by rw [h2 x]
      _ = (c₁ * c₂) * (x * y) := by group
      _ = (c₂ * c₁) * (x * y) := by rw [← h2 c₁]
  rw [hprod1, hprod2]
  group

open scoped Classical in
private lemma fiber_card_le {d k : ℕ} (hkd : k ≤ d) (H : FiniteGrp.{0})
    (hHcard : Nat.card H = 2 ^ (d + k)) :
    (Finset.univ.filter fun B : Param d k => Nonempty (C2G B ≃* H)).card ≤
      2 ^ (d ^ 2 + k ^ 2) := by
  set F : Finset (Param d k) := Finset.univ.filter fun B : Param d k => Nonempty (C2G B ≃* H)
  by_cases hne : F.Nonempty
  · obtain ⟨B₀, hB₀⟩ := hne
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hB₀
    obtain ⟨φ₀⟩ := hB₀
    let A : Subgroup H := centralElem2 H
    have hA_inj : Function.Injective (fun w : Fin k → ZMod 2 =>
        (⟨φ₀ ⟨0, w⟩, map_mem_centralElem2 φ₀ (zero_w_mem_centralElem2 B₀ w)⟩ : A)) := by
      intro w₁ w₂ h
      have h' : φ₀ ⟨0, w₁⟩ = φ₀ ⟨0, w₂⟩ := congrArg Subtype.val h
      have h'' := φ₀.injective h'
      exact (C2G.ext_iff.mp h'').2
    have h2k_le_A : 2 ^ k ≤ Nat.card A := by
      have hc := Nat.card_le_card_of_injective _ hA_inj
      have hw : Nat.card (Fin k → ZMod 2) = 2 ^ k := by
        rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      rwa [hw] at hc
    have hLagrange : Nat.card (H ⧸ A) * Nat.card A = 2 ^ (d + k) := by
      rw [← hHcard]
      have hidx := Subgroup.card_mul_index A
      rw [Subgroup.index_eq_card] at hidx
      rw [mul_comm]
      exact hidx
    have hq_le : Nat.card (H ⧸ A) ≤ 2 ^ d := by
      have hmul : Nat.card (H ⧸ A) * 2 ^ k ≤ 2 ^ d * 2 ^ k := by
        calc
          Nat.card (H ⧸ A) * 2 ^ k ≤ Nat.card (H ⧸ A) * Nat.card A :=
            Nat.mul_le_mul_left _ h2k_le_A
          _ = 2 ^ (d + k) := hLagrange
          _ = 2 ^ d * 2 ^ k := pow_add 2 d k
      exact Nat.le_of_mul_le_mul_right hmul (by positivity)
    let _ : Fintype H := Fintype.ofFinite H
    let _ : Fintype A := Fintype.ofFinite A
    let _ : Fintype (H ⧸ A) := Fintype.ofFinite (H ⧸ A)
    let enc (x : F) : (Fin d → H ⧸ A) × (Fin k → A) :=
      let φ : C2G x.1 ≃* H := (Finset.mem_filter.mp x.2).2.some
      (fun i => QuotientGroup.mk (φ ⟨basisV d i, 0⟩),
       fun r => ⟨φ ⟨0, basisW k r⟩, map_mem_centralElem2 φ (zero_w_mem_centralElem2 x.1 _)⟩)
    have henc_inj : Function.Injective enc := by
      intro x₁ x₂ heq
      apply Subtype.ext
      set φ₁ : C2G x₁.1 ≃* H := (Finset.mem_filter.mp x₁.2).2.some
      set φ₂ : C2G x₂.1 ≃* H := (Finset.mem_filter.mp x₂.2).2.some
      have hv_eq : ∀ i : Fin d,
          (QuotientGroup.mk (φ₁ ⟨basisV d i, 0⟩) : H ⧸ A) =
            QuotientGroup.mk (φ₂ ⟨basisV d i, 0⟩) :=
        fun i => congrFun (congrArg Prod.fst heq) i
      have hw_basis : ∀ r : Fin k, φ₁ ⟨0, basisW k r⟩ = φ₂ ⟨0, basisW k r⟩ :=
        fun r => congrArg Subtype.val (congrFun (congrArg Prod.snd heq) r)
      have hw_all : ∀ w : Fin k → ZMod 2, φ₁ ⟨0, w⟩ = φ₂ ⟨0, w⟩ := by
        intro w
        rw [zero_w_eq_list_prod x₁.1 w, zero_w_eq_list_prod x₂.1 w, map_list_prod, map_list_prod]
        congr 1
        simp only [List.map_map]
        refine List.map_congr_left fun r _ => ?_
        dsimp only [Function.comp_apply]
        by_cases hwr : w r = 1
        · rw [if_pos hwr, if_pos hwr, hw_basis r]
        · rw [if_neg hwr, if_neg hwr, map_one, map_one]
      have hshift : ∀ i : Fin d, ∃ c ∈ A, φ₂ ⟨basisV d i, 0⟩ = φ₁ ⟨basisV d i, 0⟩ * c := by
        intro i
        have hq := QuotientGroup.eq.mp (hv_eq i)
        refine ⟨(φ₁ ⟨basisV d i, 0⟩)⁻¹ * φ₂ ⟨basisV d i, 0⟩, hq, ?_⟩
        group
      funext p
      rcases p with ⟨⟨i, j⟩, hij⟩
      dsimp only at hij
      have hphi_eq : φ₁ ⟨0, x₁.1 ⟨(i, j), hij⟩⟩ = φ₁ ⟨0, x₂.1 ⟨(i, j), hij⟩⟩ := by
        rw [hw_all (x₂.1 ⟨(i, j), hij⟩)]
        rcases eq_or_lt_of_le hij with rfl | hlt
        · obtain ⟨c, hc, hce⟩ := hshift i
          rw [← sq_basisV x₁.1 i, ← sq_basisV x₂.1 i, map_mul, map_mul, hce,
            sq_shift_centralElem2 _ hc]
        · obtain ⟨c₁, hc₁, hce₁⟩ := hshift i
          obtain ⟨c₂, hc₂, hce₂⟩ := hshift j
          rw [← comm_basisV x₁.1 hlt, ← comm_basisV x₂.1 hlt,
            map_mul, map_inv, map_mul, map_mul,
            map_mul, map_inv, map_mul, map_mul,
            hce₁, hce₂, comm_shift_centralElem2 _ _ hc₁ hc₂]
      exact (C2G.ext_iff.mp (φ₁.injective hphi_eq)).2
    have hcard_le : F.card ≤ Nat.card ((Fin d → H ⧸ A) × (Fin k → A)) := by
      have h := Nat.card_le_card_of_injective enc henc_inj
      rwa [Nat.card_eq_fintype_card, Fintype.card_coe] at h
    have htarget : Nat.card ((Fin d → H ⧸ A) × (Fin k → A)) ≤ 2 ^ (d ^ 2 + k ^ 2) := by
      rw [Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fin, Nat.card_fin]
      set q := Nat.card (H ⧸ A)
      set a := Nat.card A
      have hdecomp : q ^ d * a ^ k = q ^ (d - k) * (q * a) ^ k := by
        rw [mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hkd]
      rw [hdecomp, hLagrange]
      calc
        q ^ (d - k) * (2 ^ (d + k)) ^ k
            ≤ (2 ^ d) ^ (d - k) * (2 ^ (d + k)) ^ k :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hq_le _)
        _ = 2 ^ (d * (d - k) + (d + k) * k) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
        _ = 2 ^ (d ^ 2 + k ^ 2) := by
          congr 1
          zify [hkd]
          ring
    exact hcard_le.trans htarget
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
    exact Nat.zero_le _

private lemma exp_ineq (m : ℕ) (hm : 3 ≤ m) :
    let k := (m + 2) / 3
    let d := m - k
    2 * m ^ 3 + 27 * (d ^ 2 + k ^ 2) ≤ 27 * (k * (d * (d + 1) / 2)) + 12 * m ^ 2 := by
  intro k d
  set q := m / 3
  set r := m % 3
  have hm_eq : m = 3 * q + r := (Nat.div_add_mod m 3).symm
  have hr : r < 3 := Nat.mod_lt m (by decide)
  have hq : 1 ≤ q := by omega
  interval_cases r
  · have hk : k = q := by dsimp [k]; omega
    have hd : d = 2 * q := by dsimp [d]; omega
    have htri : d * (d + 1) / 2 = q * (2 * q + 1) := by
      rw [hd]
      have : 2 * q * (2 * q + 1) = 2 * (q * (2 * q + 1)) := by ring
      omega
    rw [htri, hm_eq, hk, hd]
    nlinarith
  · have hk : k = q + 1 := by dsimp [k]; omega
    have hd : d = 2 * q := by dsimp [d]; omega
    have htri : d * (d + 1) / 2 = q * (2 * q + 1) := by
      rw [hd]
      have : 2 * q * (2 * q + 1) = 2 * (q * (2 * q + 1)) := by ring
      omega
    rw [htri, hm_eq, hk, hd]
    nlinarith
  · have hk : k = q + 1 := by dsimp [k]; omega
    have hd : d = 2 * q + 1 := by dsimp [d]; omega
    have htri : d * (d + 1) / 2 = (2 * q + 1) * (q + 1) := by
      rw [hd]
      have : (2 * q + 1) * (2 * q + 1 + 1) = 2 * ((2 * q + 1) * (q + 1)) := by ring
      omega
    rw [htri, hm_eq, hk, hd]
    nlinarith

theorem higman_lower_bound : ∀ m : ℕ, 3 ≤ m → 2 ^ (2 * m ^ 3) ≤ count (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2) := by
  classical
  intro m hm
  let k := (m + 2) / 3
  let d := m - k
  have hdk_add : d + k = m := by dsimp [k, d]; omega
  have hkd : k ≤ d := by dsimp [k, d]; omega
  let S : Set (Quotient (isIsomorphicSetoid FiniteGrp.{0})) :=
    Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) '' {G : FiniteGrp.{0} | Nat.card G = 2 ^ m}
  let OrderClasses := ↥S
  let rep (i : OrderClasses) : FiniteGrp.{0} := i.property.choose
  have rep_spec (i : OrderClasses) :
      Nat.card (rep i) = 2 ^ m ∧
        Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep i) = i.val :=
    i.property.choose_spec
  have hS_fin : S.Finite := by
    change Finite OrderClasses
    let _ (i : OrderClasses) : Fintype (rep i) := Fintype.ofFinite _
    let e (i : OrderClasses) : rep i ≃ Fin (2 ^ m) :=
      Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card, (rep_spec i).1])
    let tbl (i : OrderClasses) (a b : Fin (2 ^ m)) := e i ((e i).symm a * (e i).symm b)
    apply Finite.of_injective tbl
    intro i j h
    let u := (e i).trans (e j).symm
    have hequiv : rep i ≃* rep j :=
      { toEquiv := u
        map_mul' := fun x y => by
          apply (e j).injective
          have hh := congrFun (congrFun h (e i x)) (e i y)
          simpa [tbl, u] using hh }
    apply Subtype.ext
    rw [← (rep_spec i).2, ← (rep_spec j).2]
    exact Quotient.sound ⟨InducedCategory.isoMk (F := FiniteGrp.toGrp)
      (MulEquiv.toGrpIso (X := (rep i).toGrp) (Y := (rep j).toGrp) hequiv)⟩
  let _ : Fintype OrderClasses := hS_fin.fintype
  have hg_eq : count (2 ^ m) = Fintype.card OrderClasses := by
    change S.ncard = Fintype.card ↥S
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let cls (B : Param d k) : OrderClasses :=
    ⟨Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (C2G B)),
      FiniteGrp.of (C2G B), by change Nat.card (C2G B) = 2 ^ m; rw [card_C2G, hdk_add], rfl⟩
  have hcount : Fintype.card (Param d k) ≤ Fintype.card OrderClasses * 2 ^ (d ^ 2 + k ^ 2) := by
    calc
      Fintype.card (Param d k)
          = (Finset.univ : Finset (Param d k)).card := rfl
      _ = ∑ i : OrderClasses, (Finset.univ.filter fun B : Param d k => cls B = i).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := cls) (t := Finset.univ)
            (fun _ _ => Finset.mem_univ _)]
      _ ≤ ∑ i : OrderClasses, 2 ^ (d ^ 2 + k ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hsub : (Finset.univ.filter fun B : Param d k => cls B = i) ⊆
              (Finset.univ.filter fun B : Param d k => Nonempty (C2G B ≃* rep i)) := by
            intro B hB
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hB ⊢
            have hq : Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (FiniteGrp.of (C2G B)) =
                Quotient.mk (isIsomorphicSetoid FiniteGrp.{0}) (rep i) := by
              have hval := congrArg Subtype.val hB
              exact hval.trans (rep_spec i).2.symm
            obtain ⟨v⟩ := Quotient.exact hq
            exact ⟨Iso.groupIsoToMulEquiv ((inducedFunctor FiniteGrp.toGrp).mapIso v)⟩
          exact (Finset.card_le_card hsub).trans
            (fiber_card_le hkd (rep i) (by rw [(rep_spec i).1, hdk_add]))
      _ = Fintype.card OrderClasses * 2 ^ (d ^ 2 + k ^ 2) := by
          simp
  rw [card_param, ← hg_eq] at hcount
  have hpow27 : 2 ^ (27 * (k * (d * (d + 1) / 2))) ≤
      count (2 ^ m) ^ 27 * 2 ^ (27 * (d ^ 2 + k ^ 2)) := by
    calc
      2 ^ (27 * (k * (d * (d + 1) / 2)))
          = (2 ^ (k * (d * (d + 1) / 2))) ^ 27 := by rw [← pow_mul, mul_comm]
      _ ≤ (count (2 ^ m) * 2 ^ (d ^ 2 + k ^ 2)) ^ 27 := Nat.pow_le_pow_left hcount 27
      _ = count (2 ^ m) ^ 27 * 2 ^ (27 * (d ^ 2 + k ^ 2)) := by
          rw [mul_pow, ← pow_mul, mul_comm (d ^ 2 + k ^ 2) 27]
  have hexp := exp_ineq m hm
  have hmul : 2 ^ (2 * m ^ 3) * 2 ^ (27 * (d ^ 2 + k ^ 2)) ≤
      (count (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)) * 2 ^ (27 * (d ^ 2 + k ^ 2)) := by
    calc
      2 ^ (2 * m ^ 3) * 2 ^ (27 * (d ^ 2 + k ^ 2))
          = 2 ^ (2 * m ^ 3 + 27 * (d ^ 2 + k ^ 2)) := (pow_add _ _ _).symm
      _ ≤ 2 ^ (27 * (k * (d * (d + 1) / 2)) + 12 * m ^ 2) :=
          Nat.pow_le_pow_right (by decide) hexp
      _ = 2 ^ (27 * (k * (d * (d + 1) / 2))) * 2 ^ (12 * m ^ 2) := pow_add _ _ _
      _ ≤ (count (2 ^ m) ^ 27 * 2 ^ (27 * (d ^ 2 + k ^ 2))) * 2 ^ (12 * m ^ 2) :=
          Nat.mul_le_mul_right _ hpow27
      _ = (count (2 ^ m) ^ 27 * 2 ^ (12 * m ^ 2)) * 2 ^ (27 * (d ^ 2 + k ^ 2)) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

end Erdos1160H3Proof

namespace Erdos1160LargePrime

open Erdos1160OrderClasses

private theorem count_prime_le_one {p : ℕ} (hp : p.Prime) : count p ≤ 1 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [count_eq_card]
  have h : Subsingleton (orderClasses p) := by
    constructor
    intro x y
    apply Subtype.ext
    rw [← representative_cls x, ← representative_cls y]
    exact cls_eq_of_mulEquiv (mulEquivOfPrimeCardEq (representative_card x) (representative_card y))
  simpa using Nat.card_le_card_of_injective (fun _ : orderClasses p => ())
    (fun _ _ _ => h.allEq _ _)

/-- The cyclic group and the product with a separate involution are distinct
at every binary order at least four. -/
theorem two_le_count_pow {m : ℕ} (hm : 2 ≤ m) : 2 ≤ count (2^m) := by
  let k := 2^(m-1)
  have hk : 2 ≤ k := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 1 ≤ m-1)
    simpa [k] using h
  have hk2 : 2*k = 2^m := by
    rw [← Nat.sub_add_cancel (by omega : 1 ≤ m), pow_add, pow_one, mul_comm]
  let : NeZero k := ⟨by omega⟩
  let : NeZero (2^m) := ⟨by positivity⟩
  let G := FiniteGrp.of (Multiplicative (ZMod (2^m)))
  let H := FiniteGrp.of (Multiplicative (ZMod k) × Multiplicative (ZMod 2))
  have hG : Nat.card G = 2^m := by
    change Nat.card (Multiplicative (ZMod (2^m))) = _
    simp
  have hH : Nat.card H = 2^m := by
    change Nat.card (Multiplicative (ZMod k) × Multiplicative (ZMod 2)) = _
    rw [Nat.card_prod]
    simpa [mul_comm] using hk2
  have hne : cls G ≠ cls H := by
    intro he
    let e := classMulEquiv he
    let x : G := Multiplicative.ofAdd (1 : ZMod (2^m))
    have hx : orderOf x = 2^m := by
      exact (orderOf_ofAdd_eq_addOrderOf (1 : ZMod (2^m))).trans (ZMod.addOrderOf_one _)
    have hHpow (y : H) : y^k = 1 := by
      apply Prod.ext
      · change y.1^k = 1
        have h1 := pow_card_eq_one' (x := y.1)
        simpa using h1
      · change y.2^k = 1
        have h2 : y.2^2 = 1 := by simpa using pow_card_eq_one' (x := y.2)
        have hd : 2 ∣ k := dvd_pow_self 2 (by omega : m-1 ≠ 0)
        obtain ⟨j, hj⟩ := hd
        calc
          y.2^k = y.2^(2*j) := congrArg (fun r : ℕ => y.2^r) hj
          _ = 1 := by rw [pow_mul, h2, one_pow]
    have hxp : x^k = 1 := e.injective (by rw [map_pow, hHpow, map_one])
    have hd := orderOf_dvd_of_pow_eq_one hxp
    have := Nat.le_of_dvd (by omega : 0 < k) hd
    omega
  let f (b : Bool) : orderClasses (2^m) :=
    if b then ⟨cls G, G, hG, rfl⟩ else ⟨cls H, H, hH, rfl⟩
  have hf : Function.Injective f := by
    intro b c h
    cases b <;> cases c
    · rfl
    · exact (hne (congrArg Subtype.val h).symm).elim
    · exact (hne (congrArg Subtype.val h)).elim
    · rfl
  rw [count_eq_card]
  simpa using Nat.card_le_card_of_injective f hf

/-- The full cofactor-large comparison for binary exponent one. -/
theorem compare_binary_exponent_one {p m : ℕ} (hp : p.Prime) (hlarge : 2 < p) (hm : 3 ≤ m) :
    count (2*p) ≤ count (2^m) := by
  have h := count_large_prime_upper (a := 1) (by decide) hp (by simpa using hlarge)
  rw [pow_one] at h
  refine h.trans ((Nat.mul_le_mul_left 2 (count_prime_le_one Nat.prime_two)).trans ?_)
  simpa using two_le_count_pow (by omega : 2 ≤ m)

end Erdos1160LargePrime

namespace Erdos1160LargePrime

private def centralProductHom {F Z E : Type*} [Group F] [Group Z] [Group E]
    (f : F →* E) (i : Z →* E) (hc : i.range ≤ Subgroup.center E) : F × Z →* E where
  toFun x := f x.1 * i x.2
  map_one' := by simp
  map_mul' x y := by
    change f (x.1*y.1) * i (x.2*y.2) = _
    rw [map_mul, map_mul]
    have hm := Subgroup.mem_center_iff.mp (hc ⟨x.2,rfl⟩) (f y.1)
    calc
      _ = f x.1 * (f y.1 * i x.2) * i y.2 := by group
      _ = _ := by rw [hm]; group

private theorem centralProductHom_surj {F Z E Q : Type*}
    [Group F] [Group Z] [Group E] [Group Q]
    (f : F →* E) (i : Z →* E) (q : E →* Q) (hc : i.range ≤ Subgroup.center E)
    (hk : q.ker = i.range) (hsurj : Function.Surjective (q.comp f)) :
    Function.Surjective (centralProductHom f i hc) := by
  intro e
  obtain ⟨x,hx⟩ := hsurj (q e)
  have hkx : (f x)⁻¹ * e ∈ q.ker := by
    change q ((f x)⁻¹ * e) = 1
    change q (f x) = q e at hx
    rw [map_mul, map_inv, hx, inv_mul_cancel]
  obtain ⟨z,hz⟩ := hk ▸ hkx
  refine ⟨(x,z),?_⟩
  change f x * i z = e
  rw [hz, mul_inv_cancel_left]

/-- Two central extensions with the same relator values are isomorphic.
The group `F` is usually the free group on the chosen quotient generators. -/
noncomputable def central_extension_equiv_of_relators
    {F Z E E' Q : Type*} [Group F] [Group Z] [Group E] [Group E'] [Group Q]
    (f : F →* E) (g : F →* E') (i : Z →* E) (j : Z →* E')
    (q : E →* Q) (q' : E' →* Q) (S : Set F)
    (hi : Function.Injective i) (hj : Function.Injective j)
    (hci : i.range ≤ Subgroup.center E) (hcj : j.range ≤ Subgroup.center E')
    (hki : q.ker = i.range) (hkj : q'.ker = j.range)
    (hquot : q.comp f = q'.comp g) (hs : Function.Surjective (q.comp f))
    (hpres : (q.comp f).ker = Subgroup.normalClosure S)
    (hrel : ∀ x ∈ S, ∃ z, f x = i z ∧ g x = j z) : E ≃* E' := by
  let D : Subgroup F :=
    { carrier := {x | ∃ z, f x = i z ∧ g x = j z}
      one_mem' := ⟨1, by simp, by simp⟩
      mul_mem' := by
        rintro a b ⟨z,hf,hg⟩ ⟨w,hf',hg'⟩
        exact ⟨z*w, by rw [map_mul,map_mul,hf,hf'], by rw [map_mul,map_mul,hg,hg']⟩
      inv_mem' := by
        rintro a ⟨z,hf,hg⟩
        exact ⟨z⁻¹, by rw [map_inv,map_inv,hf], by rw [map_inv,map_inv,hg]⟩ }
  let : D.Normal := ⟨by
    rintro x ⟨z,hf,hg⟩ w
    have h1 := Subgroup.mem_center_iff.mp (hci ⟨z,rfl⟩) (f w)
    have h2 := Subgroup.mem_center_iff.mp (hcj ⟨z,rfl⟩) (g w)
    exact ⟨z, by simp only [map_mul,map_inv,hf]; rw [h1]; group,
      by simp only [map_mul,map_inv,hg]; rw [h2]; group⟩⟩
  have hsub : (q.comp f).ker ≤ D := by
    rw [hpres]
    exact Subgroup.normalClosure_le_normal hrel
  let ef := centralProductHom f i hci
  let eg := centralProductHom g j hcj
  have hf : Function.Surjective ef := centralProductHom_surj f i q hci hki hs
  have hg : Function.Surjective eg := centralProductHom_surj g j q' hcj hkj (hquot ▸ hs)
  have hqi (z : Z) : q (i z) = 1 := MonoidHom.mem_ker.mp (hki ▸ ⟨z,rfl⟩)
  have hqj (z : Z) : q' (j z) = 1 := MonoidHom.mem_ker.mp (hkj ▸ ⟨z,rfl⟩)
  have hker : ef.ker = eg.ker := by
    ext ⟨x,z⟩
    change (f x * i z = 1) ↔ (g x * j z = 1)
    have hqfg : q (f x) = q' (g x) := congrArg (fun a : F →* Q => a x) hquot
    constructor
    · intro h
      have hx : q (f x) = 1 := by simpa [map_mul,hqi] using congrArg q h
      obtain ⟨w,hw,hw'⟩ := hsub hx
      rw [hw, ← map_mul, ← i.map_one] at h
      rw [hw', ← map_mul, hi h, map_one]
    · intro h
      have hx' : q' (g x) = 1 := by simpa [map_mul,hqj] using congrArg q' h
      obtain ⟨w,hw,hw'⟩ := hsub (hqfg.trans hx')
      rw [hw', ← map_mul, ← j.map_one] at h
      rw [hw, ← map_mul, hj h, map_one]
  exact ((QuotientGroup.quotientKerEquivOfSurjective ef hf).symm.trans
    (QuotientGroup.quotientMulEquivOfEq hker)).trans
      (QuotientGroup.quotientKerEquivOfSurjective eg hg)

end Erdos1160LargePrime

namespace Erdos1160LargePrime

open Erdos1160OrderClasses

/-- A marked presentation with exactly `r` relator slots, allowing repeated
or trivial relators. -/
structure MarkedPresentation (Q : Type) [Group Q] (d r : ℕ) where
  pi : FreeGroup (Fin d) →* Q
  onto : Function.Surjective pi
  relator : Fin r → FreeGroup (Fin d)
  kernel : pi.ker = Subgroup.normalClosure (Set.range relator)

/-- A marked copy of a central binary kernel. -/
private structure BinaryKernel (G : Type) [Group G] where
  subgroup : Subgroup G
  central : subgroup ≤ Subgroup.center G
  card_two : Nat.card subgroup = 2

private instance {G : Type} [Group G] (K : BinaryKernel G) : K.subgroup.Normal :=
  ⟨by
    intro x hx g
    have h := Subgroup.mem_center_iff.mp (K.central hx) g
    simpa [h, mul_assoc] using hx⟩

private theorem exists_binary_kernel (G : Type) [Group G] [Finite G] {a : ℕ}
    (hG : Nat.card G = 2^(a+1)) : Nonempty (BinaryKernel G) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k,hk,hcenter⟩ := IsPGroup.card_center_eq_prime_pow hG (Nat.succ_pos a)
  have hd : 2^1 ∣ Nat.card (Subgroup.center G) := by
    rw [hcenter]
    exact pow_dvd_pow 2 (by omega)
  obtain ⟨S,hS⟩ := Sylow.exists_subgroup_card_pow_prime (G := Subgroup.center G) 2 hd
  let K := S.map (Subgroup.center G).subtype
  have hK : Nat.card K = 2 := by
    rw [← Nat.card_congr (Subgroup.equivMapOfInjective S (Subgroup.center G).subtype
      Subtype.val_injective).toEquiv]
    simpa using hS
  have hc : K ≤ Subgroup.center G := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  exact ⟨⟨K,hc,hK⟩⟩

private theorem BinaryKernel.quotient_card {G : Type} [Group G] [Finite G]
    (K : BinaryKernel G) {a : ℕ} (hG : Nat.card G = 2^(a+1)) :
    Nat.card (G ⧸ K.subgroup) = 2^a := by
  have h := K.subgroup.card_eq_card_quotient_mul_card_subgroup
  rw [hG,pow_succ,K.card_two] at h
  omega

private abbrev Two := Multiplicative (ZMod 2)
private theorem card_two : Nat.card Two = 2 := by simp [Two]

private structure Lifts {Q E : Type} [Group Q] [Group E] {d r : ℕ}
    (P : MarkedPresentation Q d r) where
  q : E →* Q
  kernelMap : Two →* E
  kernelInjective : Function.Injective kernelMap
  central : kernelMap.range ≤ Subgroup.center E
  exactness : q.ker = kernelMap.range
  lift : FreeGroup (Fin d) →* E
  lifts : q.comp lift = P.pi

private theorem relator_in_range {Q E : Type} [Group Q] [Group E] {d r : ℕ}
    {P : MarkedPresentation Q d r} (L : Lifts (E := E) P) (b : Fin r) :
    L.lift (P.relator b) ∈ L.kernelMap.range := by
  rw [← L.exactness]
  change (L.q.comp L.lift) (P.relator b) = 1
  rw [L.lifts, ← MonoidHom.mem_ker, P.kernel]
  exact Subgroup.subset_normalClosure ⟨b,rfl⟩

private noncomputable def liftMark {Q E : Type} [Group Q] [Group E] {d r : ℕ}
    {P : MarkedPresentation Q d r} (L : Lifts (E := E) P) (b : Fin r) : Two :=
  (relator_in_range L b).choose

private theorem liftMark_spec {Q E : Type} [Group Q] [Group E] {d r : ℕ}
    {P : MarkedPresentation Q d r} (L : Lifts (E := E) P) (b : Fin r) :
    L.kernelMap (liftMark L b) = L.lift (P.relator b) :=
  (relator_in_range L b).choose_spec

private noncomputable def Lifts.equivOfMark {Q E E' : Type}
    [Group Q] [Group E] [Group E'] {d r : ℕ}
    {P : MarkedPresentation Q d r} (L : Lifts (E := E) P) (L' : Lifts (E := E') P)
    (h : liftMark L = liftMark L') : E ≃* E' :=
  central_extension_equiv_of_relators L.lift L'.lift L.kernelMap L'.kernelMap
    L.q L'.q _ L.kernelInjective L'.kernelInjective L.central L'.central
    L.exactness L'.exactness (L.lifts.trans L'.lifts.symm) (L.lifts ▸ P.onto)
    (L.lifts.symm ▸ P.kernel) (by
      rintro _ ⟨b,rfl⟩
      exact ⟨liftMark L b,(liftMark_spec L b).symm,
        by rw [congrFun h b, liftMark_spec]⟩)

private noncomputable def makeLifts {Q E : Type} [Group Q] [Group E] {d r : ℕ}
    (P : MarkedPresentation Q d r) (K : BinaryKernel E) (eqv : E ⧸ K.subgroup ≃* Q) :
    Lifts (E := E) P := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let q := eqv.toMonoidHom.comp (QuotientGroup.mk' K.subgroup)
  have hq : Function.Surjective q := eqv.surjective.comp (QuotientGroup.mk'_surjective _)
  let ek : Two ≃* K.subgroup := mulEquivOfPrimeCardEq card_two K.card_two
  let j := K.subgroup.subtype.comp ek.toMonoidHom
  let x (i : Fin d) := (hq (P.pi (FreeGroup.of i))).choose
  have hx (i : Fin d) : q (x i) = P.pi (FreeGroup.of i) := (hq _).choose_spec
  have hjrange : j.range = K.subgroup := by
    ext e
    constructor
    · rintro ⟨z,rfl⟩
      exact (ek z).property
    · intro he
      exact ⟨ek.symm ⟨e,he⟩,congrArg Subtype.val (ek.apply_symm_apply _)⟩
  refine ⟨q,j,Subtype.val_injective.comp ek.injective,hjrange ▸ K.central,?_,
    FreeGroup.lift x,?_⟩
  · rw [hjrange]
    ext e
    change eqv (QuotientGroup.mk' K.subgroup e) = 1 ↔ e ∈ K.subgroup
    rw [← eqv.map_one, eqv.injective.eq_iff]
    exact QuotientGroup.eq_one_iff e
  · apply FreeGroup.ext_hom
    intro i
    simpa using hx i

private theorem same_index_same_mark {I E E' : Type} [Group E] [Group E']
    {Q : I → Type} [∀ i, Group (Q i)] {d r : ℕ}
    {D : ∀ i, MarkedPresentation (Q i) d r} {i j : I}
    (L : Lifts (E := E) (D i)) (L' : Lifts (E := E') (D j))
    (h : i = j) (hm : liftMark L = liftMark L') : Nonempty (E ≃* E') := by
  subst j
  exact ⟨L.equivOfMark L' hm⟩

/-- At a fixed binary exponent, `r` relator slots in presentations of the
quotients allow at most `2^r` central extensions per quotient class. -/
theorem binary_count_succ_le {a d r : ℕ}
    (hpres : ∀ i : orderClasses (2^a), Nonempty (MarkedPresentation (representative i) d r)) :
    count (2^(a+1)) ≤ count (2^a)*2^r := by
  classical
  let I := orderClasses (2^a)
  let J := orderClasses (2^(a+1))
  let E (x : J) := representative x
  let K (x : J) : BinaryKernel (E x) :=
    (exists_binary_kernel (E x) (representative_card x)).some
  let i (x : J) : I :=
    ⟨cls (FiniteGrp.of (E x ⧸ (K x).subgroup)), _,
      (K x).quotient_card (representative_card x), rfl⟩
  let D (c : I) : MarkedPresentation (representative c) d r := (hpres c).some
  let L (x : J) : Lifts (E := E x) (D (i x)) :=
    makeLifts (D (i x)) (K x) (classMulEquiv (representative_cls (i x)).symm)
  let encode (x : J) : I × (Fin r → Two) := (i x, liftMark (L x))
  have hi : Function.Injective encode := by
    intro x y h
    have hc : i x = i y := congrArg Prod.fst h
    have hm : liftMark (L x) = liftMark (L y) := congrArg Prod.snd h
    have key (c : I) (L' : Lifts (E := E y) (D c)) (he : i x = c)
        (hh : liftMark (L x) = liftMark L') : Nonempty (E x ≃* E y) := by
      subst c
      exact ⟨(L x).equivOfMark L' hh⟩
    obtain ⟨eqv⟩ := key (i y) (L y) hc hm
    apply Subtype.ext
    rw [← representative_cls x, ← representative_cls y]
    exact cls_eq_of_mulEquiv eqv
  have h := Nat.card_le_card_of_injective encode hi
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, card_two] at h
  exact h

private def twoGenerator : Two := Multiplicative.ofAdd (1 : ZMod 2)

private theorem twoGenerator_ne_one : twoGenerator ≠ 1 := by decide

private theorem twoGenerator_order : orderOf twoGenerator = 2 :=
  (orderOf_ofAdd_eq_addOrderOf (1 : ZMod 2)).trans (ZMod.addOrderOf_one 2)

private theorem two_cases (z : Two) : z = 1 ∨ z = twoGenerator := by decide +revert

private def markBit (z : Two) : ℕ := if z = 1 then 0 else 1

private theorem twoGenerator_pow_markBit (z : Two) : twoGenerator ^ markBit z = z := by
  rcases two_cases z with rfl | rfl
  · simp [markBit]
  · simp [markBit,twoGenerator_ne_one]

/-- A central extension by a group of order two adds one generator,
one power relation and one commutation relation per old generator. -/
private noncomputable def presentation_of_lifts {Q E : Type} [Group Q] [Group E]
    {d r : ℕ} {P : MarkedPresentation Q d r} (L : Lifts (E := E) P) :
    MarkedPresentation E (d+1) (r+(d+1)) := by
  classical
  let U := FreeGroup (Fin (d+1))
  let inc : FreeGroup (Fin d) →* U := FreeGroup.map Fin.castSucc
  let z : U := FreeGroup.of (Fin.last d)
  let ez := L.kernelMap twoGenerator
  let x : Fin (d+1) → E := Fin.lastCases ez fun i => L.lift (FreeGroup.of i)
  let fe : U →* E := FreeGroup.lift x
  have hfe_inc : fe.comp inc = L.lift := by
    apply FreeGroup.ext_hom
    intro i
    change FreeGroup.lift x (FreeGroup.map Fin.castSucc (FreeGroup.of i)) = _
    rw [FreeGroup.map.of, FreeGroup.lift_apply_of]
    exact Fin.lastCases_castSucc i
  have hfe_z : fe z = ez := by
    change FreeGroup.lift x (FreeGroup.of (Fin.last d)) = _
    rw [FreeGroup.lift_apply_of]
    exact Fin.lastCases_last
  have hez_mem : ez ∈ L.q.ker := L.exactness ▸ ⟨twoGenerator,rfl⟩
  have hez_pow : ez^2 = 1 := by
    have hz : twoGenerator^2 = 1 := by
      simpa only [twoGenerator_order] using pow_orderOf_eq_one twoGenerator
    rw [← map_pow,hz,map_one]
  have hfe_surj : Function.Surjective fe := by
    intro e
    obtain ⟨w,hw⟩ := P.onto (L.q e)
    have hq : L.q (fe (inc w)) = L.q e := by
      change (L.q.comp (fe.comp inc)) w = L.q e
      rw [hfe_inc,L.lifts,hw]
    have hv : (fe (inc w))⁻¹*e ∈ L.kernelMap.range := by
      rw [← L.exactness]
      change L.q ((fe (inc w))⁻¹*e) = 1
      rw [map_mul,map_inv,hq,inv_mul_cancel]
    obtain ⟨t,ht⟩ := hv
    refine ⟨inc w * z ^ markBit t,?_⟩
    rw [map_mul,map_pow,hfe_z,← map_pow,twoGenerator_pow_markBit,ht,mul_inv_cancel_left]
  let old (i : Fin r) : U := inc (P.relator i) * (z ^ markBit (liftMark L i))⁻¹
  let new : Fin (d+1) → U :=
    Fin.lastCases (z^2) fun i => z * FreeGroup.of i.castSucc * z⁻¹ * (FreeGroup.of i.castSucc)⁻¹
  let rel : Fin (r+(d+1)) → U := Fin.addCases old new
  let R : Set U := Set.range rel
  let T := PresentedGroup R
  let t : U →* T := PresentedGroup.mk R
  have hOldT (b : Fin r) : t (old b) = 1 := by
    apply PresentedGroup.one_of_mem
    exact ⟨b.castAdd _, by simp [rel]⟩
  have hNewT (b : Fin (d+1)) : t (new b) = 1 := by
    apply PresentedGroup.one_of_mem
    exact ⟨b.natAdd r, by simp [rel]⟩
  have hrel : ∀ u ∈ R, fe u = 1 := by
    rintro _ ⟨b,rfl⟩
    refine Fin.addCases (fun i => ?_) (fun j => ?_) b
    · simp only [rel,Fin.addCases_left,old]
      rw [map_mul,map_inv,map_pow fe z,hfe_z]
      change (fe.comp inc) (P.relator i) * (ez ^ markBit (liftMark L i))⁻¹ = 1
      rw [hfe_inc,← map_pow,twoGenerator_pow_markBit,liftMark_spec,mul_inv_cancel]
    · simp only [rel,Fin.addCases_right]
      refine Fin.lastCases ?_ (fun i => ?_) j
      · simpa [new,hfe_z,map_pow] using hez_pow
      · simp only [new,Fin.lastCases_castSucc]
        rw [map_mul,map_mul,map_mul,map_inv fe z,map_inv fe (FreeGroup.of i.castSucc),hfe_z]
        have hc := Subgroup.mem_center_iff.mp (L.central ⟨twoGenerator,rfl⟩)
          (fe (FreeGroup.of i.castSucc))
        rw [← hc]
        change fe (FreeGroup.of i.castSucc) * ez * ez⁻¹ * (fe (FreeGroup.of i.castSucc))⁻¹ = 1
        group
  let g : T →* E := PresentedGroup.toGroup hrel
  have hgcomp : g.comp t = fe := rfl
  let zt := t z
  have hzt_sq : zt^2 = 1 := by simpa [new,zt,map_pow] using hNewT (Fin.last d)
  have hzt_center : zt ∈ Subgroup.center T := by
    have hh : zt ∈ Subgroup.centralizer
        (Set.range (PresentedGroup.of : Fin (d+1) → T)) := by
      apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨b,rfl⟩
      refine Fin.lastCases (by rfl) (fun i => ?_) b
      have h := hNewT i.castSucc
      simp only [new,Fin.lastCases_castSucc,map_mul] at h
      change t (FreeGroup.of i.castSucc) * zt = zt * t (FreeGroup.of i.castSucc)
      change zt * t (FreeGroup.of i.castSucc) * zt⁻¹ * (t (FreeGroup.of i.castSucc))⁻¹ = 1 at h
      calc
        _ = zt * t (FreeGroup.of i.castSucc) * zt⁻¹ *
            (t (FreeGroup.of i.castSucc))⁻¹ *
            (t (FreeGroup.of i.castSucc) * zt) := by rw [h]; simp
        _ = _ := by group
    rwa [← Subgroup.centralizer_closure, PresentedGroup.closure_range_of,
      Subgroup.coe_top, Subgroup.centralizer_univ] at hh
  let Z := Subgroup.zpowers zt
  have hZcent : Z ≤ Subgroup.center T := Subgroup.zpowers_le.mpr hzt_center
  let : Z.Normal := ⟨by
    intro w hw b
    have hc := Subgroup.mem_center_iff.mp (hZcent hw) b
    simpa [hc,mul_assoc] using hw⟩
  let At := T ⧸ Z
  let ta : T →* At := QuotientGroup.mk' Z
  let toAt : U →* At := ta.comp t
  have haz : toAt z = 1 := QuotientGroup.eq_one_iff _ |>.mpr (Subgroup.mem_zpowers _)
  let oldAt := toAt.comp inc
  have hOldA (b : Fin r) : oldAt (P.relator b) = 1 := by
    have h := congrArg ta (hOldT b)
    change toAt (inc (P.relator b) * (z ^ markBit (liftMark L b))⁻¹) = ta 1 at h
    rw [map_mul,map_inv,map_pow toAt z,haz,one_pow,inv_one,mul_one,map_one] at h
    exact h
  have hkerold : P.pi.ker ≤ oldAt.ker := by
    rw [P.kernel]
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨b,rfl⟩
    exact hOldA b
  let eQ := QuotientGroup.quotientKerEquivOfSurjective P.pi P.onto
  let qa : Q →* At := (QuotientGroup.lift _ oldAt hkerold).comp eQ.symm.toMonoidHom
  have hqa : qa.comp P.pi = oldAt := by
    apply MonoidHom.ext
    intro w
    change QuotientGroup.lift _ oldAt hkerold (eQ.symm (P.pi w)) = oldAt w
    have hw : eQ.symm (P.pi w) = QuotientGroup.mk' P.pi.ker w :=
      eQ.symm_apply_eq.mpr rfl
    rw [hw]
    rfl
  let drop : U →* FreeGroup (Fin d) :=
    FreeGroup.lift (Fin.lastCases 1 FreeGroup.of)
  have hfactor : (qa.comp P.pi).comp drop = toAt := by
    rw [hqa]
    apply FreeGroup.ext_hom
    intro b
    refine Fin.lastCases ?_ (fun i => ?_) b
    · simp [drop,z,haz]
    · simp [drop,oldAt]
      change toAt (FreeGroup.map Fin.castSucc (FreeGroup.of i)) = _
      rw [FreeGroup.map.of]
  have hqa_surj : Function.Surjective qa := by
    have honto : Function.Surjective toAt := (QuotientGroup.mk'_surjective _).comp
      (PresentedGroup.mk_surjective _)
    intro a
    obtain ⟨w,hw⟩ := honto a
    exact ⟨P.pi (drop w), (DFunLike.congr_fun hfactor w).trans hw⟩
  have hAtker : Z ≤ (L.q.comp g).ker := by
    apply Subgroup.zpowers_le.mpr
    change L.q (g (t z)) = 1
    rw [show g (t z) = fe z from DFunLike.congr_fun hgcomp z,hfe_z]
    exact hez_mem
  let aq : At →* Q := QuotientGroup.lift _ (L.q.comp g) hAtker
  have hleft : Function.LeftInverse aq qa := by
    intro y
    obtain ⟨w,rfl⟩ := P.onto y
    have hw := DFunLike.congr_fun hqa w
    change qa (P.pi w) = ta (t (inc w)) at hw
    rw [hw]
    change L.q (g (t (inc w))) = P.pi w
    rw [show g (t (inc w)) = fe (inc w) from DFunLike.congr_fun hgcomp _]
    change (L.q.comp (fe.comp inc)) w = P.pi w
    rw [hfe_inc,L.lifts]
  have haqinj : Function.Injective aq := by
    intro x₁ x₂ hx
    obtain ⟨q₁,rfl⟩ := hqa_surj x₁
    obtain ⟨q₂,rfl⟩ := hqa_surj x₂
    rw [hleft,hleft] at hx
    rw [hx]
  have hg_inj : Function.Injective g := by
    apply (g.ker_eq_bot_iff).mp
    apply le_antisymm ?_ bot_le
    intro y hy
    change g y = 1 at hy
    have ht : ta y = 1 := haqinj (by change L.q (g y) = aq 1; rw [hy,map_one,map_one])
    have hzpow : y ∈ Z := QuotientGroup.eq_one_iff _ |>.mp ht
    obtain ⟨n,rfl⟩ := hzpow
    change zt^n = 1
    have ht2 : zt^(2:ℤ) = 1 := by simpa using hzt_sq
    have he : g zt = ez := (DFunLike.congr_fun hgcomp z).trans hfe_z
    have hpow : twoGenerator ^ n = 1 := by
      apply L.kernelInjective
      rw [map_zpow,map_one]
      simpa [map_zpow,he,ez] using hy
    have hd : (2:ℤ) ∣ n := by
      simpa [twoGenerator_order] using (orderOf_dvd_iff_zpow_eq_one.mpr hpow)
    obtain ⟨v,rfl⟩ := hd
    rw [zpow_mul,ht2,one_zpow]
  refine ⟨fe,hfe_surj,rel,?_⟩
  rw [← hgcomp, ← QuotientGroup.ker_mk' (Subgroup.normalClosure R)]
  ext w
  change (g (t w) = 1) ↔ t w = 1
  rw [← g.map_one,hg_inj.eq_iff]

private def triangle : ℕ → ℕ
  | 0 => 0
  | a+1 => triangle a+(a+1)

private def pcExponent : ℕ → ℕ
  | 0 => 0
  | a+1 => pcExponent a+triangle a

private theorem triangle_eq (a : ℕ) : 2*triangle a = a*(a+1) := by
  induction a with
  | zero => decide
  | succ a ih => simp only [triangle]; nlinarith only [ih]

private theorem pcExponent_eq (a : ℕ) : 6*pcExponent a+a = a^3 := by
  induction a with
  | zero => decide
  | succ a ih =>
    have ht := triangle_eq a
    simp only [pcExponent]
    nlinarith only [ih,ht]

private theorem binary_presentations (a : ℕ) :
    ∀ (G : Type) [Group G] [Finite G], Nat.card G = 2^a →
      Nonempty (MarkedPresentation G a (triangle a)) := by
  induction a with
  | zero =>
    intro G _ _ hG
    have hcard : Nat.card G = 1 := by simpa using hG
    let : Subsingleton G := (Nat.card_eq_one_iff_unique.mp hcard).1
    let q : FreeGroup (Fin 0) →* G := FreeGroup.lift Fin.elim0
    have hsurj : Function.Surjective q := fun y => ⟨1,Subsingleton.elim _ _⟩
    have hid : MonoidHom.id (FreeGroup (Fin 0)) = 1 :=
      FreeGroup.ext_hom _ _ fun i => i.elim0
    have hw (w : FreeGroup (Fin 0)) : w = 1 := DFunLike.congr_fun hid w
    refine ⟨⟨q,hsurj,Fin.elim0,?_⟩⟩
    ext w
    rw [hw w]
    exact iff_of_true (one_mem _) (one_mem _)
  | succ a ih =>
    intro G _ _ hG
    let K := (exists_binary_kernel G hG).some
    obtain ⟨P⟩ := ih (G ⧸ K.subgroup) (K.quotient_card hG)
    exact ⟨presentation_of_lifts (makeLifts P K (MulEquiv.refl _))⟩

private theorem count_one_le : count 1 ≤ 1 := by
  rw [count_eq_card]
  refine le_trans (Nat.card_le_card_of_injective (fun _ : orderClasses 1 => ()) ?_) (by simp)
  intro x y _
  apply Subtype.ext
  rw [← representative_cls x, ← representative_cls y]
  let : Subsingleton (representative x) :=
    (Nat.card_eq_one_iff_unique.mp (representative_card x)).1
  let : Subsingleton (representative y) :=
    (Nat.card_eq_one_iff_unique.mp (representative_card y)).1
  exact cls_eq_of_mulEquiv (MulEquiv.ofBijective (1 : representative x →* representative y)
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨1,Subsingleton.elim _ _⟩⟩)

private theorem count_le_pcExponent (a : ℕ) : count (2^a) ≤ 2^pcExponent a := by
  induction a with
  | zero => simpa [pcExponent] using count_one_le
  | succ a ih =>
    calc
      _ ≤ count (2^a)*2^triangle a := binary_count_succ_le
        (fun i => binary_presentations a (representative i) (representative_card i))
      _ ≤ 2^pcExponent a * 2^triangle a := Nat.mul_le_mul_right _ ih
      _ = _ := by rw [← pow_add]; rfl

/-- The power-commutator bound used in the large-prime comparison. -/
theorem power_commutator_count (a : ℕ) : count (2^a) ≤ 2^((a^3-a)/6) := by
  have h := pcExponent_eq a
  have he : pcExponent a = (a^3-a)/6 := by omega
  simpa [← he] using count_le_pcExponent a

end Erdos1160LargePrime

namespace Erdos1160LargePrime

open Erdos1160OrderClasses

theorem cubic_margin {a m : ℕ} (ha : 4 ≤ a) (hm : 2*a+1 ≤ m) :
    27 * ((a^3-a)/6+a) + 12*m^2 ≤ 2*m^3 := by
  have ha' : a ≤ a^3 := Nat.le_self_pow (by decide : 3 ≠ 0) a
  have hdiv := Nat.mul_div_le (a^3-a) 6
  have hdiv' : 6 * ((a^3-a)/6+a) ≤ a^3+5*a := by omega
  have hexp : 27*(a^3+5*a) + 72*m^2 ≤ 12*m^3 := by
    let u := a-4
    let v := m-(2*a+1)
    have hu : a = 4+u := by dsimp [u]; omega
    have hv : m = 2*a+1+v := by dsimp [v]; omega
    rw [hv, hu]
    calc
      _ ≤ 27*((4+u)^3+5*(4+u)) + 72*(2*(4+u)+1+v)^2 +
          (648+1809*u+1620*v+684*u^2+1008*u*v+252*v^2+
            69*u^3+144*u^2*v+72*u*v^2+12*v^3) := Nat.le_add_right _ _
      _ = _ := by ring
  nlinarith only [hdiv', hexp]

theorem endpoint_ge_twice_exponent_add_one {a p m : ℕ}
    (hpbig : 2^a < p) (hm : 2^a*p < 2^m) : 2*a+1 ≤ m := by
  have hpow : 2^(2*a) < 2^m := calc
    _ = 2^a*2^a := by rw [two_mul, pow_add]
    _ < 2^a*p := Nat.mul_lt_mul_of_pos_left hpbig (by positivity)
    _ < _ := hm
  by_contra! hn
  exact (Nat.not_le_of_gt hpow) (Nat.pow_le_pow_right (by decide) (by omega))

theorem compare_of_pc_and_margin {a p m : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hpbig : 2^a < p) (hm : 3 ≤ m)
    (hpc : count (2^a) ≤ 2^((a^3-a)/6))
    (hmargin : 27*((a^3-a)/6+a) + 12*m^2 ≤ 2*m^3) :
    count (2^a*p) ≤ count (2^m) := by
  let E := (a^3-a)/6+a
  have htop : count (2^a*p) ≤ 2^E := calc
    _ ≤ 2^a*count (2^a) := count_large_prime_upper ha hp hpbig
    _ ≤ 2^a*2^((a^3-a)/6) := Nat.mul_le_mul_left _ hpc
    _ = _ := by rw [← pow_add]; congr 1; omega
  have hhigman := Erdos1160H3Proof.higman_lower_bound m hm
  have hpowcmp : (2^E)^27 * 2^(12*m^2) ≤ count (2^m)^27 * 2^(12*m^2) := by
    rw [← pow_mul, ← pow_add, mul_comm E]
    exact (Nat.pow_le_pow_right (by decide) hmargin).trans hhigman
  have hcmp : (2^E)^27 ≤ count (2^m)^27 :=
    Nat.le_of_mul_le_mul_right hpowcmp (by positivity)
  exact htop.trans ((Nat.pow_le_pow_iff_left (by decide : 27 ≠ 0)).mp hcmp)

/-- A power-commutator count at order `2^a` suffices for the large-prime
leaf when `a ≥ 4`. The comparison uses the lower bound at the actual
dyadic endpoint. -/
theorem compare_of_pc_upper {a p m : ℕ} (ha : 4 ≤ a) (hp : p.Prime)
    (hpbig : 2^a < p) (hm : 2^a*p < 2^m)
    (hpc : count (2^a) ≤ 2^((a^3-a)/6)) :
    count (2^a*p) ≤ count (2^m) := by
  have ham := endpoint_ge_twice_exponent_add_one hpbig hm
  exact compare_of_pc_and_margin (by omega) hp hpbig (by omega) hpc (cubic_margin ha ham)

end Erdos1160LargePrime

namespace Erdos1160LargePrime

open Erdos1160OrderClasses

private theorem margin_two {m : ℕ} (hm : 7 ≤ m) :
    27 * ((2^3-2)/6+2) + 12*m^2 ≤ 2*m^3 := by
  let t := m-7
  have ht : m = 7+t := by dsimp [t]; omega
  rw [ht]
  norm_num only
  calc
    81 + 12*(7+t)^2 ≤ 81 + 12*(7+t)^2 + (17+126*t+30*t^2+2*t^3) :=
      Nat.le_add_right _ _
    _ = _ := by ring

private theorem margin_three {m : ℕ} (hm : 8 ≤ m) :
    27 * ((3^3-3)/6+3) + 12*m^2 ≤ 2*m^3 := by
  let t := m-8
  have ht : m = 8+t := by dsimp [t]; omega
  rw [ht]
  norm_num only
  calc
    189 + 12*(8+t)^2 ≤ 189 + 12*(8+t)^2 + (67+192*t+36*t^2+2*t^3) :=
      Nat.le_add_right _ _
    _ = _ := by ring

/-- Assuming the power-commutator count and three small endpoint bounds,
this proves the exact conclusion of the large-prime leaf R2.H4.R1.H3.
The quotient cardinality `count` is definitionally the same as `Erdos1160.g`. -/
theorem large_prime_leaf_of_counts
    (hpc : ∀ a : ℕ, count (2^a) ≤ 2^((a^3-a)/6))
    (h32 : 8 ≤ count 32) (h64 : 8 ≤ count 64) (h128 : 128 ≤ count 128) :
    ∀ a p m : ℕ, 1 ≤ a → p.Prime → Odd p → 2^a < p →
      3 ≤ m → 2^(m-1) < 2^a*p → 2^a*p < 2^m →
      count (2^a*p) ≤ count (2^m) := by
  intro a p m ha hp _ hpbig hm _ hupper
  have hmin := endpoint_ge_twice_exponent_add_one hpbig hupper
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a := by omega
  rcases hcases with rfl | rfl | rfl | h4
  · simpa using compare_binary_exponent_one hp (by simpa using hpbig) hm
  · by_cases h7 : 7 ≤ m
    · exact compare_of_pc_and_margin ha hp hpbig hm (hpc 2) (margin_two h7)
    · have hm_cases : m = 5 ∨ m = 6 := by omega
      have hb : count (2^2*p) ≤ 8 :=
        (count_large_prime_upper ha hp hpbig).trans (by
          have h := Nat.mul_le_mul_left (2^2) (hpc 2)
          norm_num at h ⊢
          exact h)
      rcases hm_cases with rfl | rfl
      · exact hb.trans h32
      · exact hb.trans h64
  · by_cases h8 : 8 ≤ m
    · exact compare_of_pc_and_margin ha hp hpbig hm (hpc 3) (margin_three h8)
    · have h7 : m = 7 := by omega
      subst m
      refine (count_large_prime_upper ha hp hpbig).trans (le_trans ?_ h128)
      have h := Nat.mul_le_mul_left (2^3) (hpc 3)
      norm_num at h ⊢
      exact h
  · exact compare_of_pc_upper h4 hp hpbig hupper (hpc a)

/-- The large-prime leaf reduces to these three finite lower bounds. -/
theorem large_prime_leaf_of_small_endpoints
    (h32 : 8 ≤ count 32) (h64 : 8 ≤ count 64) (h128 : 128 ≤ count 128) :
    ∀ a p m : ℕ, 1 ≤ a → p.Prime → Odd p → 2^a < p →
      3 ≤ m → 2^(m-1) < 2^a*p → 2^a*p < 2^m →
      count (2^a*p) ≤ count (2^m) :=
  large_prime_leaf_of_counts power_commutator_count h32 h64 h128

/-- The unrestricted large-prime comparison above dyadic exponent seven. -/
theorem large_prime_comparison_from_eight {a p m : ℕ} (ha : 1 ≤ a) (hp : p.Prime)
    (hpbig : 2^a < p) (hm : 8 ≤ m) (hupper : 2^a*p < 2^m) :
    count (2^a*p) ≤ count (2^m) := by
  have hcases : a = 1 ∨ a = 2 ∨ a = 3 ∨ 4 ≤ a := by omega
  rcases hcases with rfl | rfl | rfl | h4
  · simpa using compare_binary_exponent_one hp (by simpa using hpbig) (by omega : 3 ≤ m)
  · exact compare_of_pc_and_margin ha hp hpbig (by omega) (power_commutator_count 2)
      (margin_two (by omega))
  · exact compare_of_pc_and_margin ha hp hpbig (by omega) (power_commutator_count 3)
      (margin_three hm)
  · exact compare_of_pc_upper h4 hp hpbig hupper (power_commutator_count a)

end Erdos1160LargePrime

namespace Erdos1160LargePrime

open Erdos1160OrderClasses

private abbrev C (n : ℕ) := Multiplicative (ZMod n)

private structure Model where
  T : Type
  [group : Group T]
  [fintype : Fintype T]
  [dec : DecidableEq T]

attribute [instance] Model.group Model.fintype Model.dec

private abbrev model (T : Type) [Group T] [Fintype T] [DecidableEq T] : Model := ⟨T⟩

private def examples : Fin 8 → Model :=
  ![model (C 32), model (C 16 × C 2), model (C 8 × C 4), model (C 8 × C 2 × C 2),
    model (C 4 × C 4 × C 2), model (C 4 × C 2 × C 2 × C 2),
    model (C 2 × C 2 × C 2 × C 2 × C 2), model (DihedralGroup 4 × C 4)]

private def roots (M : Model) (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : M.T => x^n = 1)).card

private def signature (M : Model) : ℕ × ℕ × ℕ :=
  (roots M 2,roots M 4,roots M 8)

private def table : Fin 8 → ℕ × ℕ × ℕ :=
  ![(2,4,8),(4,8,16),(4,16,32),(8,16,32),(8,32,32),(16,32,32),(32,32,32),(12,32,32)]

private theorem signatures (i : Fin 8) : signature (examples i) = table i := by
  fin_cases i <;> decide

private theorem model_card (i : Fin 8) : Nat.card (examples i).T = 32 := by
  rw [Nat.card_eq_fintype_card]
  fin_cases i <;> decide

private theorem signature_eq_of_equiv (M N : Model) (e : M.T ≃* N.T) :
    signature M = signature N := by
  have h (n : ℕ) : roots M n = roots N n := by
    let f : {x : M.T // x^n = 1} ≃ {x : N.T // x^n = 1} :=
      e.toEquiv.subtypeEquiv fun x => by
        change x^n = 1 ↔ (e x)^n = 1
        rw [← map_pow, ← e.map_one, e.injective.eq_iff]
    simpa only [roots,Fintype.card_subtype] using Fintype.card_congr f
  rw [signature, signature, h 2, h 4, h 8]

/-- Eight groups of order thirty-two, separated by counts of roots of
the second, fourth, and eighth power equations. -/
theorem lower_order32 : 8 ≤ count 32 := by
  let G (i : Fin 8) := FiniteGrp.of (examples i).T
  let f (i : Fin 8) : orderClasses 32 := ⟨cls (G i),G i,model_card i,rfl⟩
  have hf : Function.Injective f := by
    intro i j h
    have e : (examples i).T ≃* (examples j).T :=
      classMulEquiv (congrArg Subtype.val h)
    have hsig := signature_eq_of_equiv _ _ e
    rw [signatures,signatures] at hsig
    exact (by decide : Function.Injective table) hsig
  rw [count_eq_card]
  simpa using Nat.card_le_card_of_injective f hf

end Erdos1160LargePrime

/-
# Sharp class-two lower bounds at small dyadic endpoints

This local extraction uses @zipzagster's class-two group, multiplication-table,
and orbit-count proofs from Left to Solve PR #122652. It keeps the group-count
definition of Erdős 1160 and the dependencies of the sharp binary lower bound.
-/

-- Source module OfficialCountBridge
namespace Erdos1160Certificate.OfficialCount

open CategoryTheory

-- These three lemmas are from the merged reduction Erdos1160.erdos_1160.R2
-- by @wojcik-kacper and establish finiteness without any external assumptions.
lemma finiteGrp_iso_of_mulEquiv {G H : FiniteGrp.{0}} (e : G ≃* H) : Nonempty (G ≅ H) :=
  ⟨{ hom := FiniteGrp.ofHom e.toMonoidHom
     inv := FiniteGrp.ofHom e.symm.toMonoidHom
     hom_inv_id := by ext x; exact e.symm_apply_apply x
     inv_hom_id := by ext x; exact e.apply_symm_apply x }⟩

lemma mulEquiv_of_finiteGrp_iso {G H : FiniteGrp.{0}} (e : G ≅ H) : Nonempty (G ≃* H) :=
  ⟨{ toFun := e.hom.hom.hom
     invFun := e.inv.hom.hom
     left_inv := fun x => congrArg (fun f : G ⟶ G => f.hom.hom x) e.hom_inv_id
     right_inv := fun x => congrArg (fun f : H ⟶ H => f.hom.hom x) e.inv_hom_id
     map_mul' := e.hom.hom.hom.map_mul }⟩

lemma finite_groups_of_order (k : ℕ) :
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = k}).Finite := by
  classical
  let mkQ : (Fin k → Fin k → Fin k) → Set (Quotient (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0})) :=
    fun m => if h : ∃ g : Group (Fin k), g.mul = m then
      {Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) (@FiniteGrp.of (Fin k) h.choose _)}
    else ∅
  have hfin : (⋃ m : Fin k → Fin k → Fin k, mkQ m).Finite :=
    Set.finite_iUnion fun m => by
      dsimp only [mkQ]
      split_ifs
      · exact Set.finite_singleton _
      · exact Set.finite_empty
  refine hfin.subset ?_
  rintro _ ⟨G, hG, rfl⟩
  have e : G ≃ Fin k := Finite.equivFinOfCardEq hG
  let gFin : Group (Fin k) := e.symm.group
  have hex : ∃ g : Group (Fin k), g.mul = gFin.mul := ⟨gFin, rfl⟩
  refine Set.mem_iUnion.mpr ⟨gFin.mul, ?_⟩
  dsimp only [mkQ]
  rw [dif_pos hex, Set.mem_singleton_iff]
  apply Quotient.sound
  have iso : G ≃* @FiniteGrp.of (Fin k) hex.choose _ :=
    { toEquiv := e
      map_mul' := fun x y => by
        change e (x * y) = hex.choose.mul (e x) (e y)
        rw [hex.choose_spec]
        change e (x * y) = e (e.symm (e x) * e.symm (e y))
        simp }
  exact finiteGrp_iso_of_mulEquiv iso

abbrev IsoClass := Quotient (isIsomorphicSetoid FiniteGrp.{0})

def classOf (G : FiniteGrp.{0}) : IsoClass := Quotient.mk _ G

def classesOfOrder (n : ℕ) : Set IsoClass := classOf '' {G | Nat.card G = n}

def familyClasses {ι : Type*} (F : ι → FiniteGrp.{0}) : Set IsoClass :=
  Set.range fun i => classOf (F i)

theorem family_count_le {ι : Type*} (F : ι → FiniteGrp.{0}) (n : ℕ)
    (hcard : ∀ i, Nat.card (F i) = n) :
    (familyClasses F).ncard ≤ (classesOfOrder n).ncard := by
  apply Set.ncard_le_ncard _ (finite_groups_of_order n)
  rintro _ ⟨i, rfl⟩
  exact ⟨F i, hcard i, rfl⟩

noncomputable def classEnumeration {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    (familyClasses F) ≃ Fin (familyClasses F).ncard := by
  letI : Finite (familyClasses F) := Set.finite_range _
  exact Finite.equivFinOfCardEq rfl

noncomputable def label {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    Fin (familyClasses F).ncard := classEnumeration F ⟨classOf (F i), i, rfl⟩

theorem label_eq_iff {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i j : ι) :
    label F i = label F j ↔ Nonempty (F i ≅ F j) := by
  constructor
  · intro h
    have hs := (classEnumeration F).injective h
    exact Quotient.exact (congrArg Subtype.val hs)
  · intro h
    apply (classEnumeration F).congr_arg
    apply Subtype.ext
    exact Quotient.sound h

noncomputable def representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : ι :=
  ((classEnumeration F).symm c).property.choose

@[simp] theorem label_representative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0})
    (c : Fin (familyClasses F).ncard) : label F (representative F c) = c := by
  have h := ((classEnumeration F).symm c).property.choose_spec
  apply (classEnumeration F).symm.injective
  rw [label, Equiv.symm_apply_apply]
  apply Subtype.ext
  exact h

theorem representative_injective {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) :
    Function.Injective (representative F) :=
  Function.LeftInverse.injective (label_representative F)

noncomputable def toRepresentative {ι : Type*} [Finite ι] (F : ι → FiniteGrp.{0}) (i : ι) :
    F i ≃* F (representative F (label F i)) :=
  (mulEquiv_of_finiteGrp_iso ((label_eq_iff F _ _).1 (label_representative F _).symm).some).some

end Erdos1160Certificate.OfficialCount


-- Source module TriangularSlots
namespace Erdos1160Certificate

abbrev TriSlot (d : ℕ) := {p : Fin d × Fin d // p.1 ≤ p.2}

/-- Sorting unordered pairs counts each diagonal entry once. -/
theorem card_triSlot (d : ℕ) : Fintype.card (TriSlot d) = d*(d+1)/2 := by
  rw [← Fintype.card_congr (Sym2.sortEquiv (α := Fin d)), Sym2.card,
      Fintype.card_fin, Nat.choose_two_right]
  simp [Nat.mul_comm]

/-- Partition the triangular coefficients into basis slots and free slots. -/
noncomputable def triangularSlotEquiv (d r s : ℕ) (h : r+s=d*(d+1)/2) :
    (Fin r ⊕ Fin s) ≃ TriSlot d :=
  Fintype.equivOfCardEq (by simpa only [Fintype.card_sum, Fintype.card_fin, card_triSlot] using h)

end Erdos1160Certificate

-- Source module FrattiniLinear
namespace Erdos1160Certificate.FrattiniLinear

/-- Over the prime residue ring every additive map is already linear. -/
def addAutEquivLinear (p : ℕ) (V : Type*) [AddCommGroup V] [Module (ZMod p) V] :
    (V ≃+ V) ≃ (V ≃ₗ[ZMod p] V) where
  toFun e := {e with map_smul' := ZMod.map_smul e}
  invFun e := e.toAddEquiv
  left_inv e := by ext x; rfl
  right_inv e := by ext x; rfl

end Erdos1160Certificate.FrattiniLinear

-- Source module SquareRecovery
namespace Erdos1160Certificate.SquareRecovery

/-- Vectors over F₂, represented by their coordinate functions. -/
abbrev Vec (n : Nat) := Fin n → Bool

def plus {n : Nat} (x y : Vec n) : Vec n := fun t => x t ^^ y t

def basis {d : Nat} (i : Fin d) : Vec d := fun u => decide (u = i)

def xorSum {α : Type} (f : α → Bool) : List α → Bool
  | [] => false
  | a :: as => f a ^^ xorSum f as

private theorem shuffle (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem sum_plus {α : Type} (xs : List α) (f g : α → Bool) :
    xorSum (fun a => f a ^^ g a) xs = (xorSum f xs ^^ xorSum g xs) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simpa only [xorSum, ih] using (shuffle (f x) (g x) (xorSum f xs) (xorSum g xs))

private theorem sum_if_eq {α : Type} [DecidableEq α] (xs : List α)
    (x : α) (f : α → Bool) (h : xs.Nodup) :
    xorSum (fun u => if u = x then f u else false) xs =
      if x ∈ xs then f x else false := by
  induction xs with
  | nil => simp [xorSum]
  | cons a xs ih =>
    obtain ⟨ha, hs⟩ := List.nodup_cons.mp h
    by_cases he : a = x
    · subst a
      simp only [xorSum, ih hs, if_neg ha, Bool.xor_false, List.mem_cons, true_or, if_true]
    · simp only [xorSum, ih hs, if_neg he, Bool.false_xor, List.mem_cons, Ne.symm he, false_or]

def gate (b v : Bool) : Bool := if b then v else false

def pairing {d r : Nat} (c : Fin d → Fin d → Vec r) (x y : Vec d) : Vec r :=
  fun s => xorSum (fun i => gate (x i)
    (xorSum (fun j => gate (y j) (if i ≤ j then c i j s else false))
      (List.finRange d))) (List.finRange d)

theorem pairing_basis {d r : Nat} (c : Fin d → Fin d → Vec r) (i j : Fin d) :
    pairing c (basis i) (basis j) = (fun s => if i ≤ j then c i j s else false) := by
  funext s
  simp only [pairing, gate, basis, decide_eq_true_eq]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]
  rw [sum_if_eq _ _ _ (List.nodup_finRange _)]
  simp

private theorem gate_left (a b v : Bool) :
    gate (a ^^ b) v = (gate a v ^^ gate b v) := by
  cases a <;> cases b <;> cases v <;> decide

private theorem gate_right (a v w : Bool) :
    gate a (v ^^ w) = (gate a v ^^ gate a w) := by
  cases a <;> cases v <;> cases w <;> decide

theorem pairing_left {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c (plus x y) z = plus (pairing c x z) (pairing c y z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus]

theorem pairing_right {d r : Nat} (c : Fin d → Fin d → Vec r) (x y z : Vec d) :
    pairing c x (plus y z) = plus (pairing c x y) (pairing c x z) := by
  funext s
  simp only [pairing, plus, gate_left, sum_plus, gate_right]

/-- The central coordinate of the square of any lift of x. -/
def squareMap {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) : Vec r :=
  pairing c x x

def mul {d r : Nat} (c : Fin d → Fin d → Vec r)
    (g h : Vec d × Vec r) : Vec d × Vec r :=
  (plus g.1 h.1, plus (plus g.2 h.2) (pairing c g.1 h.1))

theorem lift_square {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) (w : Vec r) :
    mul c (x,w) (x,w) = (fun _ => false, squareMap c x) := by
  apply Prod.ext
  · funext s; simp [mul, plus]
  · funext s; simp [mul, plus, squareMap]

theorem diagonal {d r : Nat} (c : Fin d → Fin d → Vec r) (i : Fin d) :
    squareMap c (basis i) = c i i := by
  funext s
  simp [squareMap, pairing_basis]

theorem offDiagonal {d r : Nat} (c : Fin d → Fin d → Vec r)
    (i j : Fin d) (h : i < j) :
    plus (plus (squareMap c (plus (basis i) (basis j))) (squareMap c (basis i)))
      (squareMap c (basis j)) = c i j := by
  funext s
  have hij : i ≤ j := Fin.le_of_lt h
  have hji : ¬j ≤ i := by omega
  simp only [squareMap, pairing_left, pairing_right, pairing_basis, plus,
    Fin.le_refl, hij, hji, if_true, if_false]
  cases c i i s <;> cases c i j s <;> cases c j j s <;> rfl

/-- Equality of square maps determines every used coefficient. -/
theorem coefficients_of_square {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : squareMap c = squareMap c') {i j : Fin d} (hij : i ≤ j) :
    c i j = c' i j := by
  by_cases he : i = j
  · subst j
    rw [← diagonal c i, ← diagonal c' i, h]
  · have lt : i < j := by omega
    rw [← offDiagonal c i j lt, ← offDiagonal c' i j lt, h]

end Erdos1160Certificate.SquareRecovery

-- Source module NormalizedOrbit
namespace Erdos1160Certificate.SquareRecovery

def zeroVec (r : Nat) : Vec r := fun _ => false

def Additive {r s : Nat} (B : Vec r → Vec s) : Prop :=
  ∀ x y, B (plus x y) = plus (B x) (B y)

theorem zero_of_additive {r s : Nat} {B : Vec r → Vec s} (h : Additive B) :
    B (zeroVec r) = zeroVec s := by
  have hx := h (zeroVec r) (zeroVec r)
  change B (zeroVec r) = _ at hx
  funext i
  simpa [plus, zeroVec] using congrFun hx i

/-- Keep the specified coordinates. -/
def mask {r : Nat} (xs : List (Fin r)) (x : Vec r) : Vec r :=
  fun i => if i ∈ xs then x i else false

theorem mask_cons {r : Nat} {xs : List (Fin r)} {i : Fin r}
    (h : i ∉ xs) (x : Vec r) : mask (i::xs) x =
      plus (if x i then basis i else zeroVec r) (mask xs x) := by
  funext j
  by_cases e : j = i
  · subst j
    cases hx : x i <;> simp [mask, plus, basis, zeroVec, hx, h]
  · cases x i <;> simp [mask, plus, basis, zeroVec, e]

theorem additive_eq_of_basis {r s : Nat} {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h : ∀ i, B (basis i) = B' (basis i)) : B = B' := by
  have agree (xs : List (Fin r)) (hx : xs.Nodup) (x : Vec r) :
      B (mask xs x) = B' (mask xs x) := by
    induction xs with
    | nil =>
      change B (zeroVec r) = B' (zeroVec r)
      rw [zero_of_additive hb, zero_of_additive hb']
    | cons i xs ih =>
      obtain ⟨hi, ht⟩ := List.nodup_cons.mp hx
      rw [mask_cons hi, hb, hb', ih ht]
      cases x i <;> simp [h, zero_of_additive hb, zero_of_additive hb']
  funext x
  have hm : mask (List.finRange r) x = x := by
    funext i; simp [mask]
  simpa only [hm] using agree (List.finRange r) (List.nodup_finRange r) x

/-- Probe a square map on the diagonal, or polarize it off the diagonal. -/
def probe {d r : Nat} (q : Vec d → Vec r) (i j : Fin d) : Vec r :=
  if i = j then q (basis i)
  else plus (plus (q (plus (basis i) (basis j))) (q (basis i))) (q (basis j))

theorem probe_square {d r : Nat} (c : Fin d → Fin d → Vec r) {i j : Fin d} (h : i ≤ j) :
    probe (squareMap c) i j = c i j := by
  by_cases e : i = j
  · subst j; simpa [probe] using diagonal c i
  · simpa [probe, e] using offDiagonal c i j (by omega)

theorem probe_comp {d r s : Nat} (q : Vec d → Vec r) {B : Vec r → Vec s}
    (h : Additive B) (i j : Fin d) : probe (B ∘ q) i j = B (probe q i j) := by
  by_cases e : i = j
  · simp [probe, e]
  · simp only [probe, if_neg e, Function.comp_apply]
    rw [h, h]

/-- The chosen slots have the fixed, ordered standard-basis coefficients. -/
def Normalized {d r : Nat} (slot : Fin r → Fin d × Fin d)
    (c : Fin d → Fin d → Vec r) : Prop :=
  ∀ z, c (slot z).1 (slot z).2 = basis z

/-- Both maps go FROM their normalized square data TO the same representative.
The common quotient change A identifies the two transported square maps.
No invertibility assumption on A is needed for this uniqueness lemma. -/
theorem target_change_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x)) : B = B' := by
  have heq : B ∘ squareMap c = B' ∘ squareMap c' :=
    funext fun x => (h1 x).trans (h2 x).symm
  apply additive_eq_of_basis hb hb'
  intro z
  have h := congrArg (fun u => probe u (slot z).1 (slot z).2) heq
  simpa only [probe_comp _ hb, probe_comp _ hb', probe_square _ (hs z), hc z, hc' z] using h

/-- Injectivity of either common target change yields equality of all entries
on and above the diagonal. Lower-triangle entries are unused by the form. -/
theorem normalized_coefficients_unique {d r e s : Nat}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    {c c' : Fin d → Fin d → Vec r}
    (hc : Normalized slot c) (hc' : Normalized slot c')
    (A : Vec d → Vec e) (q : Vec e → Vec s) {B B' : Vec r → Vec s}
    (hb : Additive B) (hb' : Additive B')
    (h1 : ∀ x, B (squareMap c x) = q (A x))
    (h2 : ∀ x, B' (squareMap c' x) = q (A x))
    (inj : ∀ x y, B x = B y → x = y) (i j : Fin d) (hij : i ≤ j) :
    c i j = c' i j := by
  have eqB := target_change_unique hs hc hc' A q hb hb' h1 h2
  subst B'
  apply coefficients_of_square _ hij
  exact funext fun x => inj _ _ ((h1 x).trans (h2 x).symm)

end Erdos1160Certificate.SquareRecovery

-- Source module BinaryGroup
namespace Erdos1160

/-- A bilinear map between binary vector spaces in bit-vector coordinates. -/
structure BinaryForm (d r : Nat) where
  eval : BitVec d → BitVec d → BitVec r
  left_add : ∀ x y z, eval (x ^^^ y) z = eval x z ^^^ eval y z
  right_add : ∀ x y z, eval x (y ^^^ z) = eval x y ^^^ eval x z

namespace BinaryForm
variable {d r : Nat} (B : BinaryForm d r)
abbrev Carrier (d r : Nat) := BitVec d × BitVec r

@[simp] theorem left_zero (z : BitVec d) : B.eval (0#d) z = 0 := by
  simpa using B.left_add 0 0 z
@[simp] theorem right_zero (x : BitVec d) : B.eval x (0#d) = 0 := by
  simpa using B.right_add x 0 0

def mul (a b : Carrier d r) : Carrier d r :=
  (a.1 ^^^ b.1, (a.2 ^^^ b.2) ^^^ B.eval a.1 b.1)

def inv (a : Carrier d r) : Carrier d r := (a.1, a.2 ^^^ B.eval a.1 a.1)

theorem mul_assoc (a b c : Carrier d r) :
    B.mul (B.mul a b) c = B.mul a (B.mul b c) := by
  apply Prod.ext
  · exact BitVec.xor_assoc _ _ _
  · simp only [mul, B.left_add, B.right_add]
    ac_rfl

@[simp] theorem one_mul (a : Carrier d r) : B.mul (0,0) a = a := by
  simp [mul]
@[simp] theorem mul_one (a : Carrier d r) : B.mul a (0,0) = a := by
  simp [mul]
@[simp] theorem inv_mul (a : Carrier d r) : B.mul (B.inv a) a = (0,0) := by
  apply Prod.ext
  · exact BitVec.xor_self
  · change ((a.2 ^^^ B.eval a.1 a.1) ^^^ a.2) ^^^ B.eval a.1 a.1 = 0
    calc
      _ = (a.2 ^^^ a.2) ^^^ (B.eval a.1 a.1 ^^^ B.eval a.1 a.1) := by ac_rfl
      _ = 0 := by simp
@[simp] theorem mul_inv (a : Carrier d r) : B.mul a (B.inv a) = (0,0) := by
  simp [inv,mul]
theorem square (a : Carrier d r) : B.mul a a = (0,B.eval a.1 a.1) := by
  simp [mul]
theorem central (w : BitVec r) (a : Carrier d r) :
    B.mul (0,w) a = B.mul a (0,w) := by simp [mul,BitVec.xor_comm]

/-- Closure of the identity under right multiplication by a square. -/
inductive SquareProduct : Carrier d r → Prop
  | one : SquareProduct (0,0)
  | step {x} (hx : SquareProduct x) (y : Carrier d r) :
      SquareProduct (B.mul x (B.mul y y))

theorem squareProduct_fst {x : Carrier d r} (hx : B.SquareProduct x) : x.1 = 0 := by
  induction hx with
  | one => rfl
  | step hx y ih => simp [mul,ih]

/-- Every multiplicative identity-preserving map transports products of squares. -/
theorem map_squareProduct {d' r' : Nat} (C : BinaryForm d' r')
    (f : Carrier d r → Carrier d' r') (hf1 : f (0,0) = (0,0))
    (hfm : ∀ a b, f (B.mul a b) = C.mul (f a) (f b))
    {x : Carrier d r} (hx : B.SquareProduct x) : C.SquareProduct (f x) := by
  induction hx with
  | one => rw [hf1]; exact .one
  | step hx y ih => rw [hfm,hfm]; exact .step ih (f y)

end BinaryForm
end Erdos1160

-- Source module BinaryIso
namespace Erdos1160.BinaryForm
variable {d r e s : Nat} {B : BinaryForm d r} {C : BinaryForm e s}

structure ProductMap (B : BinaryForm d r) (C : BinaryForm e s) where
  toFun : Carrier d r → Carrier e s
  one : toFun (0,0) = (0,0)
  mul : ∀ a b, toFun (B.mul a b) = C.mul (toFun a) (toFun b)

namespace ProductMap
variable (f : ProductMap B C)
def base (x : BitVec d) : BitVec e := (f.toFun (x,0)).1
def fiber (w : BitVec r) : BitVec s := (f.toFun (0,w)).2

theorem on_fiber (h : ∀ w, B.SquareProduct (0,w)) (w : BitVec r) :
    f.toFun (0,w) = (0,f.fiber w) := by
  apply Prod.ext
  · exact C.squareProduct_fst (B.map_squareProduct C f.toFun f.one f.mul (h w))
  · rfl

theorem first_coord (h : ∀ w, B.SquareProduct (0,w)) (x : BitVec d) (w : BitVec r) :
    (f.toFun (x,w)).1 = f.base x := by
  have split : B.mul (x,0) (0,w) = (x,w) := by simp [BinaryForm.mul]
  rw [← split,f.mul,f.on_fiber h]
  simp [BinaryForm.mul,base]

theorem base_add (h : ∀ w, B.SquareProduct (0,w)) (x y : BitVec d) :
    f.base (x ^^^ y) = f.base x ^^^ f.base y := by
  have eq := congrArg Prod.fst (f.mul (x,0) (y,0))
  simpa only [BinaryForm.mul, BitVec.zero_xor, f.first_coord h] using eq

theorem fiber_add (h : ∀ w, B.SquareProduct (0,w)) (u v : BitVec r) :
    f.fiber (u ^^^ v) = f.fiber u ^^^ f.fiber v := by
  have eq := congrArg Prod.snd (f.mul (0,u) (0,v))
  rw [f.on_fiber h u, f.on_fiber h v] at eq
  simpa [BinaryForm.mul,fiber] using eq

theorem square_relation (x : BitVec d) :
    f.fiber (B.eval x x) = C.eval (f.base x) (f.base x) := by
  have eq := congrArg Prod.snd (f.mul (x,0) (x,0))
  simpa only [B.square,C.square,base,fiber] using eq

theorem base_leftInverse (g : ProductMap C B)
    (hg : ∀ w, C.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (x : BitVec d) : g.base (f.base x) = x := by
  have eq := congrArg Prod.fst (hi (x,0))
  exact (g.first_coord hg (f.toFun (x,0)).1 (f.toFun (x,0)).2).symm.trans eq

theorem fiber_leftInverse (g : ProductMap C B)
    (hb : ∀ w, B.SquareProduct (0,w)) (hi : ∀ z, g.toFun (f.toFun z) = z)
    (w : BitVec r) : g.fiber (f.fiber w) = w := by
  have eq := congrArg Prod.snd (hi (0,w))
  rw [f.on_fiber hb] at eq
  exact eq

end ProductMap
end Erdos1160.BinaryForm

-- Source module TriangularForm
namespace Erdos1160Certificate.TriangularForm

open Erdos1160 SquareRecovery

def unpack {n : Nat} (w : BitVec n) : Vec n := fun i => w.getLsbD i.val

def pack {n : Nat} (v : Vec n) : BitVec n :=
  (BitVec.ofBoolListLE (List.ofFn v)).cast List.length_ofFn

@[simp] theorem unpack_pack {n : Nat} (v : Vec n) : unpack (pack v) = v := by
  funext i
  have hi : i.val < (List.ofFn v).length := by simp
  simp only [unpack, pack, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some, List.getElem_ofFn]

@[simp] theorem pack_unpack {n : Nat} (w : BitVec n) : pack (unpack w) = w := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i hi
  exact congrFun (unpack_pack (unpack w)) ⟨i,hi⟩

@[simp] theorem unpack_xor {n : Nat} (x y : BitVec n) :
    unpack (x ^^^ y) = plus (unpack x) (unpack y) := by
  funext i; simp [unpack, plus]

@[simp] theorem pack_plus {n : Nat} (v w : Vec n) :
    pack (plus v w) = pack v ^^^ pack w := by
  rw [← pack_unpack (pack v ^^^ pack w)]
  simp only [unpack_xor, unpack_pack]

/-- The coefficient construction realizes the bilinear form used in the
twisted group product, with the triangular convention on i and j. -/
def form {d r : Nat} (c : Fin d → Fin d → Vec r) : BinaryForm d r where
  eval x y := pack (pairing c (unpack x) (unpack y))
  left_add x y z := by simp [pairing_left]
  right_add x y z := by simp [pairing_right]

theorem square_eval {d r : Nat} (c : Fin d → Fin d → Vec r) (x : Vec d) :
    (form c).eval (pack x) (pack x) = pack (squareMap c x) := by
  simp [form, squareMap]

theorem recover_coefficient {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d, (form c).eval x x = (form c').eval x x)
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply coefficients_of_square _ hij
  funext x
  have e := congrArg unpack (h (pack x))
  simpa only [square_eval, unpack_pack] using e

theorem recover_from_group_squares {d r : Nat} {c c' : Fin d → Fin d → Vec r}
    (h : ∀ x : BitVec d,
      (form c).mul (x,0) (x,0) = (form c').mul (x,0) (x,0))
    {i j : Fin d} (hij : i ≤ j) : c i j = c' i j := by
  apply recover_coefficient _ hij
  intro x
  simpa only [BinaryForm.square] using congrArg Prod.snd (h x)

end Erdos1160Certificate.TriangularForm

-- Source module BasisTag
namespace Erdos1160Certificate.BasisTag

open SquareRecovery TriangularForm

private theorem posWidth {d e : Nat} (k : Fin (d*e)) : 0 < e := by
  cases e with
  | zero => simpa using k.isLt
  | succ n => omega

def row {d e : Nat} (k : Fin (d*e)) : Fin d :=
  ⟨k.val/e, (Nat.div_lt_iff_lt_mul (posWidth k)).mpr k.isLt⟩

def col {d e : Nat} (k : Fin (d*e)) : Fin e :=
  ⟨k.val%e, Nat.mod_lt _ (posWidth k)⟩

def cell {d e : Nat} (i : Fin d) (j : Fin e) : Fin (d*e) :=
  ⟨i.val*e + j.val, calc
    i.val*e + j.val < i.val*e + e := Nat.add_lt_add_left j.isLt _
    _ = (i.val+1)*e := (Nat.succ_mul _ _).symm
    _ ≤ d*e := Nat.mul_le_mul_right _ i.isLt⟩

@[simp] theorem row_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    row (cell i j) = i := by
  apply Fin.ext
  change (i.val*e+j.val)/e = i.val
  rw [Nat.mul_comm, Nat.mul_add_div (Nat.zero_lt_of_lt j.isLt), Nat.div_eq_of_lt j.isLt, Nat.add_zero]

@[simp] theorem col_cell {d e : Nat} (i : Fin d) (j : Fin e) :
    col (cell i j) = j := Fin.ext (Nat.mul_add_mod_of_lt j.isLt)

/-- One stored bit for each coordinate of each basis image. -/
def tag {d e : Nat} (f : Vec d → Vec e) : BitVec (d*e) :=
  pack (fun k => f (basis (row k)) (col k))

@[simp] theorem decode_cell {d e : Nat} (f : Vec d → Vec e) (i : Fin d) (j : Fin e) :
    unpack (tag f) (cell i j) = f (basis i) j := by
  simp [tag]

theorem basis_images_of_tag {d e : Nat} {f g : Vec d → Vec e}
    (h : tag f = tag g) (i : Fin d) : f (basis i) = g (basis i) := by
  funext j
  simpa only [decode_cell] using congrArg (fun w => unpack w (cell i j)) h

theorem additive_tag_injective {d e : Nat} {f g : Vec d → Vec e}
    (hf : Additive f) (hg : Additive g) (h : tag f = tag g) : f = g :=
  additive_eq_of_basis hf hg (basis_images_of_tag h)

/-- The bit-vector version consumes the quotient-change function directly. -/
def wordTag {d e : Nat} (f : BitVec d → BitVec e) : BitVec (d*e) :=
  tag (fun x => unpack (f (pack x)))

theorem word_basis_of_tag {d e : Nat} {f g : BitVec d → BitVec e}
    (h : wordTag f = wordTag g) (i : Fin d) :
    f (pack (basis i)) = g (pack (basis i)) := by
  have hi := basis_images_of_tag (f:=fun x => unpack (f (pack x)))
    (g:=fun x => unpack (g (pack x))) h i
  simpa only [pack_unpack] using congrArg pack hi

theorem word_tag_injective {d e : Nat} {f g : BitVec d → BitVec e}
    (hf : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (hg : ∀ x y, g (x ^^^ y) = g x ^^^ g y) (h : wordTag f = wordTag g) : f = g := by
  have eq := additive_tag_injective
    (f:=fun x => unpack (f (pack x))) (g:=fun x => unpack (g (pack x)))
    (fun x y => by simp [hf]) (fun x y => by simp [hg]) h
  funext w
  have out := congrArg pack (congrFun eq (unpack w))
  simpa only [pack_unpack] using out

end Erdos1160Certificate.BasisTag

-- Source module SquareSubgroup
namespace Erdos1160.BinaryForm
variable {d r : Nat} (B : BinaryForm d r)

/-- The additive span of all values of the quadratic square map. -/
inductive SquareSpan : BitVec r → Prop
  | zero : SquareSpan 0
  | addValue {w} (hw : SquareSpan w) (x : BitVec d) :
      SquareSpan (w ^^^ B.eval x x)

theorem span_iff_product (w : BitVec r) : B.SquareSpan w ↔ B.SquareProduct (0,w) := by
  constructor
  · intro h
    induction h with
    | zero => exact .one
    | addValue hw x ih =>
      simpa [B.square,BinaryForm.mul] using SquareProduct.step ih (x,0)
  · intro h
    have gen : ∀ z, B.SquareProduct z → B.SquareSpan z.2 := by
      intro z hz
      induction hz with
      | one => exact .zero
      | step hx y ih =>
        rw [B.square]
        simpa [BinaryForm.mul] using SquareSpan.addValue ih y.1
    exact gen _ h

theorem span_add {x y} (hx : B.SquareSpan x) (hy : B.SquareSpan y) :
    B.SquareSpan (x ^^^ y) := by
  induction hy with
  | zero => simpa using hx
  | addValue h z ih => simpa only [BitVec.xor_assoc] using SquareSpan.addValue ih z

theorem span_value (x : BitVec d) : B.SquareSpan (B.eval x x) := by
  simpa using SquareSpan.addValue (B:=B) .zero x

theorem span_polarization (x y : BitVec d) :
    B.SquareSpan ((B.eval (x ^^^ y) (x ^^^ y) ^^^ B.eval x x) ^^^ B.eval y y) :=
  B.span_add (B.span_add (B.span_value _) (B.span_value _)) (B.span_value _)

theorem product_iff_zero_first (hspan : ∀ w, B.SquareSpan w) (z : Carrier d r) :
    B.SquareProduct z ↔ z.1=0 := by
  constructor
  · exact B.squareProduct_fst
  · obtain ⟨x,w⟩ := z
    intro h
    change x=0 at h
    subst x
    exact (B.span_iff_product w).mp (hspan w)

def prefixValue (w : BitVec r) : Nat → BitVec r
  | 0 => 0
  | k+1 => if w.getLsbD k then prefixValue w k ^^^ BitVec.twoPow r k else prefixValue w k

private theorem prefix_bit (w : BitVec r) (k j : Nat) (hk : k ≤ r) :
    (prefixValue w k).getLsbD j = (if j<k then w.getLsbD j else false) := by
  induction k with
  | zero => simp [prefixValue]
  | succ k ih =>
    have h := ih (by omega)
    have hkr : k<r := by omega
    by_cases eq : k=j
    · subst j
      have h0 : (prefixValue w k).getLsbD k = false := by simpa only [Nat.lt_irrefl, if_false] using h
      rw [prefixValue]
      cases hb : w.getLsbD k <;> simp only [Bool.false_eq_true, if_false, if_true,
        BitVec.getLsbD_xor, BitVec.getLsbD_twoPow, h0, hkr, decide_true, Bool.and_self,
        Bool.false_xor, Nat.lt_succ_self]
    · have hlt : (j<k+1) = (j<k) := propext (by omega)
      cases hb : w.getLsbD k <;> simp [prefixValue,h,hb,eq,hlt,BitVec.getLsbD_twoPow]

theorem span_all_of_basis (h : ∀ j : Fin r, B.SquareSpan (BitVec.twoPow r j.val))
    (w : BitVec r) : B.SquareSpan w := by
  have inside (k : Nat) (hk : k ≤ r) : B.SquareSpan (prefixValue w k) := by
    induction k with
    | zero => exact .zero
    | succ k ih =>
      simp only [prefixValue]
      split
      · exact B.span_add (ih (by omega)) (h ⟨k,by omega⟩)
      · exact ih (by omega)
  have he : prefixValue w r = w := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simpa [hj] using prefix_bit w r j (Nat.le_refl r)
  exact he ▸ inside r (Nat.le_refl r)

end Erdos1160.BinaryForm

-- Source module NormalizedSquares
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery

theorem pack_basis {r} (j : Fin r) : pack (basis j) = BitVec.twoPow r j.val := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have e := congrFun (unpack_pack (basis j)) ⟨i,hi⟩
  change (pack (basis j)).getLsbD i = decide ((⟨i,hi⟩ : Fin r) = j) at e
  rw [e,BitVec.getLsbD_twoPow]
  simp [j.isLt,Fin.ext_iff,eq_comm]

theorem coefficientInSpan {d r} (c : Fin d → Fin d → Vec r) (i j : Fin d)
    (h : i ≤ j) : (form c).SquareSpan (pack (c i j)) := by
  if eq : i=j then
    subst j
    rw [← diagonal c i,←square_eval]
    exact (form c).span_value _
  else
    have hlt : i<j := by omega
    rw [←offDiagonal c i j hlt,pack_plus,pack_plus,←square_eval,←square_eval,←square_eval,pack_plus]
    exact (form c).span_polarization _ _

theorem normalized_squares {d r} {c : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (w : BitVec r) : (form c).SquareProduct (0,w) := by
  apply ((form c).span_iff_product w).mp
  apply (form c).span_all_of_basis
  intro j
  rw [←pack_basis, ← hc j]
  exact coefficientInSpan c _ _ (hs j)

end Erdos1160Certificate.TriangularForm

-- Source module GroupOrbit
namespace Erdos1160Certificate.TriangularForm
open Erdos1160 SquareRecovery
variable {d r e s : Nat}

def change {u v : Nat} (f : BitVec u → BitVec v) (x : Vec u) : Vec v :=
  unpack (f (pack x))

theorem change_additive {u v : Nat} (f : BitVec u → BitVec v)
    (h : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : Additive (change f) := by
  intro x y
  simp [change, h]

/-- For two normalized group codes mapped isomorphically to one reference
group, giving the same base map on the d coordinate vectors is sufficient
to identify all used coefficients. -/
theorem coefficients_of_equal_base_tag {c c' : Fin d → Fin d → Vec r}
    {slot : Fin r → Fin d × Fin d} (hs : ∀ z, (slot z).1 ≤ (slot z).2)
    (hc : Normalized slot c) (hc' : Normalized slot c')
    {C : BinaryForm e s} (f : (form c).ProductMap C) (g : (form c').ProductMap C)
    (hf : ∀ x y, f.toFun x = f.toFun y → x = y)
    (tag : ∀ i, f.base (pack (basis i)) = g.base (pack (basis i)))
    (i j : Fin d) (hij : i ≤ j) : c i j = c' i j := by
  have hsc := normalized_squares hs hc
  have hsg := normalized_squares hs hc'
  have eqA : change f.base = change g.base := by
    apply additive_eq_of_basis (change_additive _ (f.base_add hsc)) (change_additive _ (g.base_add hsg))
    intro k
    exact congrArg unpack (tag k)
  let q := fun y : Vec e => unpack (C.eval (pack y) (pack y))
  have rel {c₁ : Fin d → Fin d → Vec r} (F : (form c₁).ProductMap C) (x : Vec d) :
      change F.fiber (squareMap c₁ x) = q (change F.base x) := by
    have h := congrArg unpack (F.square_relation (pack x))
    simpa only [square_eval,change,q,pack_unpack] using h
  apply normalized_coefficients_unique hs hc hc' (change f.base) q
      (change_additive _ (f.fiber_add hsc)) (change_additive _ (g.fiber_add hsg))
      (rel f) (fun x => eqA ▸ rel g x) _ i j hij
  intro x y h
  have he : f.fiber (pack x) = f.fiber (pack y) := by
    simpa [change] using congrArg pack h
  have hpair : f.toFun (0,pack x) = f.toFun (0,pack y) := by
    rw [f.on_fiber hsc, f.on_fiber hsc, he]
  have ht := congrArg (fun z : BinaryForm.Carrier d r => unpack z.2) (hf _ _ hpair)
  simpa using ht

end Erdos1160Certificate.TriangularForm

-- Source module CountingBridge
namespace BinaryCounting

/-- Coordinates of a binary r-by-(r+s) matrix with a fixed identity block.
The free columns are packed into the bit vector in column-major order. -/
def entry {r s : Nat} (w : BitVec (s*r)) (row : Fin r) :
    (Fin r ⊕ Fin s) → Bool
  | .inl i => decide (row = i)
  | .inr j => w.getLsbD (j.val*r + row.val)

theorem identity_block {r s : Nat} (w : BitVec (s*r)) (i j : Fin r) :
    entry w i (.inl j) = decide (i = j) := rfl

theorem recover_word {r s : Nat} {u v : BitVec (s*r)}
    (same : ∀ i j, entry u i j = entry v i j) : u = v := by
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro t ht
  have hr : 0 < r := by
    cases r with
    | zero => simp at ht
    | succ r => omega
  let i : Fin r := ⟨t % r, Nat.mod_lt _ hr⟩
  let j : Fin s := ⟨t / r, (Nat.div_lt_iff_lt_mul hr).mpr ht⟩
  have hid : j.val * r + i.val = t := by
    simpa [i, j, Nat.mul_comm, Nat.add_comm] using (Nat.mod_add_div t r)
  simpa [entry, hid] using same i (.inr j)

/-- A finite cover by classes with at most slots possible decodings per
class can contain at most classes*slots different codes. -/
theorem covering_count (codes classes slots : Nat) (decode : Nat → Nat → Nat)
    (cover : ∀ x < codes, ∃ i < classes, ∃ j < slots, decode i j = x) :
    codes ≤ classes*slots := by
  let occupants := fun i => (List.range slots).map (decode i)
  have hlen (xs : List Nat) : (xs.flatMap occupants).length = xs.length*slots := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp [List.flatMap_cons, occupants, ih, Nat.succ_mul, Nat.add_comm]
  have incl : List.range codes ⊆ (List.range classes).flatMap occupants := by
    intro x hx
    obtain ⟨i, hi, j, hj, rfl⟩ := cover x (List.mem_range.mp hx)
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi,
      List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩
  simpa [hlen] using (List.nodup_range.length_le_of_subset incl)

/-- If a normal form for a class and a d-by-d change of coordinates
reconstruct every normalized coefficient matrix, then the classes are
numerous enough to support all the free coefficients. -/
theorem normalized_code_orbit_bound (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r) ≤ classes*2^(d*d) := by
  apply covering_count _ _ _ (fun c n => (restore c (BitVec.ofNat (d*d) n)).toNat)
  intro x hx
  obtain ⟨c,hc,change,hchange⟩ := h (BitVec.ofNat (s*r) x)
  refine ⟨c, hc, change.toNat, change.isLt, ?_⟩
  simpa [Nat.mod_eq_of_lt hx] using congrArg BitVec.toNat (recover_word hchange)

theorem class_count_lower (r s d classes : Nat)
    (restore : Nat → BitVec (d*d) → BitVec (s*r))
    (h : ∀ w : BitVec (s*r), ∃ c < classes, ∃ change : BitVec (d*d),
       ∀ i j, entry (restore c change) i j = entry w i j) :
    2^(s*r - d*d) ≤ classes := by
  by_cases hdim : d*d ≤ s*r
  · apply (Nat.mul_le_mul_right_iff (Nat.two_pow_pos (d*d))).mp
    rw [← Nat.pow_add, Nat.sub_add_cancel hdim]
    exact normalized_code_orbit_bound r s d classes restore h
  · obtain ⟨c, hc, _⟩ := h 0
    rw [Nat.sub_eq_zero_of_le (by omega), Nat.pow_zero]
    omega

/-- Reconstruction need not be explicit. It suffices to assign each code a class and
a basis word such that two codes with both tags equal agree in every coefficient. -/
theorem class_count_of_unique_tag (r s d classes : Nat)
    (label : BitVec (s*r) → Fin classes)
    (tag : BitVec (s*r) → BitVec (d*d))
    (unique : ∀ u v, label u = label v → tag u = tag v →
      ∀ i j, entry u i j = entry v i j) :
    2^(s*r - d*d) ≤ classes := by
  classical
  let restore := fun (c : Nat) (a : BitVec (d*d)) =>
    if h : ∃ w, (label w).val=c ∧ tag w=a then Classical.choose h else 0
  apply class_count_lower r s d classes restore
  intro w
  refine ⟨(label w).val, (label w).isLt, tag w, ?_⟩
  have existsWord : ∃ x, (label x).val = (label w).val ∧ tag x = tag w := ⟨w, rfl, rfl⟩
  dsimp only [restore]
  rw [dif_pos existsWord]
  obtain ⟨hlabel, htag⟩ := Classical.choose_spec existsWord
  exact unique _ _ (Fin.ext hlabel) htag

end BinaryCounting

-- Source module BinaryMathlib
namespace Erdos1160.BinaryForm

/-- The group carrier remembers which binary form twists its multiplication. -/
def GroupCarrier {d r : Nat} (_ : BinaryForm d r) := Carrier d r

instance groupCarrierGroup {d r : Nat} (B : BinaryForm d r) : Group (GroupCarrier B) where
  mul := B.mul
  mul_assoc := B.mul_assoc
  one := (0, 0)
  one_mul := B.one_mul
  mul_one := B.mul_one
  inv := B.inv
  inv_mul_cancel := B.inv_mul

end Erdos1160.BinaryForm

-- Source module MulEquivBridge
namespace Erdos1160.BinaryForm

variable {d r e s : ℕ} {B : BinaryForm d r} {C : BinaryForm e s}

/-- The coordinate map obtained by forgetting the inverse of a group isomorphism. -/
def productMapOfMulEquiv (f : B.GroupCarrier ≃* C.GroupCarrier) : ProductMap B C where
  toFun := f
  one := f.map_one
  mul := f.map_mul

@[simp] theorem inverse_productMap_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier d r) :
    (productMapOfMulEquiv f.symm).toFun ((productMapOfMulEquiv f).toFun x) = x :=
  f.symm_apply_apply x

@[simp] theorem productMap_inverse_apply (f : B.GroupCarrier ≃* C.GroupCarrier)
    (x : Carrier e s) :
    (productMapOfMulEquiv f).toFun ((productMapOfMulEquiv f.symm).toFun x) = x :=
  f.apply_symm_apply x

theorem equiv_base_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hC : ∀ w, C.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).base (productMapOfMulEquiv f).base :=
  (productMapOfMulEquiv f).base_leftInverse (productMapOfMulEquiv f.symm) hC
    (inverse_productMap_apply f)

theorem equiv_fiber_leftInverse (f : B.GroupCarrier ≃* C.GroupCarrier)
    (hB : ∀ w, B.SquareProduct (0,w)) :
    Function.LeftInverse (productMapOfMulEquiv f.symm).fiber (productMapOfMulEquiv f).fiber :=
  (productMapOfMulEquiv f).fiber_leftInverse (productMapOfMulEquiv f.symm) hB
    (inverse_productMap_apply f)

end Erdos1160.BinaryForm

-- Source module CodeFamily
namespace Erdos1160Certificate.CodeFamily
open Erdos1160 SquareRecovery TriangularForm

abbrev Positions (d : ℕ) := {u : Fin d × Fin d // u.1 ≤ u.2}
abbrev Layout (d r t : ℕ) := (Fin r ⊕ Fin t) ≃ Positions d

variable {d r t : ℕ} (layout : Layout d r t)

def coefficients (word : BitVec (t*r)) (i j : Fin d) : Vec r :=
  fun k => if h : i ≤ j then BinaryCounting.entry word k (layout.symm ⟨(i,j),h⟩) else false

theorem at_position (w : BitVec (t*r)) (col : Fin r ⊕ Fin t) (k : Fin r) :
    coefficients layout w (layout col).val.1 (layout col).val.2 k = BinaryCounting.entry w k col := by
  unfold coefficients
  rw [dif_pos (layout col).property]
  have h : (⟨((layout col).val.1,(layout col).val.2),(layout col).property⟩ : Positions d) =
      layout col := rfl
  simp only [h,Equiv.symm_apply_apply]

def slot (k : Fin r) := (layout (.inl k)).val

theorem normalized (w : BitVec (t*r)) : Normalized (slot layout) (coefficients layout w) := by
  intro z
  funext k
  exact at_position layout w (.inl z) k

theorem recover_entries {u v : BitVec (t*r)}
    (h : ∀ i j : Fin d, i≤j → coefficients layout u i j = coefficients layout v i j)
    (row : Fin r) (col : Fin r ⊕ Fin t) :
    BinaryCounting.entry u row col = BinaryCounting.entry v row col := by
  rw [← at_position layout u col row,← at_position layout v col row]
  exact congrFun (h _ _ (layout col).property) row

theorem words_of_equivalences {u v : BitVec (t*r)} {C : BinaryForm d r}
    (f : (form (coefficients layout u)).GroupCarrier ≃* C.GroupCarrier)
    (g : (form (coefficients layout v)).GroupCarrier ≃* C.GroupCarrier)
    (hbase : ∀ i, (BinaryForm.productMapOfMulEquiv f).base (pack (basis i)) =
                   (BinaryForm.productMapOfMulEquiv g).base (pack (basis i))) :
    u=v := by
  apply BinaryCounting.recover_word
  apply recover_entries layout
  exact coefficients_of_equal_base_tag (fun z => (layout (.inl z)).property)
    (normalized layout u) (normalized layout v)
    (BinaryForm.productMapOfMulEquiv f) (BinaryForm.productMapOfMulEquiv g) f.injective hbase

/-- Any cover of the normalized family by these isomorphism-class
representatives needs at least the stated number of representatives. -/
theorem representative_count (classes : ℕ) (rep : Fin classes → BinaryForm d r)
    (label : BitVec (t*r) → Fin classes)
    (iso : ∀ w, (form (coefficients layout w)).GroupCarrier ≃* (rep (label w)).GroupCarrier) :
    2^(t*r-d*d) ≤ classes := by
  let tag := fun w => BasisTag.wordTag (BinaryForm.productMapOfMulEquiv (iso w)).base
  apply BinaryCounting.class_count_of_unique_tag r t d classes label tag
  intro u v hl ht
  have compare {k l : Fin classes} (he : k=l)
      (f : (form (coefficients layout u)).GroupCarrier ≃* (rep k).GroupCarrier)
      (g : (form (coefficients layout v)).GroupCarrier ≃* (rep l).GroupCarrier)
      (eqtag : BasisTag.wordTag (BinaryForm.productMapOfMulEquiv f).base =
               BasisTag.wordTag (BinaryForm.productMapOfMulEquiv g).base) : u=v := by
    subst l
    exact words_of_equivalences layout f g (BasisTag.word_basis_of_tag eqtag)
  have hv := compare hl (iso u) (iso v) ht
  subst v
  intro _ _
  rfl

end Erdos1160Certificate.CodeFamily

-- Source module SquareMapLower
namespace Erdos1160Certificate
open Erdos1160 TriangularForm CodeFamily OfficialCount

private def bitsEquivFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private local instance bitsFinite (n : ℕ) : Finite (BitVec n) :=
  Finite.of_equiv (Fin (2^n)) (bitsEquivFin n).symm

private local instance groupFinite {d r : ℕ} (B : BinaryForm d r) :
    Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

private theorem groupCard {d r : ℕ} (B : BinaryForm d r) : Nat.card B.GroupCarrier = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitsEquivFin d), Nat.card_congr (bitsEquivFin r)]
  simp [Nat.pow_add]

/-- The right hand side is the explicit definition of the official finite-group count. -/
theorem normalized_square_lower (d r t : ℕ) (h : r+t=d*(d+1)/2) :
    2^(t*r-d*d) ≤ (classesOfOrder (2^(d+r))).ncard := by
  classical
  let layout := triangularSlotEquiv d r t h
  let family := fun w : BitVec (t*r) => form (coefficients layout w)
  let F := fun w : BitVec (t*r) => FiniteGrp.of (family w).GroupCarrier
  have orbitBound : 2^(t*r-d*d) ≤ (familyClasses F).ncard := by
    apply representative_count layout _ (fun j => family (representative F j)) (label F)
    intro w
    exact toRepresentative F w
  exact orbitBound.trans (family_count_le F _ (fun w => groupCard (family w)))

end Erdos1160Certificate

-- Source module SharpBinaryCoordinates
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm

abbrev F2 := ZMod 2
abbrev V (n : ℕ) := Fin n → F2

def toBool (x : F2) : Bool := decide (x=1)
def toF2 (b : Bool) : F2 := if b then 1 else 0

@[simp] lemma toBool_toF2 (b : Bool) : toBool (toF2 b) = b := by cases b <;> decide
@[simp] lemma toF2_toBool (x : F2) : toF2 (toBool x) = x := by
  have h : x = 0 ∨ x = 1 := by fin_cases x <;> first | exact Or.inl rfl | exact Or.inr rfl
  rcases h with rfl|rfl <;> decide
@[simp] lemma toBool_add (x y : F2) : toBool (x+y) = (toBool x ^^ toBool y) := by
  fin_cases x <;> fin_cases y <;> decide

def vectorWord (n : ℕ) : V n ≃ BitVec n where
  toFun x := pack (fun i => toBool (x i))
  invFun w i := toF2 (unpack w i)
  left_inv x := by funext i; simp
  right_inv w := by simp

@[simp] theorem vectorWord_add {n : ℕ} (x y : V n) :
    vectorWord n (x+y) = vectorWord n x ^^^ vectorWord n y := by
  change pack (fun i => toBool (x i + y i)) = _
  rw [show (fun i => toBool (x i+y i)) = plus (fun i => toBool (x i)) (fun i => toBool (y i)) by
    funext i; exact toBool_add _ _, pack_plus]
  rfl

@[simp] theorem vectorWord_zero (n : ℕ) : vectorWord n 0 = 0 := by
  have h := vectorWord_add (0 : V n) 0
  simpa using h

@[simp] theorem vectorWord_symm_xor {n : ℕ} (x y : BitVec n) :
    (vectorWord n).symm (x ^^^ y) = (vectorWord n).symm x + (vectorWord n).symm y := by
  apply (vectorWord n).injective
  simp

noncomputable def wordAut {n : ℕ} (f : BitVec n → BitVec n) (hb : Function.Bijective f)
    (ha : ∀ x y, f (x ^^^ y) = f x ^^^ f y) : V n ≃+ V n where
  toEquiv := (vectorWord n).trans ((Equiv.ofBijective f hb).trans (vectorWord n).symm)
  map_add' x y := by
    change (vectorWord n).symm (f (vectorWord n (x+y))) =
      (vectorWord n).symm (f (vectorWord n x)) + (vectorWord n).symm (f (vectorWord n y))
    rw [vectorWord_add, ha,vectorWord_symm_xor]

theorem wordAut_recovers {n : ℕ} (f : BitVec n → BitVec n) (hb ha) (x : BitVec n) :
    vectorWord n (wordAut f hb ha ((vectorWord n).symm x)) = f x := by
  change vectorWord n ((vectorWord n).symm (f (vectorWord n ((vectorWord n).symm x)))) = _
  simp

theorem cardAddAut (n : ℕ) :
    Nat.card (V n ≃+ V n) = ∏ i : Fin n, (2^n - 2^i.val) := by
  let b := Pi.basisFun F2 (Fin n)
  let e : (V n ≃+ V n) ≃ Matrix.GeneralLinearGroup (Fin n) F2 :=
    (FrattiniLinear.addAutEquivLinear 2 (V n)).trans
      ((LinearMap.GeneralLinearGroup.generalLinearEquiv F2 (V n)).symm.toEquiv.trans
        (Matrix.GeneralLinearGroup.toLin' b).symm.toEquiv)
  rw [Nat.card_congr e]
  simpa [F2,ZMod.card] using Matrix.card_GL_field (𝔽:=F2) n

end Erdos1160Certificate.SharpBinary

-- Source module SharpBinaryMatrices
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm

abbrev Good (d r : ℕ) := {A : Matrix (Fin r) (TriSlot d) F2 // LinearIndependent F2 A.row}

def coeff {d r : ℕ} (A : Good d r) (i j : Fin d) : Vec r :=
  fun k => if h : i≤j then toBool (A.val k ⟨(i,j),h⟩) else false

theorem columns_span {d r} (A : Good d r) :
    Submodule.span F2 (Set.range A.val.col) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [← Matrix.rank_eq_finrank_span_cols,A.property.rank_matrix]
  simp

theorem squares_full {d r} (A : Good d r) (w : BitVec r) :
    (form (coeff A)).SquareProduct (0,w) := by
  let B := form (coeff A)
  let W : Submodule F2 (V r) := {
    carrier := {x | B.SquareSpan (vectorWord r x)}
    zero_mem' := by simpa only [Set.mem_ofPred_eq, vectorWord_zero] using (BinaryForm.SquareSpan.zero (B:=B))
    add_mem' := fun hx hy => by simpa only [Set.mem_ofPred_eq, vectorWord_add] using B.span_add hx hy
    smul_mem' := by
      intro a x hx
      have ha : a=0 ∨ a=1 := by fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl
      rcases ha with rfl|rfl
      · simp only [zero_smul,Set.mem_ofPred_eq,vectorWord_zero]
        exact .zero
      · simpa only [one_smul] using hx }
  have incl : Submodule.span F2 (Set.range A.val.col) ≤ W := by
    apply Submodule.span_le.mpr
    rintro x ⟨⟨⟨i,j⟩,hij⟩,rfl⟩
    change B.SquareSpan (pack (fun k => toBool (A.val k ⟨(i,j),hij⟩)))
    have eq : coeff A i j = (fun k => toBool (A.val k ⟨(i,j),hij⟩)) := by
      funext k; simp only [coeff,dif_pos hij]
    rw [←eq]
    exact coefficientInSpan (coeff A) i j hij
  rw [columns_span] at incl
  have hit : (vectorWord r).symm w ∈ W := incl Submodule.mem_top
  change B.SquareSpan (vectorWord r ((vectorWord r).symm w)) at hit
  rw [Equiv.apply_symm_apply] at hit
  exact (B.span_iff_product w).mp hit

theorem good_card (d r : ℕ) (hr : r ≤ d*(d+1)/2) :
    Nat.card (Good d r) = ∏ i : Fin r, (2^(d*(d+1)/2) - 2^i.val) := by
  have rank : Module.finrank F2 (TriSlot d → F2) = d*(d+1)/2 := by
    rw [Module.finrank_fintype_fun_eq_card, card_triSlot]
  have h := card_linearIndependent (K:=F2) (V:=TriSlot d → F2) (k:=r) (rank ▸ hr)
  let e : Good d r ≃ {s : Fin r → (TriSlot d → F2) // LinearIndependent F2 s} := {
    toFun A := ⟨A.val.row,A.property⟩
    invFun s := ⟨Matrix.of s.val,s.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr e]
  simpa only [F2, ZMod.card, rank] using h

end Erdos1160Certificate.SharpBinary

-- Source module SharpSquareLower
namespace Erdos1160Certificate.SharpBinary
open Erdos1160 SquareRecovery TriangularForm OfficialCount

private def bitFin (n : ℕ) : BitVec n ≃ Fin (2^n) where
  toFun := BitVec.toFin
  invFun := BitVec.ofFin
  left_inv _ := rfl
  right_inv _ := rfl

private local instance wordFinite (n : ℕ) : Finite (BitVec n) := Finite.of_equiv _ (bitFin n).symm
private local instance grpFinite {d r} (B : BinaryForm d r) : Finite B.GroupCarrier := by
  change Finite (BitVec d × BitVec r)
  infer_instance

def family {d r} (A : Good d r) := FiniteGrp.of (form (coeff A)).GroupCarrier

theorem family_card {d r} (A : Good d r) : Nat.card (family A) = 2^(d+r) := by
  change Nat.card (BitVec d × BitVec r) = _
  rw [Nat.card_prod, Nat.card_congr (bitFin d), Nat.card_congr (bitFin r)]
  simp [Nat.pow_add]

noncomputable def baseChange {d r} {A C : Good d r} (e : family A ≃* family C) : V d ≃+ V d :=
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let inj := (BinaryForm.equiv_base_leftInverse e (squares_full C)).injective
  wordAut f.base ⟨inj, Finite.surjective_of_injective inj⟩ (f.base_add (squares_full A))

noncomputable def fiberChange {d r} {A C : Good d r} (e : family A ≃* family C) : V r ≃+ V r :=
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let inj := (BinaryForm.equiv_fiber_leftInverse e (squares_full A)).injective
  wordAut f.fiber ⟨inj, Finite.surjective_of_injective inj⟩ (f.fiber_add (squares_full A))

theorem equal_code {d r} {A B C : Good d r} (e : family A ≃* family C) (e' : family B ≃* family C)
    (hb : baseChange e = baseChange e') (hf : fiberChange e = fiberChange e') : A=B := by
  let f := BinaryForm.productMapOfMulEquiv (B:=form (coeff A)) (C:=form (coeff C)) e
  let g := BinaryForm.productMapOfMulEquiv (B:=form (coeff B)) (C:=form (coeff C)) e'
  have hab (x : BitVec d) : f.base x = g.base x := by
    have he := congrArg (fun (u : V d ≃+ V d) => vectorWord d (u ((vectorWord d).symm x))) hb
    change vectorWord d ((vectorWord d).symm (f.base (vectorWord d ((vectorWord d).symm x)))) =
      vectorWord d ((vectorWord d).symm (g.base (vectorWord d ((vectorWord d).symm x)))) at he
    simpa only [Equiv.apply_symm_apply] using he
  have haf (x : BitVec r) : f.fiber x = g.fiber x := by
    have he := congrArg (fun (u : V r ≃+ V r) => vectorWord r (u ((vectorWord r).symm x))) hf
    change vectorWord r ((vectorWord r).symm (f.fiber (vectorWord r ((vectorWord r).symm x)))) =
      vectorWord r ((vectorWord r).symm (g.fiber (vectorWord r ((vectorWord r).symm x)))) at he
    simpa only [Equiv.apply_symm_apply] using he
  have sq (x : BitVec d) : (form (coeff A)).eval x x = (form (coeff B)).eval x x := by
    apply (BinaryForm.equiv_fiber_leftInverse e' (squares_full B)).injective
    exact ((haf _).symm.trans (f.square_relation x)).trans
      ((congrArg (fun t => (form (coeff C)).eval t t) (hab x)).trans (g.square_relation x).symm)
  apply Subtype.ext
  ext k t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  have eq := congrFun (recover_coefficient sq hij) k
  have h := congrArg toF2 eq
  simpa only [coeff, dif_pos hij, toF2_toBool] using h

set_option maxHeartbeats 1000000 in
/-- Sharp finite-orbit inequality: all surjective coefficient arrays are
counted, and only invertible basis changes at source and target are charged. -/
theorem sharp_orbit_bound (d r : ℕ) (hr : r ≤ d*(d+1)/2) :
    (∏ i : Fin r, (2^(d*(d+1)/2) - 2^i.val)) ≤
      (classesOfOrder (2^(d+r))).ncard *
      ((∏ i : Fin d, (2^d - 2^i.val)) * (∏ i : Fin r, (2^r - 2^i.val))) := by
  classical
  let F := family (d:=d) (r:=r)
  let C := (familyClasses F).ncard
  let rep := representative F
  let tag := fun A : Good d r =>
    (label F A,baseChange (toRepresentative F A),fiberChange (toRepresentative F A))
  have inj : Function.Injective tag := by
    intro A B eq
    have lab := congrArg Prod.fst eq
    have eqb := congrArg (fun x => x.2.1) eq
    have eqf := congrArg (fun x => x.2.2) eq
    have compare {k l : Fin C} (hl : k=l) (f : family A ≃* family (rep k)) (g : family B ≃* family (rep l))
        (h1 : baseChange f=baseChange g) (h2 : fiberChange f=fiberChange g) : A=B := by
      subst l
      exact equal_code f g h1 h2
    exact compare lab (toRepresentative F A) (toRepresentative F B) eqb eqf
  have h := Nat.card_le_card_of_injective tag inj
  rw [good_card d r hr, Nat.card_prod, Nat.card_prod, cardAddAut d, cardAddAut r, Nat.card_fin] at h
  exact h.trans (Nat.mul_le_mul_right _ (family_count_le F _ family_card))

end Erdos1160Certificate.SharpBinary

-- Source module SharpNumerals
namespace Erdos1160Certificate.SharpBinary
open OfficialCount

theorem lower128 : 315 ≤ (classesOfOrder 128).ncard := by
  have h := sharp_orbit_bound 4 3 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

theorem lower256 : 20940 ≤ (classesOfOrder 256).ncard := by
  have h := sharp_orbit_bound 5 3 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

theorem lower1024 : 47595212443 ≤ (classesOfOrder 1024).ncard := by
  have h := sharp_orbit_bound 6 4 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

end Erdos1160Certificate.SharpBinary


namespace Erdos1160Certificate.SharpBinary
open OfficialCount

theorem lower64 : 8 ≤ (classesOfOrder 64).ncard := by
  have h := sharp_orbit_bound 4 2 (by decide)
  norm_num [Fin.prod_univ_succ] at h
  omega

end Erdos1160Certificate.SharpBinary

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R2_H4_R1.H3 :=
  Erdos1160LargePrime.large_prime_leaf_of_small_endpoints
    Erdos1160LargePrime.lower_order32
    (by exact Erdos1160Certificate.SharpBinary.lower64)
    (by exact (by decide : 128 ≤ 315).trans Erdos1160Certificate.SharpBinary.lower128)
