import OMAReductions.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1

/-! Dyadic monotonicity follows by doubling the previous endpoint. -/

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_R1_H2_R1_H2_R1.H2 := by
  intro m hm
  calc
    Erdos1160.g (2 ^ (m - 1)) ≤ Erdos1160.g (2 * 2 ^ (m - 1)) :=
      OMA.R_Erdos1160_erdos_1160_R1.g_le_g_two_mul (2 ^ (m - 1))
    _ = Erdos1160.g (2 ^ m) := by rw [← pow_succ', Nat.sub_add_cancel hm]
