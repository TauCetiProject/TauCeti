/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Analysis.Normed.Lp.LpEquiv

/-!
# Two-coordinate sequences and binary ℓᵖ products

The norm identities `lp.norm_finTwo` and `PiLp.norm_finTwo` identify the two-coordinate
sequence and finite `Lᵖ` norms with the binary product norm. The linear isometry
`lp.finTwoLinearIsometryEquiv` transports between `lp E p` and `WithLp p (E 0 × E 1)`,
allowing results about sequence spaces to be used for binary products. It is built from
Mathlib's `lpPiLpₗᵢ` and `LinearEquiv.piFinTwo`.
-/

public section

noncomputable section

open WithLp
open scoped ENNReal NNReal

namespace lp

/-- The sequence norm on two coordinates agrees with the binary product norm. -/
theorem norm_finTwo {E : Fin 2 → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}
    (x : lp E p) :
    ‖x‖ = ‖toLp p (x 0, x 1)‖ := by
  classical
  rcases p.trichotomy with rfl | rfl | hp
  · rw [lp.norm_eq_card_dsupport, Set.Finite.toFinset_ofPred,
      Finset.natCast_card_filter, Fin.sum_univ_two]
    simp
  · rw [WithLp.prod_norm_eq_sup]
    apply (lp.isLUB_norm x).unique
    simpa [Fin.range_fin_succ, Fin.tail] using
      (isLUB_pair : IsLUB {‖x 0‖, ‖x 1‖} (‖x 0‖ ⊔ ‖x 1‖))
  · simp [lp.norm_eq_tsum_rpow hp,
      WithLp.prod_norm_eq_add hp, tsum_fintype, Fin.sum_univ_two]

/-- The two-coordinate sequence space is linearly isometric to the binary ℓᵖ product. -/
def finTwoLinearIsometryEquiv (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Fin 2 → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : lp E p ≃ₗᵢ[𝕜] WithLp p (E 0 × E 1) where
  __ := (lpPiLpₗᵢ E 𝕜).toLinearEquiv.trans ((LinearEquiv.piFinTwo 𝕜 E).withLpCongr p)
  norm_map' x := by exact (norm_finTwo x).symm

/-- The two-coordinate equivalence evaluates at the two indices. -/
@[simp]
theorem finTwoLinearIsometryEquiv_apply (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Fin 2 → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : lp E p) :
    finTwoLinearIsometryEquiv 𝕜 E p x = toLp p (x 0, x 1) := (rfl)

/-- The inverse two-coordinate equivalence recovers the dependent tuple. -/
theorem coe_finTwoLinearIsometryEquiv_symm (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    (E : Fin 2 → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : WithLp p (E 0 × E 1)) :
    ⇑((finTwoLinearIsometryEquiv 𝕜 E p).symm x) = (piFinTwoEquiv E).symm (ofLp x) := (rfl)

end lp

namespace PiLp

/-- The finite `Lᵖ` norm on two coordinates agrees with the binary product norm. -/
theorem norm_finTwo {E : Fin 2 → Type*} [∀ i, Norm (E i)] {p : ℝ≥0∞} (x : PiLp p E) :
    ‖x‖ = ‖toLp p (x 0, x 1)‖ := by
  classical
  rcases p.trichotomy with rfl | rfl | hp
  · rw [norm_eq_card, Set.Finite.toFinset_ofPred, Finset.natCast_card_filter, Fin.sum_univ_two,
      WithLp.prod_norm_eq_card]
    split_ifs <;> simp_all
  · have hb : BddAbove (Set.range fun i ↦ ‖x i‖) := (Set.finite_range _).bddAbove
    rw [norm_eq_ciSup, WithLp.prod_norm_eq_sup]
    exact le_antisymm (ciSup_le fun i ↦ by fin_cases i <;> simp)
      (sup_le (le_ciSup hb 0) (le_ciSup hb 1))
  · simp [norm_eq_sum hp, WithLp.prod_norm_eq_add hp, Fin.sum_univ_two]

end PiLp
