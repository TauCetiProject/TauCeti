/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.LpKoopman.Pullback

/-!
# Worked example: pullbacks compose in the reverse order

Let the permutations of `Fin 3` act on `Fin 3` with counting measure, and take the transpositions
`σ = (0 1)` and `τ = (1 2)` and the indicator `f = 1_{0}`. Then
`C_(στ) f = 1_{2} = C_τ (C_σ f)`, while `C_σ (C_τ f) = 1_{1}`: the Koopman operators compose in
the reverse order, as `TauCeti.lpPullback_op_mul` states.
-/

public section

noncomputable section

open MeasureTheory MulOpposite TauCeti

namespace TauCeti.Examples.LpKoopmanPullback

/-- The preimage of a point `a` under a permutation `σ` is the point `σ⁻¹ a`. -/
theorem preimage_perm_smul_singleton (σ : Equiv.Perm (Fin 3)) (a : Fin 3) :
    (σ • · : Fin 3 → Fin 3) ⁻¹' {a} = {σ⁻¹ a} := by
  ext x
  simp [Equiv.Perm.smul_def, ← Equiv.eq_symm_apply]

/-- Permutations of `Fin 3` preserve counting measure. -/
theorem measurePreserving_perm_smul (σ : Equiv.Perm (Fin 3)) :
    MeasurePreserving (σ • ·) (Measure.count : Measure (Fin 3)) Measure.count := by
  refine ⟨measurable_of_finite _, Measure.ext_iff_singleton.2 fun a ↦ ?_⟩
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton a),
    preimage_perm_smul_singleton]
  simp

/-- The indicator of a point of `Fin 3`, in `L²` for counting measure. -/
def ind (a : Fin 3) : Lp ℝ 2 (Measure.count : Measure (Fin 3)) :=
  indicatorConstLp 2 (measurableSet_singleton a).nullMeasurableSet (by simp) 1

/-- The Koopman operator of a permutation `π` sends the indicator of `a` to that of `π⁻¹ a`. -/
theorem lpPullback_ind (π : Equiv.Perm (Fin 3)) (a : Fin 3) :
    lpPullback ℝ ℝ 2 Measure.count measurePreserving_perm_smul (op π) (ind a) = ind (π⁻¹ a) := by
  rw [ind, lpPullback_indicatorConstLp (measurableSet_singleton a)]
  simp only [unop_op, ind, preimage_perm_smul_singleton]

/-- The transposition `σ = (0 1)`. -/
abbrev σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The transposition `τ = (1 2)`. -/
abbrev τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- **Check.** `C_(στ) 1_{0} = 1_{2}`. -/
example : lpPullback ℝ ℝ 2 Measure.count measurePreserving_perm_smul (op (σ * τ)) (ind 0) =
    ind 2 := by
  rw [lpPullback_ind, show (σ * τ)⁻¹ 0 = 2 by decide]

/-- **Check.** `C_τ (C_σ 1_{0}) = 1_{2}`. -/
example : lpPullback ℝ ℝ 2 Measure.count measurePreserving_perm_smul (op τ)
    (lpPullback ℝ ℝ 2 Measure.count measurePreserving_perm_smul (op σ) (ind 0)) = ind 2 := by
  rw [lpPullback_ind, lpPullback_ind, show τ⁻¹ (σ⁻¹ 0) = 2 by decide]

/-- **Check.** `C_σ (C_τ 1_{0}) = 1_{1}`, which differs from `C_(στ) 1_{0} = 1_{2}`. -/
example : lpPullback ℝ ℝ 2 Measure.count measurePreserving_perm_smul (op σ)
    (lpPullback ℝ ℝ 2 Measure.count measurePreserving_perm_smul (op τ) (ind 0)) = ind 1 := by
  rw [lpPullback_ind, lpPullback_ind, show σ⁻¹ (τ⁻¹ 0) = 1 by decide]

end TauCeti.Examples.LpKoopmanPullback
