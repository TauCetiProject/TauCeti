/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Mixed directions on a product sphere

A unit direction in each factor and the log ratio of the radii parametrize the part
of the unit sphere where both components are nonzero.
-/

public section

open Real

namespace NormedSpace

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Normalize a pair after scaling its second component. For unit inputs the log ratio
of the second radius to the first is the supplied real parameter. -/
noncomputable def mixedDirection (p : E × F × ℝ) : E × F :=
  NormedSpace.normalize (p.1, Real.exp p.2.2 • p.2.1)

/-- The exponential scaling formula for a mixed direction. -/
theorem mixedDirection_def (p : E × F × ℝ) :
    mixedDirection p = NormedSpace.normalize (p.1, Real.exp p.2.2 • p.2.1) := (rfl)

/-- The two directions and the log ratio recover the parameters on the mixed stratum. -/
@[simp] theorem mixedDirection_coordinates {x : E} {y : F}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r : ℝ) :
    let p := mixedDirection (x, y, r)
    (NormedSpace.normalize p.1, NormedSpace.normalize p.2, log (‖p.2‖ / ‖p.1‖)) = (x, y, r) := by
  have h : (x, Real.exp r • y) ≠ 0 := fun e ↦
    (norm_ne_zero_iff.mp (by simp [hx]) : x ≠ 0) (congrArg Prod.fst e)
  have ha := inv_pos.mpr (norm_pos_iff.mpr h)
  have hp : mixedDirection (x, y, r) =
      (‖(x, Real.exp r • y)‖⁻¹ • x, ‖(x, Real.exp r • y)‖⁻¹ • Real.exp r • y) := by
    simp only [mixedDirection_def, NormedSpace.normalize, Prod.smul_mk]
  dsimp only
  rw [hp]
  dsimp only
  rw [normalize_smul_of_pos ha, normalize_smul_of_pos ha, normalize_smul_of_pos (exp_pos r),
    normalize_eq_self_of_norm_eq_one hx, normalize_eq_self_of_norm_eq_one hy]
  simp only [norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (exp_pos r).le,
    hx, hy, mul_one, mul_div_cancel_left₀ _ ha.ne', log_exp]

/-- Normalizing each nonzero component and recording its relative scale loses no
information on the unit section. -/
@[simp] theorem mixedDirection_normalize {x : E} {y : F} (h : ‖(x, y)‖ = 1) :
    mixedDirection (NormedSpace.normalize x, NormedSpace.normalize y, log (‖y‖ / ‖x‖)) =
      (x, y) := by
  have hp := normalize_eq_self_of_norm_eq_one h
  by_cases hx : x = 0
  · subst x
    have hy : ‖y‖ = 1 := by simpa [Prod.norm_def, max_eq_right (norm_nonneg y)] using h
    simpa [mixedDirection, normalize_eq_self_of_norm_eq_one hy] using hp
  by_cases hy : y = 0
  · subst y
    have hu : ‖x‖ = 1 := by simpa [Prod.norm_def, max_eq_left (norm_nonneg x)] using h
    simpa [mixedDirection, normalize_eq_self_of_norm_eq_one hu] using hp
  have hx' := norm_pos_iff.mpr hx
  have hy' := norm_pos_iff.mpr hy
  have he : Real.exp (log (‖y‖ / ‖x‖)) • NormedSpace.normalize y = ‖x‖⁻¹ • y := by
    rw [exp_log (div_pos hy' hx'), div_eq_inv_mul, mul_smul, norm_smul_normalize]
  dsimp only [mixedDirection]
  rw [he, show NormedSpace.normalize x = ‖x‖⁻¹ • x from rfl, ← Prod.smul_mk,
    normalize_smul_of_pos (inv_pos.mpr hx'), hp]

end NormedSpace
