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

/-- The mixed direction lies on the unit sphere exactly off the common origin. -/
@[simp] theorem norm_mixedDirection_eq_one_iff (p : E × F × ℝ) :
    ‖mixedDirection p‖ = 1 ↔ p.1 ≠ 0 ∨ p.2.1 ≠ 0 := by
  rw [mixedDirection_def, norm_normalize_eq_one_iff]
  simp [Prod.ext_iff, Real.exp_ne_zero]
  tauto

private theorem exists_mixedDirection_eq_smul (x : E) (y : F) (r : ℝ) :
    ∃ c : ℝ, 0 < c ∧ mixedDirection (x, y, r) = (c • x, c • Real.exp r • y) := by
  by_cases h : x ≠ 0 ∨ y ≠ 0
  swap
  · push Not at h
    refine ⟨1, one_pos, ?_⟩
    simp only [h.1, h.2, mixedDirection_def, smul_zero]
    exact normalize_zero_eq_zero
  have hu := (norm_mixedDirection_eq_one_iff (x, y, r)).mpr h
  rw [mixedDirection_def, norm_normalize_eq_one_iff] at hu
  have hp := norm_pos_iff.mpr hu
  refine ⟨_, inv_pos.mpr hp, ?_⟩
  rw [mixedDirection_def, ← Prod.smul_mk]
  exact (eq_inv_smul_iff₀ hp.ne').mpr (norm_smul_normalize _)

/-- The first direction is independent of the second input and relative scale. -/
@[simp] theorem normalize_fst_mixedDirection {x : E} (hx : ‖x‖ = 1) (y : F) (r : ℝ) :
    NormedSpace.normalize (mixedDirection (x, y, r)).1 = x := by
  obtain ⟨c, hc, he⟩ := exists_mixedDirection_eq_smul x y r
  rw [he]
  dsimp only
  rw [normalize_smul_of_pos hc, normalize_eq_self_of_norm_eq_one hx]

/-- Exponential scaling preserves the second unit direction. -/
@[simp] theorem normalize_snd_mixedDirection (x : E) {y : F} (hy : ‖y‖ = 1) (r : ℝ) :
    NormedSpace.normalize (mixedDirection (x, y, r)).2 = y := by
  obtain ⟨c, hc, he⟩ := exists_mixedDirection_eq_smul x y r
  rw [he]
  dsimp only
  rw [normalize_smul_of_pos hc, normalize_smul_of_pos (exp_pos r),
    normalize_eq_self_of_norm_eq_one hy]

/-- On unit inputs the log ratio of the component norms recovers the real coordinate. -/
@[simp] theorem log_norm_div_mixedDirection {x : E} {y : F}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r : ℝ) :
    log (‖(mixedDirection (x, y, r)).2‖ / ‖(mixedDirection (x, y, r)).1‖) = r := by
  obtain ⟨c, hc, he⟩ := exists_mixedDirection_eq_smul x y r
  simp only [he, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (exp_pos r).le,
    hx, hy, mul_one, mul_div_cancel_left₀ _ hc.ne', log_exp]

/-- The two directions and the log ratio recover the parameters on the mixed stratum. -/
theorem mixedDirection_coordinates {x : E} {y : F}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (r : ℝ) :
    let p := mixedDirection (x, y, r)
    (NormedSpace.normalize p.1, NormedSpace.normalize p.2, log (‖p.2‖ / ‖p.1‖)) = (x, y, r) := by
  exact Prod.ext (normalize_fst_mixedDirection hx y r)
    (Prod.ext (normalize_snd_mixedDirection x hy r) (log_norm_div_mixedDirection hx hy r))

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
  have hxn : NormedSpace.normalize x = ‖x‖⁻¹ • x :=
    (eq_inv_smul_iff₀ hx'.ne').mpr (norm_smul_normalize x)
  dsimp only [mixedDirection]
  rw [he, hxn, ← Prod.smul_mk,
    normalize_smul_of_pos (inv_pos.mpr hx'), hp]

end NormedSpace
