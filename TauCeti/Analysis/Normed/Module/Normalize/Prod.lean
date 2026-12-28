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
  rw [mixedDirection_def, NormedSpace.normalize, Prod.smul_mk]

/-- The first direction is independent of the second input and relative scale. -/
@[simp] theorem normalize_fst_mixedDirection (x : E) (y : F) (r : ℝ) :
    NormedSpace.normalize (mixedDirection (x, y, r)).1 = NormedSpace.normalize x := by
  obtain ⟨c, hc, he⟩ := exists_mixedDirection_eq_smul x y r
  rw [he]
  exact normalize_smul_of_pos hc x

/-- Exponential scaling preserves the second direction. -/
@[simp] theorem normalize_snd_mixedDirection (x : E) (y : F) (r : ℝ) :
    NormedSpace.normalize (mixedDirection (x, y, r)).2 = NormedSpace.normalize y := by
  obtain ⟨c, hc, he⟩ := exists_mixedDirection_eq_smul x y r
  rw [he]
  exact (normalize_smul_of_pos hc _).trans (normalize_smul_of_pos (exp_pos r) y)

/-- On nonzero inputs the relative scale translates the log ratio of the radii. -/
@[simp] theorem log_norm_div_mixedDirection {x : E} {y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (r : ℝ) :
    log (‖(mixedDirection (x, y, r)).2‖ / ‖(mixedDirection (x, y, r)).1‖) =
      r + log (‖y‖ / ‖x‖) := by
  obtain ⟨c, hc, he⟩ := exists_mixedDirection_eq_smul x y r
  simp only [he, norm_smul, Real.norm_of_nonneg hc.le, Real.norm_of_nonneg (exp_pos r).le,
    mul_div_mul_left _ _ hc.ne']
  rw [mul_div_assoc, log_mul (exp_ne_zero r)
    (div_ne_zero (norm_ne_zero_iff.mpr hy) (norm_ne_zero_iff.mpr hx)), log_exp]

/-- The two directions and the log ratio reconstruct the normalized pair, even on the axes. -/
@[simp] theorem mixedDirection_normalize (x : E) (y : F) :
    mixedDirection (NormedSpace.normalize x, NormedSpace.normalize y, log (‖y‖ / ‖x‖)) =
      NormedSpace.normalize (x, y) := by
  by_cases hx : x = 0
  · subst x
    have he : NormedSpace.normalize ((0 : E), y) = (0, NormedSpace.normalize y) := by
      simp [NormedSpace.normalize, Prod.norm_def]
    simpa [mixedDirection, he] using normalize_normalize ((0 : E), y)
  have hx' := norm_pos_iff.mpr hx
  have he : Real.exp (log (‖y‖ / ‖x‖)) • NormedSpace.normalize y = ‖x‖⁻¹ • y := by
    by_cases hy : y = 0
    · simp [hy]
    rw [exp_log (div_pos (norm_pos_iff.mpr hy) hx'), div_eq_inv_mul, mul_smul,
      norm_smul_normalize]
  dsimp only [mixedDirection]
  have hn : NormedSpace.normalize x = ‖x‖⁻¹ • x := by
    rw [eq_inv_smul_iff₀ hx'.ne', norm_smul_normalize]
  rw [he, hn, ← Prod.smul_mk, normalize_smul_of_pos (inv_pos.mpr hx')]

end NormedSpace
