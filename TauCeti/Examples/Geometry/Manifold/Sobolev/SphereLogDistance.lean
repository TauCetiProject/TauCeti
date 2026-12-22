/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Sphere
public import TauCeti.Geometry.Manifold.Sobolev.FirstOrder
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Sobolev.Local.LogNorm
import TauCeti.Geometry.Manifold.Instances.Sphere.Basic

/-!
# Checks: the logarithm of the distance to a point of `S²`

This file checks the class `TauCeti.MemW1pLocM` of first-order local Sobolev functions on a
manifold against the logarithm of the distance to a point `x₀` of the unit sphere of a
three-dimensional real inner product space, with its stereographic charts:
`x ↦ log ‖x - x₀‖` is in `W^{1,p}_loc(S²; ℝ)` exactly when `p < 2`
(`TauCeti.Examples.memW1pLocM_log_norm_sub_iff`).

The sphere is covered by the stereographic projections from `x₀` and from `-x₀`. With
`r = ‖y‖` the norm of a point `y` of the model plane, the point of the sphere at `y` satisfies
`‖x - x₀‖² = 16 / (r² + 4)` in the projection from `x₀`, so that the function is smooth there,
and `‖x - x₀‖² = 4 r² / (r² + 4)` in the projection from `-x₀`, so that the function is
`log ‖y‖` plus a smooth function (`TauCeti.norm_coe_stereographic'_symm_sub_sq` and
`TauCeti.norm_coe_stereographic'_symm_add_sq`). The exponent is then that of `log ‖y‖` in the
plane (`TauCeti.memW1pLoc_log_norm_iff_of_finrank_eq_two`).
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti.Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- The function `y ↦ ‖y‖² + 4` is smooth. -/
private theorem contDiff_norm_sq_add_four :
    ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + 4 :=
  (contDiff_norm_sq ℝ).add contDiff_const

/-- In the stereographic chart from `v`, the logarithm of the distance to `v` is the smooth
function `log (16 / (‖y‖² + 4)) / 2`. -/
private theorem log_norm_coe_stereographic'_symm_sub [Fact (finrank ℝ E = n + 1)]
    (v : sphere (0 : E) 1) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖((stereographic' n v).symm y : E) - v‖) =
      fun y ↦ Real.log (16 / (‖y‖ ^ 2 + 4)) / 2 := by
  funext y
  rw [← Real.sqrt_sq (norm_nonneg (((stereographic' n v).symm y : E) - v)),
    Real.log_sqrt (sq_nonneg _), norm_coe_stereographic'_symm_sub_sq]

/-- In the stereographic chart from `v`, the logarithm of the distance to the antipode `-v` is
`log ‖y‖` plus the smooth function `(log 4 - log (‖y‖² + 4)) / 2`. -/
private theorem log_norm_coe_stereographic'_symm_add [Fact (finrank ℝ E = n + 1)]
    (v : sphere (0 : E) 1) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖((stereographic' n v).symm y : E) + v‖) =
      (fun y ↦ Real.log ‖y‖) + fun y ↦ (Real.log 4 - Real.log (‖y‖ ^ 2 + 4)) / 2 := by
  funext y
  rw [Pi.add_apply, ← Real.sqrt_sq (norm_nonneg (((stereographic' n v).symm y : E) + v)),
    Real.log_sqrt (sq_nonneg _), norm_coe_stereographic'_symm_add_sq]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  ring

variable [Fact (finrank ℝ E = 2 + 1)]

/-- **`log ‖x - x₀‖` on `S²`.** On the unit sphere of a three-dimensional real inner product
space, with its stereographic charts, the logarithm of the distance to a point `x₀` is in
`W^{1,p}_loc(S²; ℝ)` exactly when `p < 2`. -/
theorem memW1pLocM_log_norm_sub_iff {p : ℝ≥0∞} (x₀ : sphere (0 : E) 1) :
    MemW1pLocM (𝓡 2) p (fun x : sphere (0 : E) 1 ↦ Real.log ‖(x : E) - x₀‖) ↔ p < 2 := by
  -- Test the two stereographic charts from `x₀` and from `-x₀`, which cover the sphere.
  have hcover : ⋃ b : Bool, (bif b then stereographic' 2 (-x₀) else stereographic' 2 x₀).source =
      univ := by
    refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ?_
    by_cases hx : x = x₀
    · exact ⟨true, by subst hx; simpa using ne_neg_of_mem_unit_sphere ℝ x⟩
    · exact ⟨false, by simpa using hx⟩
  rw [memW1pLocM_iff_of_iUnion_source_eq_univ
    (fun b ↦ by cases b <;> exact stereographic'_mem_maximalAtlas _) hcover, Bool.forall_bool]
  have htop (v : sphere (0 : E) 1) : (⟨((stereographic' 2 v).extend (𝓡 2)).target,
      (stereographic' 2 v).isOpen_extend_target⟩ : Opens (EuclideanSpace ℝ (Fin 2))) = ⊤ := by
    ext; simp
  simp only [Bool.cond_true, Bool.cond_false, htop, Function.comp_def,
    OpenPartialHomeomorph.extend_coe_symm, modelWithCornersSelf_coe_symm, id_eq]
  -- In the chart from `x₀` the function is smooth; in the chart from `-x₀` it is `log ‖y‖` plus
  -- the smooth function `g`.
  have h := log_norm_coe_stereographic'_symm_add (n := 2) (-x₀)
  simp only [coe_neg_sphere, ← sub_eq_add_neg] at h
  rw [log_norm_coe_stereographic'_symm_sub, h]
  set g : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (Real.log 4 - Real.log (‖y‖ ^ 2 + 4)) / 2
  have hg : MemW1pLoc p ⊤ g := ContDiff.memW1pLoc <|
    (contDiff_const.sub (contDiff_norm_sq_add_four.log fun y ↦ by positivity)).div_const 2
  have hfalse : MemW1pLoc p ⊤ fun y : EuclideanSpace ℝ (Fin 2) ↦
      Real.log (16 / (‖y‖ ^ 2 + 4)) / 2 := ContDiff.memW1pLoc <|
    ((contDiff_const.div contDiff_norm_sq_add_four fun y ↦ by positivity).log
      fun y ↦ (div_pos (by norm_num : (0 : ℝ) < 16) (by positivity)).ne').div_const 2
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hp ↦ ⟨hfalse, ?_⟩⟩
  · have := h.sub hg
    simp only [add_sub_cancel_right] at this
    exact (memW1pLoc_log_norm_iff_of_finrank_eq_two finrank_euclideanSpace_fin
      (Opens.mem_top _)).1 this
  · exact ((memW1pLoc_log_norm_iff_of_finrank_eq_two finrank_euclideanSpace_fin
      (Opens.mem_top _)).2 hp).add hg

end TauCeti.Examples
