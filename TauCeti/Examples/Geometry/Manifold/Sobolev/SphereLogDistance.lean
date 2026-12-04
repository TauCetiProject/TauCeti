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
import TauCeti.Geometry.Manifold.Instances.Sphere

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
`log ‖y‖` plus a smooth function. The exponent is then that of `log ‖y‖` in the plane
(`TauCeti.memW1pLoc_log_norm_iff_of_finrank_eq_two`).
-/

public section

open MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Manifold RealInnerProductSpace

namespace TauCeti.Examples

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-- Pythagoras for a vector orthogonal to a unit vector. -/
private theorem norm_smul_add_smul_sq {w v : E} (hwv : ⟪w, v⟫ = 0) (hv : ‖v‖ = 1) (a b : ℝ) :
    ‖a • w + b • v‖ ^ 2 = a ^ 2 * ‖w‖ ^ 2 + b ^ 2 := by
  have h : ⟪a • w, b • v⟫ = 0 := by simp [inner_smul_left, inner_smul_right, hwv]
  rw [sq, norm_add_sq_eq_norm_sq_add_norm_sq_real h, norm_smul, norm_smul, hv]
  simp only [Real.norm_eq_abs]
  nlinarith [sq_abs a, sq_abs b]

variable [Fact (finrank ℝ E = n + 1)]

/-- Inverse stereographic projection from `v` writes the point of the sphere at `y` as a
combination of a vector of norm `‖y‖` orthogonal to `v` and of `v`. -/
private theorem exists_coe_stereographic'_symm_eq (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) : ∃ w : E, ⟪w, (v : E)⟫ = 0 ∧ ‖w‖ = ‖y‖ ∧
      ((stereographic' n v).symm y : E) =
        (4 / (‖y‖ ^ 2 + 4)) • w + ((‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4)) • (v : E) := by
  let U := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) n
    (ne_zero_of_mem_unit_sphere v)).repr
  have hw : ‖(U.symm y : E)‖ = ‖y‖ := by rw [Submodule.norm_coe, LinearIsometryEquiv.norm_map]
  refine ⟨U.symm y, Submodule.inner_left_of_mem_orthogonal
    (Submodule.mem_span_singleton_self _) (U.symm y).property, hw, ?_⟩
  rw [stereographic'_symm_apply]
  change (‖(U.symm y : E)‖ ^ 2 + 4)⁻¹ • (4 : ℝ) • (U.symm y : E) +
    (‖(U.symm y : E)‖ ^ 2 + 4)⁻¹ • (‖(U.symm y : E)‖ ^ 2 - 4) • (v : E) = _
  rw [hw, smul_smul, smul_smul, div_eq_inv_mul, div_eq_inv_mul]

/-- In the stereographic projection from `v`, the point of the sphere at `y` is at squared
distance `16 / (‖y‖² + 4)` from `v`. -/
theorem norm_coe_stereographic'_symm_sub_sq (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖((stereographic' n v).symm y : E) - v‖ ^ 2 = 16 / (‖y‖ ^ 2 + 4) := by
  obtain ⟨w, hwv, hw, h⟩ := exists_coe_stereographic'_symm_eq v y
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have hc : ((‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4)) • (v : E) - (v : E) =
      (-8 / (‖y‖ ^ 2 + 4)) • (v : E) := by
    have hr : (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) - 1 = -8 / (‖y‖ ^ 2 + 4) := by
      field_simp
      ring
    rw [← hr, sub_smul, one_smul]
  rw [h, add_sub_assoc, hc, norm_smul_add_smul_sq hwv hv, hw]
  field_simp
  ring

/-- In the stereographic projection from `v`, the point of the sphere at `y` is at squared
distance `4 ‖y‖² / (‖y‖² + 4)` from the antipode `-v`. -/
theorem norm_coe_stereographic'_symm_add_sq (v : sphere (0 : E) 1)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖((stereographic' n v).symm y : E) + v‖ ^ 2 = 4 * ‖y‖ ^ 2 / (‖y‖ ^ 2 + 4) := by
  obtain ⟨w, hwv, hw, h⟩ := exists_coe_stereographic'_symm_eq v y
  have hv : ‖(v : E)‖ = 1 := norm_eq_of_mem_sphere v
  have hc : ((‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4)) • (v : E) + (v : E) =
      (2 * ‖y‖ ^ 2 / (‖y‖ ^ 2 + 4)) • (v : E) := by
    have hr : (‖y‖ ^ 2 - 4) / (‖y‖ ^ 2 + 4) + 1 = 2 * ‖y‖ ^ 2 / (‖y‖ ^ 2 + 4) := by
      field_simp
      ring
    rw [← hr, add_smul, one_smul]
  rw [h, add_assoc, hc, norm_smul_add_smul_sq hwv hv, hw]
  field_simp
  ring

/-- The logarithm of a norm is half the logarithm of its square. -/
private theorem log_norm_eq_half_log_sq {F : Type*} [NormedAddCommGroup F] (x : F) :
    Real.log ‖x‖ = Real.log (‖x‖ ^ 2) / 2 := by
  rw [Real.log_pow]
  push_cast
  ring

/-- In the stereographic projection from `v`, the logarithm of the distance to `v` is the smooth
function `log (16 / (‖y‖² + 4)) / 2`. -/
theorem log_norm_coe_stereographic'_symm_sub (v : sphere (0 : E) 1) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖((stereographic' n v).symm y : E) - v‖) =
      fun y ↦ Real.log (16 / (‖y‖ ^ 2 + 4)) / 2 := by
  funext y
  rw [log_norm_eq_half_log_sq, norm_coe_stereographic'_symm_sub_sq]

/-- In the stereographic projection from `v`, the logarithm of the distance to the antipode `-v`
is `log ‖y‖` plus the smooth function `(log 4 - log (‖y‖² + 4)) / 2`. -/
theorem log_norm_coe_stereographic'_symm_add (v : sphere (0 : E) 1) :
    (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.log ‖((stereographic' n v).symm y : E) + v‖) =
      (fun y ↦ Real.log ‖y‖) + fun y ↦ (Real.log 4 - Real.log (‖y‖ ^ 2 + 4)) / 2 := by
  funext y
  rw [Pi.add_apply, log_norm_eq_half_log_sq, norm_coe_stereographic'_symm_add_sq]
  rcases eq_or_ne y 0 with rfl | hy0
  · simp
  rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow]
  push_cast
  ring

/-- The function `y ↦ ‖y‖² + 4` is smooth. -/
private theorem contDiff_norm_sq_add_four :
    ContDiff ℝ 1 fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 + 4 :=
  (contDiff_norm_sq ℝ).add contDiff_const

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
    exact (memW1pLoc_log_norm_iff_of_finrank_eq_two finrank_euclideanSpace_fin trivial).1 this
  · exact ((memW1pLoc_log_norm_iff_of_finrank_eq_two finrank_euclideanSpace_fin
      (Opens.mem_top _)).2 hp).add hg

end TauCeti.Examples
