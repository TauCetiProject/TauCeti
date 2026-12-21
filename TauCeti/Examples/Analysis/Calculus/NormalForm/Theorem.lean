/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.NormalForm.Theorem
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Checks of the normal form theorem on Banach spaces

These examples test the charts and the singular part of the normal form theorem
(`HasStrictFDerivAt.exists_normalForm`) on maps between `ℝ` and `ℝ²`.

* **The graph of the square.** For `x ↦ (x, x²)` at `0`, with derivative `x ↦ (x, 0)`, coimage
  `ℝ` and cokernel `{0} × ℝ`, the Lyapunov–Schmidt chart is the identity, the target chart is
  `(y₁, y₂) ↦ (y₁, y₂ - y₁²)`, the map reads `x ↦ (x, 0)` in these charts and the singular part
  is `0`. The identity target chart does not work here: `x ↦ (x, x²)` is not itself an abstract
  normal form (`TauCeti.AbstractNormalFormExample.not_exists_eqOn_graph_square`).
* **The cube.** For `x ↦ x³` at `0`, with derivative `0`, coimage `⊥` and cokernel `ℝ`, both
  charts are the identity and the singular part is `x ↦ x³`: the map is its own normal form. At
  `a ≠ 0` the derivative is invertible and the singular part of the abstract normal form is `0`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Theorem 3.5 and Remarks 3.6.
-/

public section

noncomputable section

open Set Submodule ContinuousLinearMap ContinuousLinearMap.HasGeneralizedInverse HasStrictFDerivAt

namespace TauCeti.NormalFormTheoremExample

/-! ### The graph of the square -/

/-- The strict derivative of `x ↦ (x, x²)` at `0` is `x ↦ (x, 0)`. -/
theorem hasStrictFDerivAt_graphSquare :
    HasStrictFDerivAt (fun x : ℝ ↦ (x, x ^ 2)) (inl ℝ ℝ ℝ) 0 := by
  have h := (hasStrictFDerivAt_id (0 : ℝ)).prodMk (hasStrictDerivAt_pow 2 (0 : ℝ)).hasStrictFDerivAt
  refine h.congr_fderiv (ContinuousLinearMap.ext fun x ↦ ?_)
  simp

theorem hasGeneralizedInverse_inl : (inl ℝ ℝ ℝ).HasGeneralizedInverse :=
  HasLeftInverse.hasGeneralizedInverse ⟨fst ℝ ℝ ℝ, fun x ↦ by rw [inl_apply, coe_fst']⟩

theorem isTopCompl_ker_inl : (inl ℝ ℝ ℝ).ker.IsTopCompl ⊤ := by
  rw [coe_inl, Submodule.ker_inl]
  exact isTopCompl_bot_top

theorem isTopCompl_range_inr_range_inl : (inr ℝ ℝ ℝ).range.IsTopCompl (inl ℝ ℝ ℝ).range := by
  have := (inr ℝ ℝ ℝ).isTopCompl_range_ker_of_leftInverse (snd ℝ ℝ ℝ)
    fun x ↦ by rw [inr_apply, coe_snd']
  rwa [coe_snd, LinearMap.ker_snd, ← LinearMap.range_inl, ← coe_inl] at this

theorem continuousOn_graphSquare : ContinuousOn (fun x : ℝ ↦ (x, x ^ 2)) univ :=
  (continuous_id.prodMk (continuous_pow 2)).continuousOn

/-- Every point of `ℝ²` is `(p₁, 0) + (0, p₂)`, a point of the range of `x ↦ (x, 0)` plus a point
of `{0} × ℝ`. -/
private theorem eq_inl_add (p : ℝ × ℝ) : p = inl ℝ ℝ ℝ p.1 + ((0 : ℝ), p.2) := by
  rw [inl_apply, Prod.mk_add_mk, add_zero, zero_add]

private theorem mem_range_inr (t : ℝ) : ((0 : ℝ), t) ∈ (inr ℝ ℝ ℝ).range :=
  LinearMap.mem_range_self _ t

/-- The generalized inverse of `x ↦ (x, 0)` attached to the coimage `ℝ` and the cokernel
`{0} × ℝ` is the first projection. -/
theorem generalizedInverse_inl_apply (p : ℝ × ℝ) :
    hasGeneralizedInverse_inl.generalizedInverse isTopCompl_ker_inl isTopCompl_range_inr_range_inl
      p = p.1 := by
  conv_lhs => rw [eq_inl_add p]
  rw [map_add, generalizedInverse_apply_apply, generalizedInverse_apply_eq_zero_of_mem _ _ _
    (mem_range_inr p.2), add_zero, (projectionL_eq_self_iff _ _).2 mem_top]

/-- The projection onto the cokernel `{0} × ℝ` along the range of `x ↦ (x, 0)` is
`p ↦ (0, p₂)`. -/
theorem projectionL_range_inr_apply (p : ℝ × ℝ) :
    (inr ℝ ℝ ℝ).range.projectionL (inl ℝ ℝ ℝ).range isTopCompl_range_inr_range_inl p =
      ((0 : ℝ), p.2) := by
  have hp : inl ℝ ℝ ℝ p.1 ∈ (inl ℝ ℝ ℝ).range := LinearMap.mem_range_self _ p.1
  conv_lhs => rw [eq_inl_add p]
  rw [map_add, projectionL_apply_eq_zero_of_mem_right _ hp, zero_add,
    (projectionL_eq_self_iff _ _).2 (mem_range_inr p.2)]

/-- The Lyapunov–Schmidt chart of `x ↦ (x, x²)` at `0`, for the coimage `ℝ` and the cokernel
`{0} × ℝ`, is the identity. -/
theorem coe_lyapunovSchmidtChart_graphSquare :
    ⇑(hasStrictFDerivAt_graphSquare.lyapunovSchmidtChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl) = id := by
  ext x
  rw [coe_lyapunovSchmidtChart, lyapunovSchmidtMap_apply,
    (projectionL_apply_eq_zero_iff isTopCompl_ker_inl).2 mem_top, zero_add,
    generalizedInverse_inl_apply, Prod.fst_sub, sub_zero, id_eq]

/-- The inverse of the Lyapunov–Schmidt chart of `x ↦ (x, x²)` at `0` is the identity on its
target. -/
theorem lyapunovSchmidtChart_graphSquare_symm_apply {x : ℝ}
    (hx : x ∈ (hasStrictFDerivAt_graphSquare.lyapunovSchmidtChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl).target) :
    (hasStrictFDerivAt_graphSquare.lyapunovSchmidtChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl).symm x = x := by
  have h := (hasStrictFDerivAt_graphSquare.lyapunovSchmidtChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl).right_inv hx
  rwa [coe_lyapunovSchmidtChart_graphSquare, id_eq] at h

/-- The target chart of the normal form of `x ↦ (x, x²)` at `0` is
`(y₁, y₂) ↦ (y₁, y₂ - y₁²)`. -/
theorem normalFormTargetChart_graphSquare_apply {y : ℝ × ℝ}
    (hy : y.1 ∈ (hasStrictFDerivAt_graphSquare.lyapunovSchmidtChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl).target) :
    hasStrictFDerivAt_graphSquare.normalFormTargetChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl isOpen_univ continuousOn_graphSquare y =
      (y.1, y.2 - y.1 ^ 2) := by
  rw [normalFormTargetChart_apply, generalizedInverse_inl_apply, Prod.fst_sub, sub_zero,
    lyapunovSchmidtChart_graphSquare_symm_apply hy, projectionL_range_inr_apply]
  ext <;> simp

/-- The singular part of the normal form of `x ↦ (x, x²)` at `0` is `0`. -/
theorem normalFormSingular_graphSquare :
    hasStrictFDerivAt_graphSquare.normalFormSingular hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl = 0 :=
  funext fun _ ↦ normalFormSingular_eq_zero_of_mem _ _ _ _ mem_top

/-- In the Lyapunov–Schmidt chart and the target chart, `x ↦ (x, x²)` reads `x ↦ (x, 0)`. -/
theorem normalFormTargetChart_graphSquare_apply_graphSquare {x : ℝ}
    (hx : x ∈ (hasStrictFDerivAt_graphSquare.lyapunovSchmidtChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl).target) :
    hasStrictFDerivAt_graphSquare.normalFormTargetChart hasGeneralizedInverse_inl
      isTopCompl_ker_inl isTopCompl_range_inr_range_inl isOpen_univ continuousOn_graphSquare
        (x, x ^ 2) = (x, 0) := by
  rw [normalFormTargetChart_graphSquare_apply hx, sub_self]

/-! ### The cube -/

/-- The strict derivative of `x ↦ x³` at `a` is `x ↦ 3a² x`. -/
theorem hasStrictFDerivAt_cube (a : ℝ) :
    HasStrictFDerivAt (fun x : ℝ ↦ x ^ 3) (toSpanSingleton ℝ (3 * a ^ 2)) a := by
  simpa using (hasStrictDerivAt_pow 3 a).hasStrictFDerivAt

/-- The strict derivative of `x ↦ x³` at `0` is `0`. -/
theorem hasStrictFDerivAt_cube_zero : HasStrictFDerivAt (fun x : ℝ ↦ x ^ 3) (0 : ℝ →L[ℝ] ℝ) 0 :=
  (hasStrictFDerivAt_cube 0).congr_fderiv (by simp)

theorem isTopCompl_ker_zero : (0 : ℝ →L[ℝ] ℝ).ker.IsTopCompl ⊥ := by
  rw [toLinearMap_zero, LinearMap.ker_zero]
  exact isTopCompl_top_bot

theorem isTopCompl_top_range_zero : (⊤ : Submodule ℝ ℝ).IsTopCompl (0 : ℝ →L[ℝ] ℝ).range := by
  rw [toLinearMap_zero, LinearMap.range_zero]
  exact isTopCompl_top_bot

theorem continuousOn_cube : ContinuousOn (fun x : ℝ ↦ x ^ 3) univ :=
  (continuous_pow 3).continuousOn

/-- The Lyapunov–Schmidt chart of `x ↦ x³` at `0` is the identity. -/
theorem coe_lyapunovSchmidtChart_cube :
    ⇑(hasStrictFDerivAt_cube_zero.lyapunovSchmidtChart hasGeneralizedInverse_zero
      isTopCompl_ker_zero isTopCompl_top_range_zero) = id := by
  rw [coe_lyapunovSchmidtChart_of_eq_zero _ _ _ _ rfl]
  ext x
  rw [sub_zero, id_eq]

/-- The target chart of the normal form of `x ↦ x³` at `0` is the identity. -/
theorem normalFormTargetChart_cube_apply (z : ℝ) :
    hasStrictFDerivAt_cube_zero.normalFormTargetChart hasGeneralizedInverse_zero
      isTopCompl_ker_zero isTopCompl_top_range_zero isOpen_univ continuousOn_cube z = z := by
  rw [normalFormTargetChart_apply, (generalizedInverse_eq_zero_iff _ _ _).2 rfl, zero_apply,
    lyapunovSchmidtChart_symm_zero, sub_self, map_zero]
  ring

/-- The singular part of the normal form of `x ↦ x³` at `0` is `y ↦ y³` on the target of the
Lyapunov–Schmidt chart: the cube is its own normal form. -/
theorem normalFormSingular_cube_apply {y : ℝ}
    (hy : y ∈ (hasStrictFDerivAt_cube_zero.lyapunovSchmidtChart hasGeneralizedInverse_zero
      isTopCompl_ker_zero isTopCompl_top_range_zero).target) :
    hasStrictFDerivAt_cube_zero.normalFormSingular hasGeneralizedInverse_zero
      isTopCompl_ker_zero isTopCompl_top_range_zero y = y ^ 3 := by
  have h := (hasStrictFDerivAt_cube_zero.lyapunovSchmidtChart hasGeneralizedInverse_zero
      isTopCompl_ker_zero isTopCompl_top_range_zero).right_inv hy
  rw [coe_lyapunovSchmidtChart_cube, id_eq] at h
  have hC : (⊥ : Submodule ℝ ℝ).projectionL (0 : ℝ →L[ℝ] ℝ).ker isTopCompl_ker_zero.symm y = 0 :=
    (projectionL_apply_eq_zero_iff _).2 (by simp)
  rw [normalFormSingular_apply, hC, lyapunovSchmidtChart_symm_zero, h,
    (projectionL_eq_self_iff _ _).2 mem_top]
  ring

/-- Away from `0` the derivative `x ↦ 3a² x` of the cube is injective, so the abstract normal form
of the cube at `a ≠ 0` is linear: its singular part vanishes, for all complements. -/
theorem abstractNormalForm_cube_singular {n : WithTop ℕ∞} {a : ℝ} (ha : a ≠ 0)
    (hT : (toSpanSingleton ℝ (3 * a ^ 2)).HasGeneralizedInverse) {C Q : Submodule ℝ ℝ}
    (hC : (toSpanSingleton ℝ (3 * a ^ 2)).ker.IsTopCompl C)
    (hQ : Q.IsTopCompl (toSpanSingleton ℝ (3 * a ^ 2)).range) :
    ((hasStrictFDerivAt_cube a).abstractNormalForm hT hC hQ isOpen_univ (mem_univ a) (n := n)
      (contDiff_id.pow 3).contDiffOn).singular = 0 := by
  refine TauCeti.AbstractNormalForm.singular_eq_zero_of_ker_eq_bot _ ?_
  rw [abstractNormalForm_linear, LinearMap.ker_eq_bot']
  intro x hx
  rw [coe_coe, toSpanSingleton_apply, smul_eq_mul, mul_eq_zero] at hx
  exact hx.resolve_right (by positivity)

end TauCeti.NormalFormTheoremExample
