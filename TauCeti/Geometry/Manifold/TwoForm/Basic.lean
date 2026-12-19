/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Analysis.Normed.Module.Alternating.Bilinear

import TauCeti.LinearAlgebra.BilinearForm.Basic

/-!
# Smooth differential two-forms on manifolds

The generic smooth differential-form carrier already records the alternating map in each tangent
fibre. This module supplies the degree-two view used by the symplectic API: `SmoothTwoForm` is
the scalar degree-two specialization, and its bilinear, evaluation, and constant-form operations
are derived from `SmoothForm`.

The degree-two specialization supplies the bilinear view used by the symplectic modules while
retaining the generic form's alternating-map and smooth-section structure.

A two-form is nondegenerate at a point exactly when a bilinear form carried to it by a linear
isomorphism of the tangent space is nondegenerate
(`TauCeti.SmoothTwoForm.nondegenerate_bilinFormAt_iff_of_eval₂_eq`).
-/

public section

open Bundle
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A smooth real differential two-form is the generic smooth scalar form in degree two. -/
abbrev SmoothTwoForm (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] : Type _ :=
  SmoothForm I M ℝ 2

namespace SmoothTwoForm

variable {form form' : SmoothTwoForm I M}

/-- A continuous bilinear form defines a constant smooth two-form by antisymmetrization:
`const B` evaluates to `(B v w - B w v) / 2`; when `B` is alternating, this agrees with `B`. -/
def const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    SmoothTwoForm (modelWithCornersSelf ℝ V) V :=
  SmoothForm.const ((2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ V ℝ B)

/-- The degree-two constructor is the generic constant form in alternating-map coordinates. -/
theorem const_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) :
    const B = SmoothForm.const
      ((2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ V ℝ B) := by
  rfl

/-- The tangent-space evaluation of a constant smooth two-form. -/
theorem const_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v, B v v = 0) (x : V)
    (v w : TangentSpace (modelWithCornersSelf ℝ V) x) :
    SmoothBundleForm.eval₂
      (const B) x v w =
      B (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) := by
  rw [SmoothBundleForm.eval₂_apply]
  rw [const_eq, SmoothForm.const_apply]
  simp only [smul_apply]
  rw [ContinuousAlternatingMap.alternatizeBilinCLM_apply]
  have hAlt : LinearMap.IsAlt B.toBilinForm := fun z ↦ by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using hB z
  have hneg := LinearMap.IsAlt.neg hAlt
    (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w)
  have hneg' : -B (NormedSpace.fromTangentSpace x v) (NormedSpace.fromTangentSpace x w) =
      B (NormedSpace.fromTangentSpace x w) (NormedSpace.fromTangentSpace x v) := by
    simpa only [ContinuousLinearMap.toBilinForm_apply] using hneg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  rw [← hneg']
  ring

/-- The model-space evaluation of a constant smooth two-form. -/
theorem const_model_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hB : ∀ v, B v v = 0) (x v w : V) :
    SmoothBundleForm.eval₂
      (const B) x
      ((NormedSpace.fromTangentSpace x).symm v)
      ((NormedSpace.fromTangentSpace x).symm w) = B v w := by
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using
    (const_apply B hB x ((NormedSpace.fromTangentSpace x).symm v)
      ((NormedSpace.fromTangentSpace x).symm w))


/-- The bilinear expansion of a two-form on a pair of combinations of two tangent vectors: the
coefficient is the determinant `a d - b c` of the coefficient matrix. -/
theorem eval₂_smul_add_smul (form : SmoothTwoForm I M) (x : M) (v w : TangentSpace I x)
    (a b c d : ℝ) :
    SmoothBundleForm.eval₂ form x (a • v + b • w) (c • v + d • w) =
      (a * d - b * c) * SmoothBundleForm.eval₂ form x v w := by
  simpa only [SmoothForm.bilinFormAt_apply, smul_eq_mul] using
    (SmoothForm.isAlt_bilinFormAt form x).apply_smul_add_smul v w a b c d

/-- `SmoothTwoForm.eval₂_smul_add_smul` with coefficients the images of the coordinate
directions under an endomorphism `B` of `ℝ × ℝ`: the coefficient is `det B`. -/
theorem eval₂_smul_add_smul_det (form : SmoothTwoForm I M) (x : M) (B : (ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ)
    (v w : TangentSpace I x) :
    SmoothBundleForm.eval₂ form x ((B (1, 0)).1 • v + (B (1, 0)).2 • w)
        ((B (0, 1)).1 • v + (B (0, 1)).2 • w) =
      LinearMap.det B * SmoothBundleForm.eval₂ form x v w := by
  simpa only [SmoothForm.bilinFormAt_apply, smul_eq_mul] using
    (SmoothForm.isAlt_bilinFormAt form x).apply_smul_add_smul_det B v w

/-- If a linear isomorphism `e : T_x M ≃ V` carries a bilinear form `B` on `V` to `θ` at `x`,
`B (e v) (e w) = θ v w`, then `θ` is nondegenerate at `x` exactly when `B` is. -/
theorem nondegenerate_bilinFormAt_iff_of_eval₂_eq {V : Type*} [AddCommGroup V] [Module ℝ V]
    {θ : SmoothTwoForm I M} {x : M} {B : LinearMap.BilinForm ℝ V}
    (e : TangentSpace I x ≃ₗ[ℝ] V) (h : ∀ v w, B (e v) (e w) = θ.eval₂ x v w) :
    (θ.bilinFormAt x).Nondegenerate ↔ B.Nondegenerate := by
  have hB : LinearMap.BilinForm.congr e (θ.bilinFormAt x) = B := by
    ext a b
    obtain ⟨v, rfl⟩ := e.surjective a
    obtain ⟨w, rfl⟩ := e.surjective b
    rw [LinearMap.BilinForm.congr_apply, e.symm_apply_apply, e.symm_apply_apply,
      SmoothForm.bilinFormAt_apply, h]
  rw [← LinearMap.BilinForm.nondegenerate_congr_iff e, hB]

/-- A two-form whose null space at `x` contains a subspace `W` of the tangent space at `x` vanishes
at `x` as soon as one of its two arguments lies in `W`. -/
theorem apply_eq_zero_of_le_ker_bilinFormAt {σ : SmoothTwoForm I M} {x : M}
    {W : Submodule ℝ (TangentSpace I x)} (hW : W ≤ LinearMap.ker (σ.bilinFormAt x))
    (v : Fin 2 → TangentSpace I x) {j : Fin 2} (hj : v j ∈ W) :
    σ.val x v = 0 := by
  -- A vector of `W` is a null direction of `σ_x`, in either slot.
  have hnull (u w : TangentSpace I x) (hu : u ∈ W) :
      SmoothBundleForm.eval₂ σ x u w = 0 := by
    rw [← SmoothForm.bilinFormAt_apply, LinearMap.mem_ker.1 (hW hu), LinearMap.zero_apply]
  have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
  rw [hv, ← SmoothBundleForm.eval₂_apply]
  obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
  · exact hnull _ _ hj
  · rw [SmoothBundleForm.eval₂_swap, hnull _ _ hj, neg_zero]

end SmoothTwoForm

end TauCeti

end
