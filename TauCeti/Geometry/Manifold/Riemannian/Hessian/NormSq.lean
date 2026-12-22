/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.CriticalHessian
import TauCeti.Geometry.Manifold.MFDeriv.Inner
import TauCeti.Analysis.InnerProductSpace.SquaredDistance
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Manifold.Riemannian.Hessian.ChainRule

/-!
# Hessians of squared norms

At an interior zero of a twice differentiable map from a finite-dimensional Riemannian manifold
into a real inner product space, the Hessian of its squared norm is twice the pullback inner
product.
This identifies the Hessian of squared Riemannian distance at the centre of a normal chart and
requires only a continuously differentiable metric on the source manifold.

On a finite-dimensional real inner product space with its flat metric, the Hessian of the squared
norm is twice the inner product at every point (`TauCeti.Manifold.hessian_norm_sq_model_space`,
in `TauCeti.Geometry.Manifold.Riemannian.Laplacian`), and that of the negated squared norm is `-2`
times it (`TauCeti.Manifold.hessian_neg_norm_sq_model_space`); likewise for the negated squared
distance to a point (`TauCeti.Manifold.hessian_neg_norm_sub_sq_model_space`). Away from a point
`c`, the Hessian of the distance `r = ‖· - c‖` is `(g - dr ⊗ dr) / r`
(`TauCeti.Manifold.hessian_norm_sub_model_space`), read off from `Hess r² = 2 g` and the chain
rule for `r²`.
-/

public section

open Bundle
open scoped ContDiff Manifold RealInnerProductSpace Gradient

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {p : M}

variable [FiniteDimensional ℝ E] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- At an interior zero of a smooth vector-valued map on a finite-dimensional Riemannian manifold,
the Hessian of its squared norm is twice the pullback of the target inner product by its
differential. -/
theorem hessian_norm_sq_comp_of_eq_zero
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {f : M → F} (hf : ContMDiffAt I 𝓘(ℝ, F) 2 f p) (hp : I.IsInteriorPoint p) (hzero : f p = 0)
    (v w : TangentSpace I p) :
    hessian I (fun q ↦ ‖f q‖ ^ 2) p v w =
      2 * inner ℝ (mvfderiv I f p v) (mvfderiv I f p w) := by
  have hcrit := mvfderiv_norm_sq_comp_eq_zero_of_eq_zero (hf.mdifferentiableAt (by norm_num)) hzero
  have hs : ContMDiffAt I 𝓘(ℝ) 2 (fun q ↦ ‖f q‖ ^ 2) p :=
    (contDiff_norm_sq ℝ).contDiffAt.contMDiffAt.comp p hf
  rw [hessian_eq_criticalHessian hs hp hcrit]
  have hchart := hf.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint hp
  have h := fderiv_fderiv_norm_sq_sub_comp_apply (a := (0 : F)) hchart v w
  simp only [sub_zero, Function.comp_apply, extChartAt_to_inv, hzero, inner_zero_left,
    add_zero] at h
  rw [criticalHessian_def, (hf.mdifferentiableAt (by norm_num)).mvfderiv,
    fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hp)]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    Function.id_comp]
  exact h

/-- On a finite-dimensional real inner product space with its flat metric, the Hessian of the
negated squared norm is `-2` times the inner product: `Hess (-‖·‖²) = -2g`. -/
@[simp]
theorem hessian_neg_norm_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (x : F) (v w : TangentSpace 𝓘(ℝ, F) x) :
    hessian 𝓘(ℝ, F) (fun y : F ↦ -‖y‖ ^ 2) x v w = -(2 * ⟪(v : F), (w : F)⟫) := by
  have h := hessian_const_sub 0
    ((contDiff_norm_sq ℝ).contMDiff.contMDiffAt (I := 𝓘(ℝ, F)) (n := 2) (x := x)) v w
  simp only [zero_sub] at h
  rw [h, hessian_norm_sq_model_space]
  rfl

/-- In the standard flat metric, the Hessian of the negated squared distance to `c` is `-2` times
the inner product. -/
@[simp]
theorem hessian_neg_norm_sub_sq_model_space {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (c x : F) (v w : TangentSpace 𝓘(ℝ, F) x) :
    hessian 𝓘(ℝ, F) (fun y : F ↦ -‖y - c‖ ^ (2 : ℕ)) x v w =
      -(2 * ⟪NormedSpace.fromTangentSpace x v, NormedSpace.fromTangentSpace x w⟫) := by
  have h := hessian_const_sub 0 (f := fun y : F ↦ ‖y - c‖ ^ (2 : ℕ))
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contMDiff.contMDiffAt
      (I := 𝓘(ℝ, F)) (n := 2) (x := x)) v w
  simp only [zero_sub] at h
  rw [h, hessian_norm_sub_sq_model_space]

/-- **The Hessian of the distance to `c`.** Away from `c`, in the flat metric,
`Hess ‖· - c‖ = (g - dr ⊗ dr) / r` for `r = ‖· - c‖`. -/
theorem hessian_norm_sub_model_space {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {c y : F} (hy : y ≠ c) (v w : TangentSpace 𝓘(ℝ, F) y) :
    hessian 𝓘(ℝ, F) (fun z : F ↦ ‖z - c‖) y v w =
      (⟪NormedSpace.fromTangentSpace y v, NormedSpace.fromTangentSpace y w⟫ -
          mvfderiv 𝓘(ℝ, F) (fun z : F ↦ ‖z - c‖) y v *
            mvfderiv 𝓘(ℝ, F) (fun z : F ↦ ‖z - c‖) y w) / ‖y - c‖ := by
  have hr : ‖y - c‖ ≠ 0 := norm_ne_zero_iff.2 (sub_ne_zero.2 hy)
  have h := hessian_sq (contMDiffAt_norm_sub_model_space hy (k := 2)) v w
  rw [hessian_norm_sub_sq_model_space] at h
  field_simp
  linarith

end TauCeti.Manifold
