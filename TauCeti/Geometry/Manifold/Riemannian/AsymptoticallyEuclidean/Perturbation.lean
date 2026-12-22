/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Geometry.Euclidean.Volume.Divergence
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Vanishing ADM flux of a linearized diffeomorphism

Under an asymptotic coordinate perturbation `F(x) = x + ξ(x)` of Euclidean space, the first-order
variation of the Euclidean metric `δ` is the symmetric derivative
`h_{ij}(x) = (Dξ(x) e_i)_j + (Dξ(x) e_j)_i` (equal to `∂_i ξ_j + ∂_j ξ_i` where `ξ` is
differentiable). This file shows that for any vector field `ξ : ℝⁿ → ℝⁿ` of class `C²` near the
coordinate sphere of radius `r`, the sphere integral of the ADM flux density of `h` vanishes
(`TauCeti.setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_transpose_eq_zero`), and
hence its normalized ADM flux vanishes
(`TauCeti.normalizedCoordinateFlux_fderiv_add_fderiv_transpose_eq_zero`).

Because `ξ` is only required to be `C²` near the sphere of radius `r`, no extension of `ξ` across
the interior ball is needed; this applies directly on exterior charts of asymptotically Euclidean
ends.

## The argument

Consider the tangential vector field `W(x) = ((Dξ(x))ᵀ - Dξ(x)) x`, written in coordinates as
`W_i(x) = ∑_j ((Dξ(x) e_i)_j - (Dξ(x) e_j)_i) x_j`. Since the matrix `(Dξ)ᵀ - Dξ` is
skew-symmetric, `W` is orthogonal to `x` everywhere. At points where `ξ` is `C²`, `W` is `C¹` and
by symmetry of mixed partial derivatives its divergence `tr (DW)` equals `‖x‖` times
`TauCeti.coordinateFluxIntegrand h`. Applying the vanishing sphere integral of the divergence of a
radially tangential `C¹` field
(`TauCeti.setIntegral_sphere_trace_fderiv_eq_zero_of_inner_sub_eq_zero`) to `W` on `sphere 0 r`
gives zero flux at radius `r`.

## Main results

* `TauCeti.setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_transpose_eq_zero`: the
  sphere integral of the ADM flux density of `(Dξ e_i)_j + (Dξ e_j)_i` vanishes when `ξ` is `C²`
  near the sphere.
* `TauCeti.normalizedCoordinateFlux_fderiv_add_fderiv_transpose_eq_zero`: the normalized ADM flux
  of `(Dξ e_i)_j + (Dξ e_j)_i` vanishes when `ξ` is `C²` near the sphere.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3–§4.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9.
-/

public section

noncomputable section

open Filter MeasureTheory Measure Metric Set
open scoped ContDiff InnerProductSpace Matrix Matrix.Norms.Elementwise

namespace TauCeti

variable {n : ℕ}

/-- The skew-symmetric derivative matrix `(Dξ)ᵀ - Dξ`, whose `(i, j)` entry is
`(Dξ(x) e_i)_j - (Dξ(x) e_j)_i`. -/
private def skewDerivative (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.of (derivMatrix ξ x))ᵀ - Matrix.of (derivMatrix ξ x)

/-- The tangential vector field `W(x) = ((Dξ(x))ᵀ - Dξ(x)) x` built from a vector field `ξ`: it is
orthogonal to `x` everywhere, and at points where `ξ` is `C²`, it is `C¹` and its divergence is
`‖x‖` times the ADM flux density of `(Dξ e_i)_j + (Dξ e_j)_i`. -/
private def antisymmFluxField (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (skewDerivative ξ x *ᵥ x.ofLp)

private lemma inner_antisymmFluxField_self
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪antisymmFluxField ξ x, x⟫_ℝ = 0 := by
  have hK : skewDerivative ξ x ∈ skewAdjoint (Matrix (Fin n) (Fin n) ℝ) := by
    rw [skewAdjoint.mem_iff, Matrix.star_eq_conjTranspose, skewDerivative]
    ext i j
    simp
  have h := skewAdjoint.mem_iff.mp
    (Matrix.star_dotProduct_mulVec_self_mem_skewAdjoint hK x.ofLp)
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, antisymmFluxField, WithLp.ofLp_toLp] at h ⊢
  linarith

private lemma contDiffAt_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) : ContDiffAt ℝ 1 (antisymmFluxField ξ) x := by
  have hD (k l : Fin n) :
      ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ ξ y (EuclideanSpace.single l 1) k) x :=
    (contDiffAt_piLp 2).1
      ((hξ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const) k
  have hS : ContDiffAt ℝ 1 (skewDerivative ξ) x := by
    refine contDiffAt_pi.2 fun i ↦ contDiffAt_pi.2 fun j ↦ ?_
    simpa only [skewDerivative, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
      derivMatrix_apply] using (hD j i).sub (hD i j)
  exact (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ)).contDiffAt.comp x <|
    (contDiff_fst.matrix_mulVec contDiff_snd).contDiffAt.comp x
      (hS.prodMk (PiLp.contDiff_ofLp (p := 2) (𝕜 := ℝ)).contDiffAt)

private lemma sum_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hS : ∀ i j, DifferentiableAt ℝ (fun y ↦ skewDerivative ξ y i j) x) :
    ∑ i, fderiv ℝ (fun y ↦ antisymmFluxField ξ y i) x (EuclideanSpace.single i 1) =
      ∑ j, x j * ∑ i, fderiv ℝ (fun y ↦ skewDerivative ξ y i j) x
        (EuclideanSpace.single i 1) := by
  have hM : Matrix.of (fun j i : Fin n ↦
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y j) x (EuclideanSpace.single i 1)) = 1 := by
    ext j i
    rw [Matrix.of_apply, (differentiableAt_fun_id (𝕜 := ℝ) (x := x)).fderiv_piLp_apply,
      fderiv_fun_id]
    simp [Matrix.one_apply]
  have htr : (skewDerivative ξ x).trace = 0 := by
    rw [skewDerivative, Matrix.trace_sub, Matrix.trace_transpose, sub_self]
  have hid (j : Fin n) : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) x := by
    rw [show (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp j) =
        PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) j from
      funext fun y ↦ (PiLp.proj_apply 2 (fun _ ↦ ℝ) j y).symm]
    exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ ↦ ℝ) j).differentiableAt
  simpa only [hM, Matrix.mul_one, htr, zero_add, antisymmFluxField, PiLp.toLp_apply] using
    Matrix.sum_fderiv_mulVec_eq_trace_add (skewDerivative ξ) (fun y ↦ y.ofLp)
      (fun i ↦ EuclideanSpace.single i 1) x hS hid

private lemma trace_fderiv_antisymmFluxField
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {x : EuclideanSpace ℝ (Fin n)}
    (hξ : ContDiffAt ℝ 2 ξ x) :
    LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ‖x‖ * coordinateFluxIntegrand
        (fun z i j ↦ fderiv ℝ ξ z (EuclideanSpace.single i 1) j +
          fderiv ℝ ξ z (EuclideanSpace.single j 1) i) x := by
  have hDv_cd (l : Fin n) :
      ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ ξ y (EuclideanSpace.single l 1)) x :=
    (hξ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hDv (l : Fin n) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ ξ y (EuclideanSpace.single l 1)) x :=
    (hDv_cd l).differentiableAt one_ne_zero
  have hD (k l : Fin n) :
      DifferentiableAt ℝ (fun y ↦ fderiv ℝ ξ y (EuclideanSpace.single l 1) k) x :=
    ((contDiffAt_piLp 2).1 (hDv_cd l) k).differentiableAt one_ne_zero
  have hS (i j : Fin n) : DifferentiableAt ℝ (fun y ↦ skewDerivative ξ y i j) x := by
    simpa only [skewDerivative, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
      derivMatrix_apply] using (hD j i).fun_sub (hD i j)
  rw [trace_fderiv_eq_sum_fderiv_apply_single
      ((contDiffAt_antisymmFluxField hξ).differentiableAt one_ne_zero),
    sum_fderiv_antisymmFluxField hS]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [coordinateFluxIntegrand_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_left_comm, mul_div_cancel₀ _ (norm_ne_zero_iff.2 hx), mul_comm]
  refine congrArg (· * _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  have hcomm : fderiv ℝ (fun y ↦ fderiv ℝ ξ y (EuclideanSpace.single i 1) i) x
        (EuclideanSpace.single j 1) =
      fderiv ℝ (fun y ↦ fderiv ℝ ξ y (EuclideanSpace.single j 1) i) x
        (EuclideanSpace.single i 1) := by
    rw [(hDv i).fderiv_piLp_apply, (hDv j).fderiv_piLp_apply,
      fderiv_fderiv_apply_comm hξ (by simp)]
  simp only [skewDerivative, Matrix.sub_apply, Matrix.transpose_apply, Matrix.of_apply,
    derivMatrix_apply, fderiv_fun_sub (hD j i) (hD i j), fderiv_fun_add (hD j i) (hD i j),
    fderiv_fun_add (hD i i) (hD i i), _root_.sub_apply, _root_.add_apply, hcomm]
  ring

/-- **Vanishing sphere integral of the ADM flux density of a linearized diffeomorphism.** For any
vector field `ξ` of class `C²` near the sphere of radius `r`, the integral over `sphere 0 r` of
the ADM flux density of `(Dξ e_i)_j + (Dξ e_j)_i` vanishes. -/
theorem setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_transpose_eq_zero
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hξ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 ξ x) :
    ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      coordinateFluxIntegrand
        (fun z i j ↦ fderiv ℝ ξ z (EuclideanSpace.single i 1) j +
          fderiv ℝ ξ z (EuclideanSpace.single j 1) i) x ∂μHE[n - 1] = 0 := by
  rcases le_or_gt r 0 with hr | hr
  · exact setIntegral_sphere_eq_zero_of_nonpos _ _ hr (by simp)
  have hzero : ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      LinearMap.trace ℝ _ (fderiv ℝ (antisymmFluxField ξ) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) ∂μHE[n - 1] = 0 := by
    simpa only [finrank_euclideanSpace_fin] using
      setIntegral_sphere_trace_fderiv_eq_zero_of_inner_sub_eq_zero
        (fun x hx ↦ contDiffAt_antisymmFluxField (hξ x hx))
        (Eventually.of_forall fun x ↦ by
          simpa only [sub_zero] using inner_antisymmFluxField_self ξ x)
  have hmul : r * ∫ x in sphere (0 : EuclideanSpace ℝ (Fin n)) r,
      coordinateFluxIntegrand
        (fun z i j ↦ fderiv ℝ ξ z (EuclideanSpace.single i 1) j +
          fderiv ℝ ξ z (EuclideanSpace.single j 1) i) x ∂μHE[n - 1] = 0 := by
    rw [← integral_const_mul]
    refine (setIntegral_congr_fun isClosed_sphere.measurableSet fun x hx ↦ ?_).trans hzero
    rw [trace_fderiv_antisymmFluxField (hξ x hx), mem_sphere_zero_iff_norm.1 hx]
  exact (mul_eq_zero.1 hmul).resolve_left hr.ne'

/-- **Vanishing ADM flux of a linearized diffeomorphism.** For any vector field `ξ` of class `C²`
near the sphere of radius `r`, the symmetric derivative `(Dξ e_i)_j + (Dξ e_j)_i` has zero
normalized ADM flux at radius `r`. -/
theorem normalizedCoordinateFlux_fderiv_add_fderiv_transpose_eq_zero
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hξ : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) r, ContDiffAt ℝ 2 ξ x) :
    normalizedCoordinateFlux
      (fun z i j ↦ fderiv ℝ ξ z (EuclideanSpace.single i 1) j +
        fderiv ℝ ξ z (EuclideanSpace.single j 1) i) r = 0 := by
  rw [normalizedCoordinateFlux_def,
    setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_transpose_eq_zero hξ, zero_div]

end TauCeti
