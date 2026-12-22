/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Infinity
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Basic
public import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Flux
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Tactic.NoncommRing
import TauCeti.Analysis.Calculus.ContDiff.SymbolClass.Matrix
import TauCeti.Analysis.Calculus.FDeriv.EuclideanMatrix
import TauCeti.Analysis.Calculus.FDeriv.Matrix
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.Analysis.Matrix.ContDiff
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Geometry.Euclidean.Volume.Divergence
import TauCeti.Geometry.Manifold.Riemannian.AsymptoticallyEuclidean.Decay
import TauCeti.LinearAlgebra.Matrix.DotProduct
import TauCeti.Topology.MetricSpace.Bounded

/-!
# The ADM flux under a change of coordinates close to the identity

Let `ψ(x) = x + ξ(x)` be a change of coordinates of Euclidean space whose displacement `ξ` is
`O₂(‖x‖ ^ σ)`. Changes of asymptotically Euclidean coordinates are of this form once their rigid
motion is removed (`TauCeti.exists_isSymbolAtInfinity_sub_of_pullback`). This file shows that,
for an asymptotically Euclidean end of order `t`, such a change does not affect the limit of the
normalized ADM flux, and so does not change the mass of the end, when `n + σ < t + 3` and
`n + 2 σ < 4`; for an end of order `t > (n - 2) / 2` this covers `σ = 1 - t + ε` with `ε > 0`
small.

## The linearized change

To first order, the change `ψ` alters the Euclidean metric `δ` by the symmetric derivative
`h_{ij}(x) = (Dξ(x) e_i)_j + (Dξ(x) e_j)_i` (equal to `∂_i ξ_j + ∂_j ξ_i` where `ξ` is
differentiable). For any vector field `ξ : ℝⁿ → ℝⁿ` of class `C²` near the coordinate sphere of
radius `r`, the sphere integral of the ADM flux density of `h` vanishes
(`TauCeti.setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_transpose_eq_zero`), and
hence its normalized ADM flux vanishes
(`TauCeti.normalizedCoordinateFlux_fderiv_add_fderiv_transpose_eq_zero`). Because `ξ` is only
required to be `C²` near the sphere of radius `r`, no extension of `ξ` across the interior ball is
needed; this applies directly on exterior charts of asymptotically Euclidean ends.

Consider the tangential vector field `W(x) = ((Dξ(x))ᵀ - Dξ(x)) x`, written in coordinates as
`W_i(x) = ∑_j ((Dξ(x) e_i)_j - (Dξ(x) e_j)_i) x_j`. Since the matrix `(Dξ)ᵀ - Dξ` is
skew-symmetric, `W` is orthogonal to `x` everywhere. At points where `ξ` is `C²`, `W` is `C¹` and
by symmetry of mixed partial derivatives its divergence `tr (DW)` equals `‖x‖` times
`TauCeti.coordinateFluxIntegrand h`. Applying the vanishing sphere integral of the divergence of a
radially tangential `C¹` field
(`TauCeti.setIntegral_sphere_trace_fderiv_eq_zero_of_inner_sub_eq_zero`) to `W` on `sphere 0 r`
gives zero flux at radius `r`.

## The full change

Let `g` be metric coefficients with `g - δ = O₂(‖x‖ ^ (-t))`, and write `J` for the matrix of
`Dξ`, which is `O₁(‖x‖ ^ (σ - 1))`. The coefficients pulled back along `ψ` are
`g' = (1 + J)ᵀ g(ψ x) (1 + J)`, and with `H = g - δ`,
`g' - g - (J + Jᵀ) = (H ∘ ψ - H) + Jᵀ (H ∘ ψ) + (H ∘ ψ) J + Jᵀ J + Jᵀ (H ∘ ψ) J`.
For `σ < 1`, the symbol calculus of `TauCeti.IsSymbolAtInfinity.comp_sub_self` makes `H ∘ ψ - H`
of order `σ - 1 - t`, so the right side is `O₁(‖x‖ ^ ν)` with `ν = max (σ - 1 - t) (2 σ - 2)`.
Its flux density is `O(‖x‖ ^ (ν - 1))`, which is `o(‖x‖ ^ (1 - n))` exactly when `n + σ < t + 3`
and `n + 2 σ < 4`, and then its flux through the sphere of radius `r` tends to `0`. The term
`J + Jᵀ` has zero flux, so the fluxes of `g'` and of `g` differ by a quantity tending to `0`
(`TauCeti.tendsto_normalizedCoordinateFlux_pullback_sub`). For an end of order `t > (n - 2) / 2`,
the conditions hold for `σ = 1 - t + ε` with `ε > 0` small, the order of the error in Lee–Parker's
rigidity of asymptotically Euclidean coordinates.

## Main results

* `TauCeti.setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_transpose_eq_zero`: the
  sphere integral of the ADM flux density of `(Dξ e_i)_j + (Dξ e_j)_i` vanishes when `ξ` is `C²`
  near the sphere.
* `TauCeti.normalizedCoordinateFlux_fderiv_add_fderiv_transpose_eq_zero`: the normalized ADM flux
  of `(Dξ e_i)_j + (Dξ e_j)_i` vanishes when `ξ` is `C²` near the sphere.
* `TauCeti.tendsto_normalizedCoordinateFlux_pullback_sub`: the normalized ADM fluxes of the
  coefficients pulled back along `ψ` and of `g` differ by a quantity tending to `0`.
* `TauCeti.tendsto_normalizedCoordinateFlux_pullback_iff`: one converges to `m` exactly when the
  other does.
* `IsAsymptoticallyEuclideanEnd.tendsto_normalizedCoordinateFlux_comp_iff_of_isSymbolAtInfinity_sub`
  (in namespace `TauCeti`): the reparametrization `φ ∘ ψ` of an end `φ` has the mass of `φ`.

## References

* R. Bartnik, *The mass of an asymptotically flat manifold*, Comm. Pure Appl. Math. 39 (1986),
  §3–§4.
* J. M. Lee, T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §9
  (Theorems 9.5 and 9.6).
-/

public section

noncomputable section

open Bornology Bundle Filter Manifold MeasureTheory Measure Metric Module Set
open scoped ContDiff InnerProductSpace Manifold Matrix Topology

namespace TauCeti

variable {n : ℕ}

section Linearized

open scoped Matrix.Norms.Elementwise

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

end Linearized

section Pullback

open scoped Matrix.Norms.Operator

variable {g : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ}
  {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

/-- The matrix of the derivative of the displacement `ψ - id` at `x`: its `(a, b)` entry is
`(D(ψ - id)(x) e_b)_a`. -/
private noncomputable def dispJac (ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (derivMatrix (fun y ↦ ψ y - y) x)

private theorem dispJac_apply (x : EuclideanSpace ℝ (Fin n)) (a b : Fin n) :
    dispJac ψ x a b = fderiv ℝ (fun y ↦ ψ y - y) x (EuclideanSpace.single b 1) a := by
  rw [dispJac, Matrix.of_apply, derivMatrix_apply]

private theorem pullback_apply_eq {x : EuclideanSpace ℝ (Fin n)}
    (hη : DifferentiableAt ℝ (fun y ↦ ψ y - y) x) (i j : Fin n) :
    ∑ k, ∑ l, fderiv ℝ ψ x (EuclideanSpace.single i 1) k * g (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l =
      ((1 + dispJac ψ x)ᵀ * Matrix.of (g (ψ x)) * (1 + dispJac ψ x) :
        Matrix (Fin n) (Fin n) ℝ) i j := by
  have hψx : HasFDerivAt ψ (fderiv ℝ (fun y ↦ ψ y - y) x + ContinuousLinearMap.id ℝ _) x :=
    (hη.hasFDerivAt.add (hasFDerivAt_id x)).congr_of_eventuallyEq (.of_forall fun y ↦ by simp)
  have hv (a b : Fin n) : fderiv ℝ ψ x (EuclideanSpace.single b 1) a =
      (1 + dispJac ψ x) a b := by
    rw [hψx.fderiv]
    simp [dispJac_apply, Matrix.one_apply, add_comm]
  simp only [hv, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Matrix.of_apply]
  rw [Finset.sum_comm]

/-- The derivative of the displacement `ψ - id` of a map with `ψ - id = O₂(‖x‖ ^ σ)` is
`O₁(‖x‖ ^ (σ - 1))`. -/
private theorem isSymbolAtInfinity_dispJac {σ : ℝ} (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - x) :
    IsSymbolAtInfinity 1 (σ - 1) (dispJac ψ) := by
  refine isSymbolAlong_matrix_iff.2 fun a b ↦ ?_
  have h := (hψ.fderiv (k := 1)).continuousLinearMap_comp
    ((EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single b 1)))
  simpa [dispJac_apply] using h

/-- **The remainder of a pulled-back metric.** If `g - δ = O₂(‖x‖ ^ (-t))` and
`ψ - id = O₂(‖x‖ ^ σ)` with `σ < 1`, then with `J` the matrix of `D(ψ - id)`, the pulled-back
coefficients `(1 + J)ᵀ g(ψ x) (1 + J)` differ from `g + J + Jᵀ` by `O₁(‖x‖ ^ ν)`, with
`ν = max (σ - 1 - t) (2 σ - 2)`. -/
private theorem isSymbolAtInfinity_pullback_remainder {t σ : ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - x) (hσ : σ < 1) :
    IsSymbolAtInfinity 1 (max (σ - 1 - t) (2 * σ - 2)) fun x ↦
      (1 + dispJac ψ x)ᵀ * Matrix.of (g (ψ x)) * (1 + dispJac ψ x) - Matrix.of (g x) -
        (dispJac ψ x + (dispJac ψ x)ᵀ) := by
  set H : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦ Matrix.of (g x) - 1
  have hH : IsSymbolAtInfinity 2 (-t) H := isSymbolAlong_matrix_iff.2 fun i j ↦
    (hg i j).congr (.of_forall fun x ↦ by simp [H])
  have hJ := isSymbolAtInfinity_dispJac hψ
  have hJt : IsSymbolAtInfinity 1 (σ - 1) fun x ↦ (dispJac ψ x)ᵀ :=
    isSymbolAlong_matrix_iff.2 fun a b ↦ by simpa using isSymbolAlong_matrix_iff.1 hJ b a
  have hψ1 : IsSymbolAtInfinity 1 σ fun x ↦ ψ x - x := hψ.of_le (by norm_num)
  -- `K = H ∘ ψ` is `O₁(‖x‖ ^ (-t))`, and `K - H` is `O₁(‖x‖ ^ (-t - 1 + σ))`.
  have hK : IsSymbolAtInfinity 1 (-t) fun x ↦ H (ψ x) := hH.comp_of_isSymbolAtInfinity_sub hσ hψ1
  have hKH : IsSymbolAtInfinity 1 (-t - 1 + σ) fun x ↦ H (ψ x) - H x := hH.comp_sub_self hσ hψ1
  -- `(1 + J)ᵀ (1 + K) (1 + J) - (1 + H) - (J + Jᵀ) = (K - H) + Jᵀ K + K J + Jᵀ J + Jᵀ K J`.
  have hm {a : ℝ} {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
      (hf : IsSymbolAtInfinity 1 a f) (ha : a ≤ max (σ - 1 - t) (2 * σ - 2)) :
      IsSymbolAtInfinity 1 (max (σ - 1 - t) (2 * σ - 2)) f :=
    hf.mono ha
  refine IsSymbolAtInfinity.congr (((((hm hKH (le_max_of_le_left (by linarith))).add
    (hm (hJt.mul hK) (le_max_of_le_left (by linarith)))).add
    (hm (hK.mul hJ) (le_max_of_le_left (by linarith)))).add
    (hm (hJt.mul hJ) (le_max_of_le_right (by linarith)))).add
    (hm ((hJt.mul hK).mul hJ) (le_max_of_le_left (by linarith)))) (.of_forall fun x ↦ ?_)
  have hg₁ : Matrix.of (g (ψ x)) = 1 + H (ψ x) := by simp [H]
  have hg₀ : Matrix.of (g x) = 1 + H x := by simp [H]
  simp only [hg₁, hg₀, Matrix.transpose_add, Matrix.transpose_one]
  noncomm_ring

/-- The symmetric derivative `(D(ψ - id) eᵢ)ⱼ + (D(ψ - id) eⱼ)ᵢ` of a displacement
`ψ - id = O₂(‖x‖ ^ σ)` is `O₁(‖x‖ ^ (σ - 1))`. -/
private theorem isSymbolAtInfinity_fderiv_add_fderiv_transpose {σ : ℝ}
    (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - x) (i j : Fin n) :
    IsSymbolAtInfinity 1 (σ - 1) fun z ↦
      fderiv ℝ (fun y ↦ ψ y - y) z (EuclideanSpace.single i 1) j +
        fderiv ℝ (fun y ↦ ψ y - y) z (EuclideanSpace.single j 1) i := by
  have hJ := isSymbolAtInfinity_dispJac hψ
  exact IsSymbolAtInfinity.congr ((isSymbolAlong_matrix_iff.1 hJ j i).add
    (isSymbolAlong_matrix_iff.1 hJ i j)) (.of_forall fun y ↦ by simp [dispJac_apply])

/-- **The flux density of a pulled-back metric.** If `g - δ = O₂(‖x‖ ^ (-t))` and
`ψ - id = O₂(‖x‖ ^ σ)` with `σ < 1`, then the flux density of the pulled-back coefficients
`Σₖₗ (Dψ eᵢ)ₖ gₖₗ(ψ x) (Dψ eⱼ)ₗ` differs from those of `g` and of the symmetric derivative of
`ψ - id` by `O(‖x‖ ^ (ν - 1))`, with `ν = max (σ - 1 - t) (2 σ - 2)`. -/
private theorem isBigO_coordinateFluxIntegrand_pullback_sub {t σ : ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - x) (hσ : σ < 1) :
    (fun x ↦ coordinateFluxIntegrand (fun x i j ↦ ∑ k, ∑ l,
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k * g (ψ x) k l *
          fderiv ℝ ψ x (EuclideanSpace.single j 1) l) x - coordinateFluxIntegrand g x -
      coordinateFluxIntegrand (fun z i j ↦
        fderiv ℝ (fun y ↦ ψ y - y) z (EuclideanSpace.single i 1) j +
          fderiv ℝ (fun y ↦ ψ y - y) z (EuclideanSpace.single j 1) i) x) =O[cobounded _]
      fun x ↦ ‖x‖ ^ (max (σ - 1 - t) (2 * σ - 2) - 1) := by
  set S : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun z i j ↦
    fderiv ℝ (fun y ↦ ψ y - y) z (EuclideanSpace.single i 1) j +
      fderiv ℝ (fun y ↦ ψ y - y) z (EuclideanSpace.single j 1) i
  set D : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ := fun x ↦
    (1 + dispJac ψ x)ᵀ * Matrix.of (g (ψ x)) * (1 + dispJac ψ x) - Matrix.of (g x) -
      (dispJac ψ x + (dispJac ψ x)ᵀ)
  have hD : IsSymbolAtInfinity 1 _ D := isSymbolAtInfinity_pullback_remainder hg hψ hσ
  -- Near infinity, the pulled-back coefficients are `g + S + D`, all differentiable.
  have hev : ∀ᶠ x in cobounded _, (fun x i j ↦ ∑ k, ∑ l,
      fderiv ℝ ψ x (EuclideanSpace.single i 1) k * g (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l) =ᶠ[𝓝 x] g + S + fun z i j ↦ D z i j := by
    filter_upwards [Metric.eventually_cobounded_eventually_nhds.2
      (hψ.eventually_differentiableAt (by norm_num))] with x hx
    filter_upwards [hx] with z hz
    funext i j
    rw [pullback_apply_eq hz]
    simp only [D, S, Pi.add_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.transpose_apply,
      Matrix.of_apply, dispJac_apply]
    ring
  have hgd : ∀ᶠ x in cobounded _, ∀ i j, DifferentiableAt ℝ (fun y ↦ g y i j) x :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      ((hg i j).eventually_differentiableAt (by norm_num)).mono fun x hx ↦ by
        simpa using hx.add_const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  have hSd : ∀ᶠ x in cobounded _, ∀ i j, DifferentiableAt ℝ (fun y ↦ S y i j) x :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      (isSymbolAtInfinity_fderiv_add_fderiv_transpose hψ i j).eventually_differentiableAt le_rfl
  have hDd : ∀ᶠ x in cobounded _, ∀ i j, DifferentiableAt ℝ (fun y ↦ D y i j) x :=
    eventually_all.2 fun i ↦ eventually_all.2 fun j ↦
      IsSymbolAtInfinity.eventually_differentiableAt (isSymbolAlong_matrix_iff.1 hD i j) le_rfl
  -- So the difference of flux densities is the flux density of `D`.
  refine (isBigO_coordinateFluxIntegrand fun i j ↦ (IsSymbolAtInfinity.fderiv (k := 0)
    (isSymbolAlong_matrix_iff.1 hD i j)).isBigO).congr' ?_ EventuallyEq.rfl
  filter_upwards [hev, hgd, hSd, hDd] with x hx hgx hSx hDx
  rw [coordinateFluxIntegrand_congr_of_eventuallyEq hx,
    coordinateFluxIntegrand_add (g := g + S) (h := fun z i j ↦ D z i j)
      (fun i j ↦ (hgx i j).add (hSx i j)) hDx,
    coordinateFluxIntegrand_add hgx hSx]
  ring

/-- **The flux under a change of coordinates close to the identity.** Let `g` be metric
coefficients with `g - δ = O₂(‖x‖ ^ (-t))`, and let `ψ` be a change of coordinates with
`ψ - id = O₂(‖x‖ ^ σ)`, where `n + σ < t + 3` and `n + 2 σ < 4`. Then the normalized ADM fluxes
of the pulled-back coefficients `Σₖₗ (Dψ eᵢ)ₖ gₖₗ(ψ x) (Dψ eⱼ)ₗ` and of `g` at radius `r` differ
by a quantity tending to `0` as `r → ∞`. -/
theorem tendsto_normalizedCoordinateFlux_pullback_sub {t σ : ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - x) (hσt : (n : ℝ) + σ < t + 3)
    (hσ : (n : ℝ) + 2 * σ < 4) :
    Tendsto (fun r ↦ normalizedCoordinateFlux (fun x i j ↦ ∑ k, ∑ l,
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k * g (ψ x) k l *
          fderiv ℝ ψ x (EuclideanSpace.single j 1) l) r - normalizedCoordinateFlux g r)
      atTop (𝓝 0) := by
  -- In dimension at most one both fluxes vanish.
  rcases le_or_gt n 1 with hn | hn
  · simp [normalizedCoordinateFlux_eq_zero_of_le_one hn]
  set g' : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun x i j ↦ ∑ k, ∑ l,
    fderiv ℝ ψ x (EuclideanSpace.single i 1) k * g (ψ x) k l *
      fderiv ℝ ψ x (EuclideanSpace.single j 1) l
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n - 1 + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hν : max (σ - 1 - t) (2 * σ - 2) - 1 < -((n - 1 : ℕ) : ℝ) := by
    have : max (σ - 1 - t) (2 * σ - 2) < 2 - n := max_lt (by linarith) (by linarith)
    rw [Nat.cast_sub (by omega), Nat.cast_one]
    linarith
  -- The difference `Φ` of the flux densities of the pulled-back coefficients, of `g`, and of the
  -- symmetric derivative of `ψ - id` has sphere integrals tending to `0`.
  have hΦ := isBigO_coordinateFluxIntegrand_pullback_sub hg hψ (by linarith)
  have hlim := tendsto_setIntegral_sphere_of_isLittleO hE
    (hΦ.trans_isLittleO (isLittleO_norm_rpow_norm_rpow_cobounded hν))
  -- The flux densities are integrable on large spheres.
  have hint {h : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ} {p : ℝ}
      (hh : coordinateFluxIntegrand h =O[cobounded _] fun x ↦ ‖x‖ ^ p) :=
    eventually_integrableOn_sphere_of_isBigO_rpow hE
      (measurable_coordinateFluxIntegrand h).aestronglyMeasurable hh
  have hFg := isBigO_coordinateFluxIntegrand fun i j ↦ ((hg i j).fderiv_of_sub (k := 1)).isBigO
  have hFS := isBigO_coordinateFluxIntegrand fun i j ↦
    ((isSymbolAtInfinity_fderiv_add_fderiv_transpose hψ i j).fderiv (k := 0)).isBigO
  have hΦi := eventually_integrableOn_sphere_of_isBigO_rpow hE
    (((measurable_coordinateFluxIntegrand _).sub (measurable_coordinateFluxIntegrand g)).sub
      (measurable_coordinateFluxIntegrand _)).aestronglyMeasurable hΦ
  -- `ψ - id` is `C²` on large spheres, where its symmetric derivative has zero flux.
  obtain ⟨R, -, hR⟩ := hasBasis_cobounded_norm.eventually_iff.1 hψ.eventually_contDiffAt
  have hc := hlim.div_const (2 * ((n : ℝ) - 1) * roundSphereVolume (n - 1))
  rw [zero_div] at hc
  refine hc.congr' ?_
  filter_upwards [hint hFg, hint hFS, hΦi, eventually_ge_atTop R] with r hig hiS hiΦ hRr
  have hS0 := setIntegral_sphere_coordinateFluxIntegrand_fderiv_add_fderiv_transpose_eq_zero
    (ξ := fun y ↦ ψ y - y) (r := r) fun x hx ↦ by
      simpa using hR (show R ≤ ‖x‖ by rw [mem_sphere_zero_iff_norm.1 hx]; exact hRr)
  have hig' : IntegrableOn (coordinateFluxIntegrand g') (sphere 0 r) μHE[n - 1] :=
    ((hiΦ.add hig).add hiS).congr_fun (fun x _ ↦ by simp only [Pi.add_apply, Pi.sub_apply]; ring)
      isClosed_sphere.measurableSet
  rw [normalizedCoordinateFlux_def, normalizedCoordinateFlux_def, ← sub_div,
    integral_sub (f := fun x ↦ coordinateFluxIntegrand g' x - coordinateFluxIntegrand g x)
      (hig'.sub hig) hiS, integral_sub hig' hig, hS0, sub_zero]

/-- **The mass under a change of coordinates close to the identity.** Let `g` be metric
coefficients with `g - δ = O₂(‖x‖ ^ (-t))`, and let `ψ` be a change of coordinates with
`ψ - id = O₂(‖x‖ ^ σ)`, where `n + σ < t + 3` and `n + 2 σ < 4`. Then the normalized ADM flux of
the pulled-back coefficients `Σₖₗ (Dψ eᵢ)ₖ gₖₗ(ψ x) (Dψ eⱼ)ₗ` converges to `m` exactly when that
of `g` does. -/
theorem tendsto_normalizedCoordinateFlux_pullback_iff {t σ : ℝ}
    (hg : ∀ i j, IsSymbolAtInfinity 2 (-t) fun x ↦ g x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - x) (hσt : (n : ℝ) + σ < t + 3)
    (hσ : (n : ℝ) + 2 * σ < 4) {m : ℝ} :
    Tendsto (normalizedCoordinateFlux fun x i j ↦ ∑ k, ∑ l,
        fderiv ℝ ψ x (EuclideanSpace.single i 1) k * g (ψ x) k l *
          fderiv ℝ ψ x (EuclideanSpace.single j 1) l) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux g) atTop (𝓝 m) := by
  have h := tendsto_normalizedCoordinateFlux_pullback_sub hg hψ hσt hσ
  exact ⟨fun h' ↦ by simpa using h'.sub h, fun h' ↦ by simpa using h'.add h⟩

end Pullback

namespace IsAsymptoticallyEuclideanEnd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  {t R : ℝ} {φ : EuclideanSpace ℝ (Fin n) → M}

/-- **The mass of an end under a change of coordinates close to the identity.** Let `φ` be an
asymptotically Euclidean end of order `t`, and let `ψ` be a change of coordinates with
`ψ - id = O₂(‖x‖ ^ σ)`, where `n + σ < t + 3` and `n + 2 σ < 4`. Then the normalized ADM flux of
the reparametrization `φ ∘ ψ` converges to `m` exactly when that of `φ` does. For `t > (n - 2) / 2`
this applies to `σ = 1 - t + ε` for all small `ε > 0`, the error left by a change of asymptotically
Euclidean coordinates once its rigid motion is removed. -/
theorem tendsto_normalizedCoordinateFlux_comp_iff_of_isSymbolAtInfinity_sub
    (h : IsAsymptoticallyEuclideanEnd I t R φ)
    {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hψ : IsSymbolAtInfinity 2 σ fun x ↦ ψ x - x) (hσt : (n : ℝ) + σ < t + 3)
    (hσ : (n : ℝ) + 2 * σ < 4) {m : ℝ} :
    Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I (φ ∘ ψ))) atTop (𝓝 m) ↔
      Tendsto (normalizedCoordinateFlux (pullbackMetricCoeff I φ)) atTop (𝓝 m) := by
  -- In dimension at most one both fluxes vanish.
  rcases le_or_gt n 1 with hn | hn
  · refine tendsto_congr fun r ↦ ?_
    exact (normalizedCoordinateFlux_eq_zero_of_le_one hn _ r).trans
      (normalizedCoordinateFlux_eq_zero_of_le_one hn _ r).symm
  have hσ1 : σ < 1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  -- Far out, `ψ x` lies in the exterior of the ball of `φ` and `ψ` is differentiable at `x`, so the
  -- coefficients of `φ ∘ ψ` are the coefficients of `φ` pulled back along `ψ`.
  have hlim : Tendsto ψ (cobounded _) (cobounded _) :=
    tendsto_cobounded_of_isLittleO_sub (isLittleO_norm_of_isBigO_norm_rpow hσ1 hψ.isBigO)
  have hev : ∀ᶠ x in cobounded _, pullbackMetricCoeff I (φ ∘ ψ) x = fun i j ↦ ∑ k, ∑ l,
      fderiv ℝ ψ x (EuclideanSpace.single i 1) k * pullbackMetricCoeff I φ (ψ x) k l *
        fderiv ℝ ψ x (EuclideanSpace.single j 1) l := by
    filter_upwards [hlim.eventually (isBounded_def.1 (isBounded_closedBall (x := 0) (r := R))),
      hψ.eventually_differentiableAt (by norm_num)] with x hx hd
    ext i j
    exact pullbackMetricCoeff_comp_of_differentiableAt (h.mdifferentiableAt hx)
      (by simpa using hd.add differentiableAt_id) i j
  obtain ⟨R', -, hR'⟩ := hasBasis_cobounded_norm.eventually_iff.1 hev
  rw [tendsto_congr' (normalizedCoordinateFlux_eventuallyEq_of_eqOn (R := R')
    fun x (hx : R' < ‖x‖) ↦ hR' hx.le)]
  exact tendsto_normalizedCoordinateFlux_pullback_iff
    (fun i j ↦ h.isSymbolAtInfinity_pullbackMetricCoeff_sub_one i j) hψ hσt hσ

end IsAsymptoticallyEuclideanEnd

end TauCeti
