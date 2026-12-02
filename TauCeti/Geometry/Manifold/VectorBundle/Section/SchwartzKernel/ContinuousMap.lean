/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Geometry.Manifold.VectorBundle.Section.SchwartzKernel
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial.BundleTest
import TauCeti.MeasureTheory.Integral.ContinuousMap

/-!
# Schwartz kernels of operators into continuous functions

Let `M` be a compact boundaryless manifold with a finite measure `μ` on its Borel sets, `N` a
`σ`-compact boundaryless manifold, both with finite-dimensional models, and `G` a real Banach space.
A continuous linear map `A` from the scalar tests on `N` to the continuous maps `C(M, G)` pairs a
scalar test `φ` on `M` with each `A ψ` by integration against `μ`:

`(φ, ψ) ↦ ∫ x, φ x • A ψ x ∂μ`.

This pairing is continuous in each variable: in `φ` it is integration against the continuous map
`A ψ`, and in `ψ` it is integration of `A ψ` against `φ`, both continuous for the sup norm on a
compact manifold (`TauCeti.BundleTest.toContinuousMapCLM`,
`ContinuousLinearMap.continuousMapIntegralCLM`). So by the Schwartz kernel theorem on manifolds
(`LinearMap.existsUnique_schwartzKernel_tensor_of_continuous`) it has a unique kernel, a
continuous linear map `K` on the scalar tests on `M × N` with

`K (φ ⊗ ψ) = ∫ x, φ x • A ψ x ∂μ`

(`ContinuousLinearMap.schwartzKernelWith`, `ContinuousLinearMap.schwartzKernelWith_tensor`). This
is the distribution kernel of `A` relative to `μ`: formally `A ψ x = ∫ K(x, y) ψ(y) dy`.

If `A` is an integral operator with a continuous kernel, `A ψ x = ∫ y, ψ y • k (x, y) ∂ν` for a
continuous `k` on `M × N` and a finite measure `ν` on a compact `N`, then its Schwartz kernel is
integration against `k` for the product measure: `K Φ = ∫ p, Φ p • k p ∂(μ.prod ν)`
(`ContinuousLinearMap.schwartzKernelWith_eq_integral`). Both sides are continuous linear maps on
the scalar tests on `M × N`, and on tensor products they agree by Fubini's theorem.

## Main declarations

* `ContinuousLinearMap.schwartzKernelWith I μ A`: the Schwartz kernel of `A` relative to `μ`.
* `ContinuousLinearMap.schwartzKernelWith_tensor`: its value on `φ ⊗ ψ`.
* `ContinuousLinearMap.eq_schwartzKernelWith_iff`: its uniqueness.
* `ContinuousLinearMap.schwartzKernelWith_eq_integral`: the kernel of an integral operator with
  a continuous kernel is integration against that kernel.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 5.2.1 (the Schwartz kernel theorem) and §6.3 (distributions on
  manifolds).
-/

public noncomputable section

open MeasureTheory TauCeti TauCeti.BundleTest
open scoped ContDiff Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M]
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  (μ : Measure M) [IsFiniteMeasure μ]

namespace ContinuousLinearMap

/-- The pairing `∫ x, φ x • f x ∂μ` of a scalar test with a continuous map is integrable. -/
private theorem integrable_smul (φ : BundleTest I ℝ (Bundle.Trivial M ℝ)) (f : C(M, G)) :
    Integrable (fun x ↦ (φ x : ℝ) • f x) μ :=
  (((toContinuousMapCLM I M ℝ φ).continuous.smul f.continuous).congr fun x ↦ by
    simp).integrable_of_compactSpace

/-- The pairing `∫ x, φ x • f x ∂μ` is continuous in the scalar test `φ`. -/
private theorem continuous_integral_smul_left (f : C(M, G)) :
    Continuous fun φ : BundleTest I ℝ (Bundle.Trivial M ℝ) ↦ ∫ x, (φ x : ℝ) • f x ∂μ :=
  (((lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).continuousMapIntegralCLM (f.integrable μ)).comp
    (toContinuousMapCLM I M ℝ)).continuous.congr fun φ ↦ by simp

/-- The pairing `∫ x, φ x • f x ∂μ` is continuous in the continuous map `f`. -/
private theorem continuous_integral_smul_right (φ : BundleTest I ℝ (Bundle.Trivial M ℝ)) :
    Continuous fun f : C(M, G) ↦ ∫ x, (φ x : ℝ) • f x ∂μ :=
  ((lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).flip.continuousMapIntegralCLM
    ((toContinuousMapCLM I M ℝ φ).integrable μ)).continuous.congr fun f ↦ by simp

/-- The bilinear pairing `(φ, ψ) ↦ ∫ x, φ x • A ψ x ∂μ` of scalar tests on `M` and `N`. -/
private def pairing (A : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)) :
    BundleTest I ℝ (Bundle.Trivial M ℝ) →ₗ[ℝ] BundleTest J ℝ (Bundle.Trivial N ℝ) →ₗ[ℝ] G :=
  LinearMap.mk₂ ℝ (fun φ ψ ↦ ∫ x, (φ x : ℝ) • A ψ x ∂μ)
    (fun φ φ' ψ ↦ by
      simp only [BundleTest.add_apply, add_smul]
      exact integral_add (integrable_smul μ φ (A ψ)) (integrable_smul μ φ' (A ψ)))
    (fun c φ ψ ↦ by
      simp only [BundleTest.smul_apply, smul_eq_mul, mul_smul]
      exact integral_smul c _)
    (fun φ ψ ψ' ↦ by
      simp only [map_add, ContinuousMap.add_apply, smul_add]
      exact integral_add (integrable_smul μ φ (A ψ)) (integrable_smul μ φ (A ψ')))
    (fun c φ ψ ↦ by
      simp only [map_smul, ContinuousMap.smul_apply, smul_comm (φ _ : ℝ) c]
      exact integral_smul c _)

variable [T2Space M] [FiniteDimensional ℝ E'] [J.Boundaryless] [T2Space N] [SigmaCompactSpace N]
  [CompleteSpace G]

/-- **The Schwartz kernel of an operator into continuous functions.** A continuous linear map `A`
from the scalar tests on `N` to the continuous maps `C(M, G)` on a compact manifold `M` has a
unique kernel relative to a finite measure `μ` on `M`: a continuous linear map `K` on the scalar
tests on `M × N` with `K (φ ⊗ ψ) = ∫ x, φ x • A ψ x ∂μ` for all scalar tests `φ` on `M` and `ψ`
on `N`. -/
theorem existsUnique_schwartzKernelWith (A : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)) :
    ∃! K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →L[ℝ] G,
      ∀ (φ : BundleTest I ℝ (Bundle.Trivial M ℝ)) (ψ : BundleTest J ℝ (Bundle.Trivial N ℝ)),
        K (φ.tensor ψ) = ∫ x, (φ x : ℝ) • A ψ x ∂μ :=
  LinearMap.existsUnique_schwartzKernel_tensor_of_continuous (pairing μ A)
    (fun ψ ↦ continuous_integral_smul_left μ (A ψ))
    (fun φ ↦ (continuous_integral_smul_right μ φ).comp A.continuous)

variable (I) in
/-- The **Schwartz kernel** of a continuous linear map `A` from the scalar tests on `N` to the
continuous maps `C(M, G)`, relative to a finite measure `μ` on the compact manifold `M`: the unique
continuous linear map on the scalar tests on `M × N` taking the value `∫ x, φ x • A ψ x ∂μ` on
`φ ⊗ ψ` (`ContinuousLinearMap.schwartzKernelWith_tensor`). Formally it is the function `K` with
`A ψ x = ∫ K(x, y) ψ(y) dy`. The model `I` of `M` is explicit, since `A` does not determine it. -/
def schwartzKernelWith (A : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)) :
    BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →L[ℝ] G :=
  (existsUnique_schwartzKernelWith (I := I) μ A).exists.choose

variable {μ}

/-- The defining property of the Schwartz kernel: `K (φ ⊗ ψ) = ∫ x, φ x • A ψ x ∂μ`. -/
@[simp]
theorem schwartzKernelWith_tensor (A : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G))
    (φ : BundleTest I ℝ (Bundle.Trivial M ℝ)) (ψ : BundleTest J ℝ (Bundle.Trivial N ℝ)) :
    A.schwartzKernelWith I μ (φ.tensor ψ) = ∫ x, (φ x : ℝ) • A ψ x ∂μ :=
  (existsUnique_schwartzKernelWith μ A).exists.choose_spec φ ψ

/-- A continuous linear map on the scalar tests on `M × N` is the Schwartz kernel of `A` exactly
when it takes the value `∫ x, φ x • A ψ x ∂μ` on every `φ ⊗ ψ`. -/
theorem eq_schwartzKernelWith_iff {A : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)}
    {K : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ) →L[ℝ] G} :
    K = A.schwartzKernelWith I μ ↔ ∀ (φ : BundleTest I ℝ (Bundle.Trivial M ℝ))
      (ψ : BundleTest J ℝ (Bundle.Trivial N ℝ)), K (φ.tensor ψ) = ∫ x, (φ x : ℝ) • A ψ x ∂μ :=
  ⟨fun h ↦ h ▸ schwartzKernelWith_tensor A, fun h ↦
    (existsUnique_schwartzKernelWith μ A).unique h (schwartzKernelWith_tensor A)⟩

/-- The Schwartz kernel is additive in the operator. -/
theorem schwartzKernelWith_add (A B : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)) :
    (A + B).schwartzKernelWith I μ = A.schwartzKernelWith I μ + B.schwartzKernelWith I μ :=
  (eq_schwartzKernelWith_iff.2 fun φ ψ ↦ by
    simp only [_root_.add_apply, ContinuousMap.add_apply, smul_add,
      schwartzKernelWith_tensor]
    exact (integral_add (integrable_smul μ φ (A ψ)) (integrable_smul μ φ (B ψ))).symm).symm

/-- The Schwartz kernel of the zero operator is zero. -/
@[simp]
theorem schwartzKernelWith_zero :
    (0 : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)).schwartzKernelWith I μ = 0 :=
  (eq_schwartzKernelWith_iff.2 fun φ ψ ↦ by simp).symm

/-- The Schwartz kernel is homogeneous in the operator. -/
theorem schwartzKernelWith_smul (c : ℝ) (A : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)) :
    (c • A).schwartzKernelWith I μ = c • A.schwartzKernelWith I μ :=
  (eq_schwartzKernelWith_iff.2 fun φ ψ ↦ by
    simp only [_root_.smul_apply, ContinuousMap.smul_apply, schwartzKernelWith_tensor,
      smul_comm (φ _ : ℝ) c]
    exact (integral_smul c _).symm).symm

/-- **Integral operators.** If `A` is the integral operator `A ψ x = ∫ y, ψ y • k (x, y) ∂ν` with
a continuous kernel `k` on `M × N`, for a finite measure `ν` on a compact `N`, then its Schwartz
kernel is integration against `k` for the product measure: `K Φ = ∫ p, Φ p • k p ∂(μ.prod ν)`. -/
theorem schwartzKernelWith_eq_integral [CompactSpace N] [MeasurableSpace N]
    [OpensMeasurableSpace (M × N)] {ν : Measure N} [IsFiniteMeasure ν]
    {A : BundleTest J ℝ (Bundle.Trivial N ℝ) →L[ℝ] C(M, G)} {k : M × N → G} (hk : Continuous k)
    (hA : ∀ ψ x, A ψ x = ∫ y, (ψ y : ℝ) • k (x, y) ∂ν)
    (Φ : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) :
    A.schwartzKernelWith I μ Φ = ∫ p, (Φ p : ℝ) • k p ∂μ.prod ν := by
  let L := ((lsmul ℝ ℝ : ℝ →L[ℝ] G →L[ℝ] G).continuousMapIntegralCLM
    ((⟨k, hk⟩ : C(M × N, G)).integrable (μ.prod ν))).comp (toContinuousMapCLM (I.prod J) (M × N) ℝ)
  have hL (Φ : BundleTest (I.prod J) ℝ (Bundle.Trivial (M × N) ℝ)) :
      L Φ = ∫ p, (Φ p : ℝ) • k p ∂μ.prod ν := by
    simp [L]
  rw [← hL]
  refine congrFun (congrArg DFunLike.coe (eq_schwartzKernelWith_iff.2 fun φ ψ ↦ ?_).symm) Φ
  -- On `φ ⊗ ψ`, Fubini's theorem splits the integral over `M × N`.
  have hint : Integrable (fun p : M × N ↦ ((φ.tensor ψ) p : ℝ) • k p) (μ.prod ν) :=
    ((toContinuousMapCLM (I.prod J) (M × N) ℝ (φ.tensor ψ)).continuous.smul hk |>.congr
      fun p ↦ by simp).integrable_of_compactSpace
  rw [hL, integral_prod _ hint]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [tensor_apply, hA, mul_smul]
  exact integral_smul (φ x : ℝ) _

end ContinuousLinearMap
