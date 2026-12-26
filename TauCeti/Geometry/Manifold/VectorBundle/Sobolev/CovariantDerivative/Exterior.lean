/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.DifferentialOperator
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.DifferentialOperator.Basic

/-!
# The exterior covariant derivative on Sobolev spaces

Let `∇` be a smooth connection on a real vector bundle `V` over a manifold `M`. Its exterior
covariant derivative `d_∇` of `V`-valued one-forms is a differential operator of order one
(`CovariantDerivative.smoothExteriorCovDeriv_mem_differentialOperators_one`), so it acts on Sobolev
spaces of distributional sections. This file defines that action,
`CovariantDerivative.sobolevExteriorCovDerivCLM`, a bounded operator from `H^s` to `H^t` for all
real orders with `t + 1 ≤ s`, and records how it interacts with smooth sections, distributional
sections and the inclusions of Sobolev spaces.

## Main definitions

* `CovariantDerivative.sobolevExteriorCovDerivCLM`: `d_∇ : H^s(T*M ⊗ V) → H^t(Λ² T*M ⊗ V)`.
-/

public section

noncomputable section

open Bundle TauCeti
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {κ ν : Type*} [Fintype κ] [Fintype ν]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (cov : _root_.CovariantDerivative 𝓘(ℝ, E) F V) [ContMDiffCovariantDerivative cov ∞]
  (B : SquareChartPartition κ 𝓘(ℝ, E) ((E →L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  (C : SquareChartPartition ν 𝓘(ℝ, E) ((E [⋀^Fin 2]→L[ℝ] F) →L[ℝ] ℝ)
    (fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] V x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x))
  {r s t : ℝ}

/-- **The exterior covariant derivative on Sobolev spaces.** The exterior covariant derivative
`d_∇` of `V`-valued one-forms, for a smooth connection `∇` on `V`, as a bounded operator
`H^s(T*M ⊗ V) → H^t(Λ² T*M ⊗ V)`, for real orders with `t + 1 ≤ s`. It agrees with
`CovariantDerivative.smoothExteriorCovDeriv` on smooth one-forms
(`CovariantDerivative.sobolevExteriorCovDerivCLM_ofContMDiffSection`). -/
def sobolevExteriorCovDerivCLM (h : t + 1 ≤ s) : B.sobolevSpace s →L[ℝ] C.sobolevSpace t :=
  B.sobolevDifferentialOperatorCLM C cov.smoothExteriorCovDeriv_mem_differentialOperators_one
    (by simpa using h)

/-- Unfolding `CovariantDerivative.sobolevExteriorCovDerivCLM` to the action of a differential
operator on Sobolev spaces. -/
theorem sobolevExteriorCovDerivCLM_def (h : t + 1 ≤ s) :
    cov.sobolevExteriorCovDerivCLM B C h = B.sobolevDifferentialOperatorCLM C
      cov.smoothExteriorCovDeriv_mem_differentialOperators_one (by simpa using h) :=
  (rfl)

/-- On smooth one-forms, the operator on Sobolev spaces is the exterior covariant derivative. -/
@[simp]
theorem sobolevExteriorCovDerivCLM_ofContMDiffSection (h : t + 1 ≤ s)
    (α : Cₛ^∞⟮𝓘(ℝ, E); E →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯) :
    cov.sobolevExteriorCovDerivCLM B C h (B.ofContMDiffSection s α) =
      C.ofContMDiffSection t (cov.smoothExteriorCovDeriv α) :=
  B.sobolevDifferentialOperatorCLM_ofContMDiffSection C _ _ α

/-- The exterior covariant derivative on Sobolev spaces is the restriction of its action on
distributional sections. -/
@[simp]
theorem toDistribution_sobolevExteriorCovDerivCLM (h : t + 1 ≤ s) (a : B.sobolevSpace s) :
    C.toDistribution t (cov.sobolevExteriorCovDerivCLM B C h a) =
      BundleDistribution.differentialOperatorCLM
        cov.smoothExteriorCovDeriv_mem_differentialOperators_one (B.toDistribution s a) :=
  B.toDistribution_sobolevDifferentialOperatorCLM C _ _ a

/-- Applying the exterior covariant derivative after lowering the order of the source. -/
@[simp]
theorem sobolevExteriorCovDerivCLM_inclusion (h : t + 1 ≤ r) (hrs : r ≤ s) (a : B.sobolevSpace s) :
    cov.sobolevExteriorCovDerivCLM B C h (B.inclusion hrs a) =
      cov.sobolevExteriorCovDerivCLM B C (h.trans hrs) a :=
  B.sobolevDifferentialOperatorCLM_inclusion C _ _ hrs a

/-- Lowering the order of the target after applying the exterior covariant derivative. -/
@[simp]
theorem inclusion_sobolevExteriorCovDerivCLM (h : t + 1 ≤ s) (hrt : r ≤ t) (a : B.sobolevSpace s) :
    C.inclusion hrt (cov.sobolevExteriorCovDerivCLM B C h a) =
      cov.sobolevExteriorCovDerivCLM B C ((add_le_add_left hrt 1).trans h) a :=
  B.inclusion_sobolevDifferentialOperatorCLM C _ _ hrt a

end CovariantDerivative
