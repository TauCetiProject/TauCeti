/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.HilbertSchmidt
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.BesselPotential
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.InnerProduct.Integral
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.FormalAdjoint

/-!
# Integration by parts for a connection on Sobolev sections

Let `M` be a compact Riemannian manifold of dimension `n` without boundary, `W → M` a vector bundle
with a smooth fibre metric and `∇` a smooth metric connection on `W`. The connection and its formal
adjoint `∇*`, built with the Levi-Civita connection, map `H^(s + 1)` sections of `W` and of the
bundle `T*M ⊗ W` of `W`-valued one-forms to `H^s` sections
(`CovariantDerivative.sobolevCovariantDerivativeCLM`,
`CovariantDerivative.sobolevFormalAdjointCLM`). For `n < 2 s` the pointwise pairings of `H^s`
sections are `H^s` functions, where one-forms are paired by the Hilbert–Schmidt metric
`TauCeti.hilbertSchmidtRiemannianMetric`, and their integrals are defined
(`TauCeti.SquareChartPartition.sobolevIntegralL`). The integration by parts formula

`∫ ⟪∇*α, u⟫ dV = ∫ ⟪α, ∇u⟫ dV`

of smooth sections (`CovariantDerivative.IsMetricCompatible.integral_inner_formalAdjoint`) then
extends by density to `u ∈ H^(s + 1)(W)` and `α ∈ H^(s + 1)(T*M ⊗ W)`: `∇*` is the `L²` adjoint of
`∇` on these Sobolev spaces.

## Main results

* `CovariantDerivative.IsMetricCompatible.sobolevIntegralL_sobolevInnerL_sobolevFormalAdjointCLM`:
  `∫ ⟪∇*α, u⟫ dV = ∫ ⟪α, ∇u⟫ dV` for `u ∈ H^(s + 1)(W)` and `α ∈ H^(s + 1)(T*M ⊗ W)`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §8 (the formal adjoint of a connection).
-/

public section

noncomputable section

open Bundle MeasureTheory Module TauCeti TauCeti.SquareChartPartition
open scoped Manifold ContDiff RealInnerProductSpace

namespace CovariantDerivative.IsMetricCompatible

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [CompactSpace M] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {W : M → Type*} [TopologicalSpace (TotalSpace F W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace ℝ (W x)] [FiberBundle F W] [VectorBundle ℝ F W]
  [ContMDiffVectorBundle ∞ F W 𝓘(ℝ, E)] [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ F W]
  {cov : _root_.CovariantDerivative 𝓘(ℝ, E) F W} [ContMDiffCovariantDerivative cov ∞]
  {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
  {A : SquareChartPartition ι 𝓘(ℝ, E) (ℝ →L[ℝ] ℝ)
    fun x : M ↦ Trivial M ℝ x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {B : SquareChartPartition κ 𝓘(ℝ, E) (F →L[ℝ] ℝ)
    fun x : M ↦ W x →L[ℝ] DensityBundle 𝓘(ℝ, E) M x}
  {D : SquareChartPartition ν 𝓘(ℝ, E) ((E →L[ℝ] F) →L[ℝ] ℝ)
    fun x : M ↦ (TangentSpace 𝓘(ℝ, E) x →L[ℝ] W x) →L[ℝ] DensityBundle 𝓘(ℝ, E) M x} {s : ℝ}

local instance instIsContinuousRiemannianBundleTangentSpaceSobolevFormalAdjoint :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace 𝓘(ℝ, E) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := 𝓘(ℝ, E)) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace 𝓘(ℝ, E) x)

/-- **Integration by parts for a connection on Sobolev sections**: for a metric connection,
`∫ ⟪∇*α, u⟫ dV = ∫ ⟪α, ∇u⟫ dV` for `u ∈ H^(s + 1)(W)` and `α ∈ H^(s + 1)(T*M ⊗ W)`, where
`n < 2 s` and one-forms are paired by the Hilbert–Schmidt metric. -/
theorem sobolevIntegralL_sobolevInnerL_sobolevFormalAdjointCLM (hcov : cov.IsMetricCompatible)
    (hs : finrank ℝ E < 2 * s) (u : B.sobolevSpace (s + 1)) (α : D.sobolevSpace (s + 1)) :
    A.sobolevIntegralL s (A.sobolevInnerL B hs
        (cov.sobolevFormalAdjointCLM B D (leviCivitaConnection 𝓘(ℝ, E) M) le_rfl α)
        (B.inclusion (by linarith) u)) =
      A.sobolevIntegralL s (D.sobolevBilinOfFinrankLtTwoMulL D A
        (hilbertSchmidtRiemannianMetric 𝓘(ℝ, E) M ∞ F W).toBilinearSection hs
        (D.inclusion (by linarith) α) (cov.sobolevCovariantDerivativeCLM B D le_rfl u)) := by
  -- Both sides are continuous in `u` and `α`, and agree on smooth sections.
  borelize M
  set I := A.sobolevInnerL B hs
  set P := D.sobolevBilinOfFinrankLtTwoMulL D A
    (hilbertSchmidtRiemannianMetric 𝓘(ℝ, E) M ∞ F W).toBilinearSection hs
  set J : B.sobolevSpace (s + 1) →L[ℝ] B.sobolevSpace s := B.inclusion (by linarith)
  set J' : D.sobolevSpace (s + 1) →L[ℝ] D.sobolevSpace s := D.inclusion (by linarith)
  set L := cov.sobolevCovariantDerivativeCLM B D (t := s) le_rfl
  set L' := cov.sobolevFormalAdjointCLM B D (leviCivitaConnection 𝓘(ℝ, E) M) (t := s) le_rfl
  refine (B.denseRange_ofContMDiffSection (s + 1)).induction_on
    (p := fun u ↦ A.sobolevIntegralL s (I (L' α) (J u)) = A.sobolevIntegralL s (P (J' α) (L u))) u
    (isClosed_eq ((A.sobolevIntegralL s ∘L I (L' α)) ∘L J).continuous
      ((A.sobolevIntegralL s ∘L P (J' α)) ∘L L).continuous) fun σ ↦ ?_
  refine (D.denseRange_ofContMDiffSection (s + 1)).induction_on
    (p := fun α ↦ A.sobolevIntegralL s (I (L' α) (J (B.ofContMDiffSection (s + 1) σ))) =
      A.sobolevIntegralL s (P (J' α) (L (B.ofContMDiffSection (s + 1) σ)))) α
    (isClosed_eq ((A.sobolevIntegralL s ∘L I.flip _) ∘L L').continuous
      ((A.sobolevIntegralL s ∘L P.flip _) ∘L J').continuous) fun β ↦ ?_
  simp only [I, P, J, J', L, L', inclusion_ofContMDiffSection,
    sobolevCovariantDerivativeCLM_ofContMDiffSection, sobolevFormalAdjointCLM_ofContMDiffSection,
    sobolevInnerL_ofContMDiffSection, sobolevBilinOfFinrankLtTwoMulL_ofContMDiffSection,
    sobolevIntegralL_ofContMDiffSection, ContMDiffSection.clmApply_apply,
    ContMDiffRiemannianMetric.toBilinearSection_apply,
    ContMDiffRiemannianMetric.ofInnerProductSpace_inner, hilbertSchmidtRiemannianMetric_inner,
    smoothFormalAdjoint_apply, smoothCovariantDerivative_apply]
  exact hcov.integral_inner_formalAdjoint β.contMDiff σ.contMDiff isClosed_closure.isCompact

end CovariantDerivative.IsMetricCompatible
