/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.CoordinateDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.RoughLaplacian.DifferentialOperator
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Elliptic.Real.Cokernel
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.SmoothDensity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity

/-!
# The Hodge decomposition of the sections of a vector bundle

Let `∇` be a smooth metric connection on a Riemannian vector bundle `V` over a closed Riemannian
manifold. The rough Laplacian `∇*∇` is elliptic and formally self-adjoint, and its kernel is the
space of parallel sections. By the Fredholm alternative

`Γ(V) = ∇*∇ Γ(V) ⊕ ker ∇`.

This is the analogue in degree zero of the decomposition of one-forms in
`TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Exterior.Hodge`.

## Main results

* `CovariantDerivative.IsMetricCompatible.`
  `isCompl_range_smoothRoughLaplacian_ker_smoothCovariantDerivative`: the decomposition.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter III, §5 (elliptic operators on compact manifolds).
-/

public section

open Bundle TauCeti
open scoped ContDiff Manifold

namespace CovariantDerivative

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ (CoordinateSpace n)
    (fun x : M ↦ TangentSpace 𝓘(ℝ, CoordinateSpace n) x)]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, CoordinateSpace n)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, CoordinateSpace n) ∞ F V] [CompactSpace M]
  {cov : CovariantDerivative 𝓘(ℝ, CoordinateSpace n) F V} [ContMDiffCovariantDerivative cov ∞]

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty
  IsContMDiffRiemannianBundle.tangentOneOfInfty

local notation "I₀" => 𝓘(ℝ, CoordinateSpace n)

/-- **The smooth sections are the range of the rough Laplacian plus the parallel sections.** For a
smooth metric connection `∇` on a Riemannian vector bundle `V` over a closed Riemannian manifold,
`Γ(V) = ∇*∇ Γ(V) ⊕ ker ∇`. -/
theorem IsMetricCompatible.isCompl_range_smoothRoughLaplacian_ker_smoothCovariantDerivative
    (hcov : cov.IsMetricCompatible) :
    IsCompl (LinearMap.range (cov.smoothRoughLaplacian (leviCivitaConnection I₀ M)))
      (LinearMap.ker cov.smoothCovariantDerivative) := by
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h := (cov.isSectionLaplaceType_smoothRoughLaplacian
    (leviCivitaConnection I₀ M)).isSectionElliptic.isCompl_range_ker_of_isFormalAdjoint
      hasSmoothPositiveDensity_riemannianVolume _ hcov.isFormalAdjoint_smoothRoughLaplacian
  convert h using 1
  ext σ
  simp only [LinearMap.mem_ker, ContMDiffSection.ext_iff, smoothRoughLaplacian_apply,
    smoothCovariantDerivative_apply, ContMDiffSection.coe_zero, Pi.zero_apply]
  exact funext_iff.symm.trans
    ((hcov.roughLaplacian_eq_zero_iff_apply_eq_zero σ.contMDiff).symm.trans funext_iff)

end CovariantDerivative
