/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.IntegralInner
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic

/-!
# The `H^{s,p}` pairing on `L²` pairings with smooth sections

Let `V → M` be a smooth real vector bundle with a smooth fibre metric over a compact manifold `M`,
`μ` a measure on `M`, finite on compact sets, and `A` a square chart partition of `V`. Through `μ`
and the fibre metric a smooth section `f` of `V` is the functional `φ ↦ ∫ ⟪f, φ⟫ dμ` on the tests
of `V` (`TauCeti.BundleTest.integralInnerL`). On an element of `H^{s,p}(A)` representing this
functional, the pairing with a smooth section `v`
(`TauCeti.SquareChartPartition.besselPotentialPairing`) is the `L²` pairing `∫ ⟪f, v⟫ dμ`
(`TauCeti.SquareChartPartition.besselPotentialPairing_of_eq_integralInnerL`).
-/

public section

open Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal RealInnerProductSpace

namespace TauCeti.SquareChartPartition

variable {ι : Type*} [Fintype ι]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]
  [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [IsLocallyFiniteMeasure μ]
  (A : SquareChartPartition ι I F V) {s : ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- On the element of `H^{s,p}(A)` representing the `L²` pairing with a smooth section `f`, the
pairing with a smooth section `v` is `∫ ⟪f, v⟫ dμ`. -/
theorem besselPotentialPairing_of_eq_integralInnerL {f : Cₛ^∞⟮I; F, V⟯}
    {u : A.besselPotentialSpace s p}
    (hu : A.besselPotentialToDistribution s p u = BundleTest.integralInnerL μ f)
    (v : Cₛ^∞⟮I; F, V⟯) :
    A.besselPotentialPairing s p v u = ∫ x, ⟪f x, v x⟫ ∂μ := by
  simp [hu, BundleTest.integralInnerL_apply]

end TauCeti.SquareChartPartition
