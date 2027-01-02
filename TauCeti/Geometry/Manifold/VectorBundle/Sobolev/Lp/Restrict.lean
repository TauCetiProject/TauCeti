/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Lp.Basic
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Restricting operators on distributional sections to the spaces `H^{s,p}`

Let `T` be a linear operator from the real functionals on the bundle tests of `V` to those of `V'`,
for instance the action of a differential or pseudodifferential operator on distributional
sections. Suppose that `T` is a transpose, `(T v) φ = v (τ φ)` for a map `τ` on bundle tests, and
that it maps `H^{s,p}` functionals to `H^{t,q}` functionals, with respect to square chart partitions
`A` of `V` and `B` of `V'`. Then `T` restricts to a bounded operator between the Bessel-potential
spaces of `A` and `B` (`TauCeti.SquareChartPartition.besselPotentialRestrictCLM`). Boundedness is
automatic, by the closed graph theorem: the value of the represented functional at a fixed bundle
test depends continuously on an element of either space.

## Main definitions

* `TauCeti.SquareChartPartition.besselPotentialRestrictCLM`: the restriction of `T`, as a bounded
  operator.

## Main results

* `TauCeti.SquareChartPartition.besselPotentialToDistribution_besselPotentialRestrictCLM`: the
  restriction represents `T v` when applied to the element representing `v`.
-/

public section

noncomputable section

open Bundle
open scoped Manifold ContDiff CompactConvergenceCLM ENNReal

namespace TauCeti.SquareChartPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {E' H' M' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M'] [T2Space M']
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V' : M' → Type*} [∀ x, TopologicalSpace (V' x)] [TopologicalSpace (TotalSpace F' V')]
  [∀ x, AddCommGroup (V' x)] [∀ x, Module ℝ (V' x)] [FiberBundle F' V'] [VectorBundle ℝ F' V']
  [ContMDiffVectorBundle ∞ F' V' I']
  (A : SquareChartPartition ι I F V) (B : SquareChartPartition κ I' F' V')
  {s t : ℝ} {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
  (T : (BundleTest I F V →L_c[ℝ] ℝ) →ₗ[ℝ] (BundleTest I' F' V' →L_c[ℝ] ℝ))

/-- The linear map underlying `TauCeti.SquareChartPartition.besselPotentialRestrictCLM`. -/
private def besselPotentialRestrictₗ
    (hT : ∀ v, A.MemBesselPotential s p v → B.MemBesselPotential t q (T v)) :
    A.besselPotentialSpace s p →ₗ[ℝ] B.besselPotentialSpace t q where
  toFun u := B.ofMemBesselPotential (hT _ (A.memBesselPotential_besselPotentialToDistribution u))
  map_add' u v := B.besselPotentialToDistribution_injective (by simp)
  map_smul' c u := B.besselPotentialToDistribution_injective (by simp)

/-- **Restriction of an operator to the spaces `H^{s,p}`.** Let `T` be a linear operator from the
functionals on the bundle tests of `V` to those of `V'` which is the transpose of some map `τ` on
bundle tests, `(T v) φ = v (τ φ)`. If `T` maps functionals which are `H^{s,p}` with respect to `A`
to functionals which are `H^{t,q}` with respect to `B`, then it restricts to a bounded operator
between the Bessel-potential spaces. -/
def besselPotentialRestrictCLM
    (hτ : ∃ τ : BundleTest I' F' V' → BundleTest I F V, ∀ v φ, T v φ = v (τ φ))
    (hT : ∀ v, A.MemBesselPotential s p v → B.MemBesselPotential t q (T v)) :
    A.besselPotentialSpace s p →L[ℝ] B.besselPotentialSpace t q where
  toLinearMap := A.besselPotentialRestrictₗ B T hT
  -- Evaluation at each bundle test is continuous on both spaces, so the graph is closed.
  cont := (A.besselPotentialRestrictₗ B T hT).continuous_of_injective_comp_eq
    (f := fun u ↦ ⇑(T (A.besselPotentialToDistribution s p u)))
    (g := fun v ↦ ⇑(B.besselPotentialToDistribution t q v))
    (continuous_pi fun φ ↦ by
      obtain ⟨τ, hτ⟩ := hτ
      simpa only [hτ] using A.continuous_besselPotentialToDistribution_apply s p (τ φ))
    (continuous_pi (B.continuous_besselPotentialToDistribution_apply t q))
    (DFunLike.coe_injective.comp B.besselPotentialToDistribution_injective)
    fun u ↦ congrArg DFunLike.coe (B.besselPotentialToDistribution_ofMemBesselPotential _)

/-- The restriction of `T` to the spaces `H^{s,p}` sends the element representing a functional to
the element representing its image under `T`. -/
@[simp]
theorem besselPotentialToDistribution_besselPotentialRestrictCLM
    (hτ : ∃ τ : BundleTest I' F' V' → BundleTest I F V, ∀ v φ, T v φ = v (τ φ))
    (hT : ∀ v, A.MemBesselPotential s p v → B.MemBesselPotential t q (T v))
    (u : A.besselPotentialSpace s p) :
    B.besselPotentialToDistribution t q (A.besselPotentialRestrictCLM B T hτ hT u) =
      T (A.besselPotentialToDistribution s p u) :=
  B.besselPotentialToDistribution_ofMemBesselPotential _

end TauCeti.SquareChartPartition
