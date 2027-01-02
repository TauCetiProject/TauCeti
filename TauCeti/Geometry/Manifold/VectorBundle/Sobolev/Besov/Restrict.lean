/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Besov
import TauCeti.Analysis.Normed.Ring.PseudoUniformizer
import TauCeti.Topology.Algebra.OpenMapping.FSpace

/-!
# Restricting operators on distributional sections to the Besov spaces

Let `T` be a linear operator from the real functionals on the bundle tests of `V` to those of `V'`,
for instance the action of a pseudodifferential operator on distributional sections. Suppose that
`T` is a transpose, `(T v) ψ = v (τ ψ)` for a map `τ` on bundle tests, and that it maps
`B^s_{p,q}` functionals to `B^{s'}_{p',q'}` functionals, with respect to square chart partitions
`A` of `V` and `B` of `V'`. Then `T` restricts to a bounded operator between the Besov spaces of `A`
and `B` (`TauCeti.SquareChartPartition.besovRestrictCLM`). Boundedness is automatic, by the closed
graph theorem: the value of the represented functional at a fixed bundle test depends continuously
on an element of either space.

## Main definitions

* `TauCeti.SquareChartPartition.besovRestrictCLM`: the restriction of `T`, as a bounded operator.

## Main results

* `TauCeti.SquareChartPartition.besovToDistribution_besovRestrictCLM`,
  `TauCeti.SquareChartPartition.besovRestrictCLM_ofMemBesov`: the restriction represents `T v` when
  applied to the element representing `v`.

## References

* H. Triebel, *Theory of Function Spaces II*, Birkhäuser, 1992, Chapter 7 (function spaces on
  manifolds, defined through localization in charts).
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
  (φ : ContDiffBump (0 : E)) (φ' : ContDiffBump (0 : E')) {s s' : ℝ} {p q p' q' : ℝ≥0∞}
  [Fact (1 ≤ p)] [Fact (1 ≤ q)] [Fact (1 ≤ p')] [Fact (1 ≤ q')]
  (T : (BundleTest I F V →L_c[ℝ] ℝ) →ₗ[ℝ] (BundleTest I' F' V' →L_c[ℝ] ℝ))
  (τ : BundleTest I' F' V' → BundleTest I F V)

/-- The linear map underlying `TauCeti.SquareChartPartition.besovRestrictCLM`. -/
private def besovRestrictₗ (hT : ∀ v, A.MemBesov φ s p q v → B.MemBesov φ' s' p' q' (T v)) :
    A.besovSpace φ s p q →ₗ[ℝ] B.besovSpace φ' s' p' q' where
  toFun u := B.ofMemBesov φ' (hT _ (A.memBesov_besovToDistribution φ u))
  map_add' u v := B.besovToDistribution_injective φ' (by simp)
  map_smul' c u := B.besovToDistribution_injective φ' (by simp)

/-- **Restriction of an operator to the Besov spaces.** Let `T` be a linear operator from the
functionals on the bundle tests of `V` to those of `V'` which is the transpose of a map `τ` on
bundle tests, `(T v) ψ = v (τ ψ)`. If `T` maps functionals which are `B^s_{p,q}` with respect to `A`
to functionals which are `B^{s'}_{p',q'}` with respect to `B`, then it restricts to a bounded
operator between the Besov spaces. -/
def besovRestrictCLM (hτ : ∀ v ψ, T v ψ = v (τ ψ))
    (hT : ∀ v, A.MemBesov φ s p q v → B.MemBesov φ' s' p' q' (T v)) :
    A.besovSpace φ s p q →L[ℝ] B.besovSpace φ' s' p' q' where
  toLinearMap := A.besovRestrictₗ B φ φ' T hT
  -- Evaluation at each bundle test is continuous on both spaces, so the graph is closed.
  cont := (A.besovRestrictₗ B φ φ' T hT).continuous_of_injective_comp_eq
    (f := fun u ↦ ⇑(T (A.besovToDistribution φ s p q u)))
    (g := fun v ↦ ⇑(B.besovToDistribution φ' s' p' q' v))
    (continuous_pi fun ψ ↦ by
      simpa only [hτ] using A.continuous_besovToDistribution_apply φ s p q (τ ψ))
    (continuous_pi (B.continuous_besovToDistribution_apply φ' s' p' q'))
    (DFunLike.coe_injective.comp (B.besovToDistribution_injective φ'))
    fun _ ↦ congrArg DFunLike.coe (B.besovToDistribution_ofMemBesov φ' _)

/-- The restriction of `T` to the Besov spaces sends the element representing a functional to the
element representing its image under `T`. -/
@[simp]
theorem besovToDistribution_besovRestrictCLM (hτ : ∀ v ψ, T v ψ = v (τ ψ))
    (hT : ∀ v, A.MemBesov φ s p q v → B.MemBesov φ' s' p' q' (T v)) (u : A.besovSpace φ s p q) :
    B.besovToDistribution φ' s' p' q' (A.besovRestrictCLM B φ φ' T τ hτ hT u) =
      T (A.besovToDistribution φ s p q u) :=
  B.besovToDistribution_ofMemBesov φ' _

/-- The restriction of `T` to the Besov spaces sends the element of the Besov space of `A`
representing `v` to the element of the Besov space of `B` representing `T v`. -/
@[simp]
theorem besovRestrictCLM_ofMemBesov (hτ : ∀ v ψ, T v ψ = v (τ ψ))
    (hT : ∀ v, A.MemBesov φ s p q v → B.MemBesov φ' s' p' q' (T v))
    {v : BundleTest I F V →L_c[ℝ] ℝ} (hv : A.MemBesov φ s p q v) :
    A.besovRestrictCLM B φ φ' T τ hτ hT (A.ofMemBesov φ hv) = B.ofMemBesov φ' (hT _ hv) :=
  B.besovToDistribution_injective φ' (by simp)

end TauCeti.SquareChartPartition
