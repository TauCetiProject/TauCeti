/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.NoZeroSumCovectors
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product
import TauCeti.Algebra.BigOperators.ZeroSum
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback

/-!
# The joint wave front condition on a manifold

Finitely many sets `Γ i` of covectors on a manifold `M` have **no covectors with zero sum**
(`TauCeti.BundleDistribution.NoZeroSumCovectors`) if at every point `x` the only way to write
`0 = ∑ i, ξ i`, with each `ξ i` either `0` or a covector of `Γ i` at `x`, is `ξ = 0`. Applied to
the wave front sets of distributional sections, possibly of different vector bundles, this is the
joint wave front condition for their product. For two distributional sections it is Hörmander's
condition (`TauCeti.BundleDistribution.noZeroSumCovectors_pair_iff`), and it passes to subfamilies
(`TauCeti.BundleDistribution.NoZeroSumCovectors.comp_injective`).

Reading covectors in a chart is linear and injective, so the chart readings of scalar
distributions with no covectors with zero sum have no covectors with zero sum either
(`TauCeti.BundleDistribution.NoZeroSumCovectors.chartReading`). This is the manifold version of
`Distribution.NoZeroSumCovectors`.

## Main declarations

* `TauCeti.BundleDistribution.NoZeroSumCovectors`: the joint wave front condition for a finite
  family of sets of covectors.
* `TauCeti.BundleDistribution.noZeroSumCovectors_pair_iff`: for two distributional sections it is
  Hörmander's condition.
* `TauCeti.BundleDistribution.NoZeroSumCovectors.chartReading`: the condition passes to chart
  readings of scalar distributions.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the condition for two distributions) and §8.2 after
  Theorem 8.2.4 (wave front sets on a manifold).
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap InnerProductSpace
open scoped Manifold ContDiff Distributions

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### The joint wave front condition -/

section Covectors

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {Γ Γ' : ι → Set (CotangentBundle I M)}

/-- The finitely many sets of covectors `Γ i` on `M` have **no covectors with zero sum** if at every
point `x` the only way to write `0 = ∑ i, ξ i`, with each `ξ i` either `0` or a covector of `Γ i`
at `x`, is `ξ = 0`. Applied to the wave front sets of distributional sections, possibly of different
bundles, this is the joint wave front condition for their product; for two distributional sections
it is Hörmander's condition (`TauCeti.BundleDistribution.noZeroSumCovectors_pair_iff`). This is the
manifold version of `Distribution.NoZeroSumCovectors`. -/
def NoZeroSumCovectors (Γ : ι → Set (CotangentBundle I M)) : Prop :=
  ∀ (x : M) (ξ : ι → TangentSpace I x →L[ℝ] ℝ),
    (∀ i, ξ i = 0 ∨ TotalSpace.mk x (ξ i) ∈ Γ i) → ∑ i, ξ i = 0 → ξ = 0

/-- Unfolding `TauCeti.BundleDistribution.NoZeroSumCovectors`. -/
theorem noZeroSumCovectors_iff : NoZeroSumCovectors Γ ↔
    ∀ (x : M) (ξ : ι → TangentSpace I x →L[ℝ] ℝ),
      (∀ i, ξ i = 0 ∨ TotalSpace.mk x (ξ i) ∈ Γ i) → ∑ i, ξ i = 0 → ξ = 0 :=
  Iff.rfl

/-- The joint condition persists when the sets of covectors shrink. -/
theorem NoZeroSumCovectors.mono (h : NoZeroSumCovectors Γ) (hΓ : ∀ i, Γ' i ⊆ Γ i) :
    NoZeroSumCovectors Γ' :=
  fun x ξ hξ ↦ h x ξ fun i ↦ (hξ i).imp_right fun hi ↦ hΓ i hi

/-- The joint condition passes to subfamilies, and does not depend on the order of the sets of
covectors. -/
theorem NoZeroSumCovectors.comp_injective (h : NoZeroSumCovectors Γ) {f : κ → ι}
    (hf : Function.Injective f) : NoZeroSumCovectors (Γ ∘ f) := fun x ↦
  forall_eq_zero_of_sum_eq_zero_comp (p := fun i ξ ↦ TotalSpace.mk x ξ ∈ Γ i) (h x) hf

end Covectors

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

section Condition

variable {ι : Type*} [Fintype ι] {Γ : ι → Set (CotangentBundle I M)}
variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W I]
  {𝕜' : Type} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NormedAlgebra 𝕜' ℂ] [IsScalarTower ℝ 𝕜' ℂ]
  {S : BundleDistribution I M F V 𝕜} {T : BundleDistribution I M F' W 𝕜'}

/-- For two distributional sections, of possibly different bundles, the joint condition on their
wave front sets is Hörmander's condition. -/
theorem noZeroSumCovectors_pair_iff :
    NoZeroSumCovectors ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T] ↔
      NoOppositeCovectors S T := by
  rw [noOppositeCovectors_iff]
  refine forall_congr' fun x ↦ (forall_eq_zero_of_sum_eq_zero_fin_two_iff
    (p := fun i ξ ↦ TotalSpace.mk x ξ ∈
      ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T] i)).trans <|
      forall_congr' fun ξ ↦
        ⟨fun h hS ↦ h (BundleTest.mem_waveFrontSet_iff.1 hS).1 hS, fun h _ hS ↦ h hS⟩

/-- Under the joint condition, two distributional sections whose wave front sets lie in two
different members of the family satisfy Hörmander's condition. -/
theorem NoZeroSumCovectors.noOppositeCovectors (h : NoZeroSumCovectors Γ) {i j : ι}
    (hij : i ≠ j) (hS : BundleTest.waveFrontSet I S ⊆ Γ i)
    (hT : BundleTest.waveFrontSet I T ⊆ Γ j) : NoOppositeCovectors S T := by
  refine noZeroSumCovectors_pair_iff.1 <| (h.comp_injective (f := ![i, j]) (by
    simp [Function.Injective, Fin.forall_fin_two, hij, hij.symm])).mono fun k ↦ ?_
  fin_cases k
  exacts [hS, hT]

end Condition

variable [I.Boundaryless]

/-- **The joint wave front condition in charts.** If the scalar distributions `S i` have no
covectors with zero sum, then neither do their readings in the preferred chart at any point. -/
theorem NoZeroSumCovectors.chartReading {ι : Type*} [Fintype ι]
    {S : ι → BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}
    (h : NoZeroSumCovectors fun i ↦ BundleTest.waveFrontSet I (S i)) (α : M) :
    Distribution.NoZeroSumCovectors fun i ↦ (S i).chartReading α := by
  refine Distribution.noZeroSumCovectors_iff.2 fun z η hη hsum ↦ ?_
  by_contra hne
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  -- Write `z = c y`, and read the frequencies `η j` as covectors at `y`.
  have hz : z ∈ (scalarDensityChart I α).target :=
    (Distribution.mem_waveFrontSet_iff.1 ((hη i).resolve_left hi)).1
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ (scalarDensityChart I α).source, scalarDensityChart I α y = z :=
    ⟨_, (scalarDensityChart I α).map_target hz, (scalarDensityChart I α).right_inv hz⟩
  let L : E →+ (TangentSpace I y →L[ℝ] ℝ) :=
    { toFun u := toDual ℝ E u ∘L mfderiv I 𝓘(ℝ, E) (scalarDensityChart I α) y
      -- `zero_comp` and `add_comp` do not apply, since the derivative takes values in the tangent
      -- space of the model rather than in `E`; both sides agree at every vector.
      map_zero' := by rw [map_zero]; rfl
      map_add' u v := by rw [map_add]; rfl }
  have hmem (j) (hj : η j ≠ 0) : TotalSpace.mk y (L (η j)) ∈ BundleTest.waveFrontSet I (S j) :=
    BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading hy ((hη j).resolve_left hj)
  have h0 := h y (fun j ↦ L (η j)) (fun j ↦ ?_) (by rw [← map_sum, hsum, map_zero])
  · exact (BundleTest.mem_waveFrontSet_iff.1 (hmem i hi)).1 (congrFun h0 i)
  · by_cases hj : η j = 0
    · exact Or.inl (by rw [hj, map_zero])
    · exact Or.inr (hmem j hj)

end TauCeti.BundleDistribution
