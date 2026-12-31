/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.Associativity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product
import TauCeti.Algebra.BigOperators.ZeroSum
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback

/-!
# Associativity of the product of scalar distributions on a manifold

Let `S`, `T` and `U` be scalar distributions on a manifold `M` without boundary, with values in `ℝ`,
in `ℂ` or in a field between them. The product `S T` (`TauCeti.BundleDistribution.product`) is
defined when no covector of `WF(S)` is opposite to a covector of `WF(T)` at the same point. This
file proves that `(S T) U = S (T U)` (`TauCeti.BundleDistribution.product_assoc`) when `S`, `T` and
`U` have **no covectors with zero sum** (`TauCeti.BundleDistribution.NoZeroSumCovectors`): at every
point `x` the only way to write `ξ + η + ζ = 0`, with each of `ξ`, `η`, `ζ` either `0` or a covector
at `x` of the wave front set of `S`, `T`, `U`, is `ξ = η = ζ = 0`.

The condition is stated for finite families of sets of covectors, and applied to the wave front sets
of distributional sections, possibly of different vector bundles. For two distributional sections it
is Hörmander's condition (`TauCeti.BundleDistribution.noZeroSumCovectors_pair_iff`). For three
scalar distributions it implies that all the products in the associative law are defined, and
it is stronger than Hörmander's condition for each of these products, which does not suffice (see
`Distribution.product_assoc` for an example on the line).

The proof reads both sides in the preferred charts. Reading covectors in a chart is linear and
injective, so the readings of `S`, `T` and `U` have no covectors with zero sum either
(`TauCeti.BundleDistribution.NoZeroSumCovectors.chartReading`), and the Euclidean theorem
`Distribution.product_assoc` applies to them.

## Main declarations

* `TauCeti.BundleDistribution.NoZeroSumCovectors`: the joint wave front condition for a finite
  family of sets of covectors.
* `TauCeti.BundleDistribution.NoZeroSumCovectors.noOppositeCovectors_product_left`,
  `TauCeti.BundleDistribution.NoZeroSumCovectors.noOppositeCovectors_product_right`: under the joint
  condition for `S`, `T`, `U`, the products `(S T) U` and `S (T U)` are defined.
* `TauCeti.BundleDistribution.product_assoc`: associativity of the product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set) and §8.2
  after Theorem 8.2.4 (wave front sets on a manifold).
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap InnerProductSpace
  MeasureTheory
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
variable {F F' F'' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  [NormedAddCommGroup F''] [NormedSpace ℝ F''] [FiniteDimensional ℝ F'']
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W I]
  {X : M → Type*} [∀ x, AddCommGroup (X x)] [∀ x, Module ℝ (X x)] [∀ x, TopologicalSpace (X x)]
  [TopologicalSpace (TotalSpace F'' X)] [FiberBundle F'' X] [VectorBundle ℝ F'' X]
  [ContMDiffVectorBundle ∞ F'' X I]
  {𝕜' 𝕜'' : Type} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NormedAlgebra 𝕜' ℂ]
  [IsScalarTower ℝ 𝕜' ℂ] [NormedField 𝕜''] [NormedAlgebra ℝ 𝕜''] [NormedAlgebra 𝕜'' ℂ]
  [IsScalarTower ℝ 𝕜'' ℂ]
  {S : BundleDistribution I M F V 𝕜} {T : BundleDistribution I M F' W 𝕜'}
  {U : BundleDistribution I M F'' X 𝕜''}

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

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `S T` is defined. -/
theorem NoZeroSumCovectors.noOppositeCovectors_left
    (h : NoZeroSumCovectors
      ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T, BundleTest.waveFrontSet I U]) :
    NoOppositeCovectors S T :=
  h.noOppositeCovectors (i := 0) (j := 1) (by decide) subset_rfl subset_rfl

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `T U` is defined. -/
theorem NoZeroSumCovectors.noOppositeCovectors_right
    (h : NoZeroSumCovectors
      ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T, BundleTest.waveFrontSet I U]) :
    NoOppositeCovectors T U :=
  h.noOppositeCovectors (i := 1) (j := 2) (by decide) subset_rfl subset_rfl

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

variable [MeasurableSpace E] [BorelSpace E] {S T U : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `S T` can be multiplied
by `U`: the covectors of `WF(S T)` are sums of those of `WF(S)` and `WF(T)`. -/
theorem NoZeroSumCovectors.noOppositeCovectors_product_left
    (h : NoZeroSumCovectors
      ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T, BundleTest.waveFrontSet I U]) :
    NoOppositeCovectors
      (S.product T h.noOppositeCovectors_left) U := by
  refine noOppositeCovectors_iff.2 fun x ζ hζ hU ↦ ?_
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_product_subset _ hζ
  have h0 := h x ![ξ, η, -ζ] (fun i ↦ by
    fin_cases i
    exacts [hξ, hη, Or.inr hU]) (by
      simp [Fin.sum_univ_three, show ξ + η = ζ from hξη])
  exact (BundleTest.mem_waveFrontSet_iff.1 hU).1 (congrFun h0 2)

/-- If `S`, `T` and `U` have no covectors with zero sum, then `S` can be multiplied by the product
`T U`. -/
theorem NoZeroSumCovectors.noOppositeCovectors_product_right
    (h : NoZeroSumCovectors
      ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T, BundleTest.waveFrontSet I U]) :
    NoOppositeCovectors S
      (T.product U h.noOppositeCovectors_right) := by
  refine noOppositeCovectors_iff.2 fun x ζ hS hζ ↦ ?_
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_product_subset _ hζ
  have h0 := h x ![ζ, ξ, η] (fun i ↦ by
    fin_cases i
    exacts [Or.inr hS, hξ, hη]) (by
      simp [Fin.sum_univ_three, add_assoc, show ξ + η = -ζ from hξη])
  exact (BundleTest.mem_waveFrontSet_iff.1 hS).1 (congrFun h0 0)

/-- **The product of scalar distributions on a manifold is associative.** If at every point `x` the
only way to write `ξ + η + ζ = 0`, with each of `ξ`, `η`, `ζ` either `0` or a covector at `x` of the
wave front set of `S`, `T`, `U`, is `ξ = η = ζ = 0`, then `(S T) U = S (T U)`. -/
theorem product_assoc
    (h : NoZeroSumCovectors
      ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T, BundleTest.waveFrontSet I U]) :
    (S.product T h.noOppositeCovectors_left).product U
        h.noOppositeCovectors_product_left =
      S.product (T.product U h.noOppositeCovectors_right)
        h.noOppositeCovectors_product_right := by
  refine (eq_product_iff _).2 fun α ↦ ?_
  have hα : Distribution.NoZeroSumCovectors
      ![S.chartReading α, T.chartReading α, U.chartReading α] := by
    convert (h.mono (Γ' := fun i ↦ BundleTest.waveFrontSet I (![S, T, U] i)) fun i ↦ by
      fin_cases i <;> exact subset_rfl).chartReading α using 1
    ext i : 1
    fin_cases i <;> rfl
  set c : ℝ := (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ)⁻¹
  rw [chartReading_product]
  congr 1
  -- Both sides are `c` times the threefold product of the readings.
  have hc (P : 𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ)) :
      c • P = (c : ℂ) • P := (Complex.coe_smul c P).symm
  calc _ = ((c : ℂ) • (S.chartReading α).product (T.chartReading α) _).product (U.chartReading α)
          (fun x ↦ (hα.noOppositeCovectorsOn_product_left x).smul_left _) := by
        congr 1
        rw [chartReading_product, hc]
    _ = (S.chartReading α).product ((c : ℂ) • (T.chartReading α).product (U.chartReading α) _)
          (fun x ↦ (hα.noOppositeCovectorsOn_product_right x).smul_right _) := by
        rw [Distribution.product_smul_left hα.noOppositeCovectorsOn_product_left,
          Distribution.product_smul_right hα.noOppositeCovectorsOn_product_right,
          Distribution.product_assoc hα]
    _ = _ := by
        congr 1
        rw [chartReading_product, hc]

end TauCeti.BundleDistribution
