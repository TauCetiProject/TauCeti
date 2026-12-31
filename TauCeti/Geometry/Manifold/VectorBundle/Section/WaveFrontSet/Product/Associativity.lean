/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.Associativity
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.NoZeroSumCovectors

/-!
# Associativity of the product of scalar distributions on a manifold

Let `S`, `T` and `U` be scalar distributions on a manifold `M` without boundary, with values in `ℝ`,
in `ℂ` or in a field between them. The product `S T` (`TauCeti.BundleDistribution.product`) is
defined when no covector of `WF(S)` is opposite to a covector of `WF(T)` at the same point. This
file proves that `(S T) U = S (T U)` (`TauCeti.BundleDistribution.product_assoc`) when `S`, `T` and
`U` have **no covectors with zero sum** (`TauCeti.BundleDistribution.NoZeroSumCovectors`): at every
point `x` the only way to write `ξ + η + ζ = 0`, with each of `ξ`, `η`, `ζ` either `0` or a covector
at `x` of the wave front set of `S`, `T`, `U`, is `ξ = η = ζ = 0`.

The condition, for finite families of sets of covectors, is defined in
`TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Product.NoZeroSumCovectors`. For three
distributional sections it implies that the products `S T` and `T U` are defined
(`TauCeti.BundleDistribution.NoZeroSumCovectors.noOppositeCovectors_left`, `_right`), and for three
scalar distributions that all the products in the associative law are defined. It is stronger than
Hörmander's condition for each of these products, which does not suffice (see
`Distribution.product_assoc` for an example on the line).

The proof reads both sides in the preferred charts. Reading covectors in a chart is linear and
injective, so the readings of `S`, `T` and `U` have no covectors with zero sum either
(`TauCeti.BundleDistribution.NoZeroSumCovectors.chartReading`), and the Euclidean theorem
`Distribution.product_assoc` applies to them.

## Main declarations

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

variable [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M]

/-! ### The products of three distributional sections -/

section Triple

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

end Triple

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E]
  {S T U : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `S T` can be multiplied
by `U`: the covectors of `WF(S T)` are sums of those of `WF(S)` and `WF(T)`. -/
theorem NoZeroSumCovectors.noOppositeCovectors_product_left
    (h : NoZeroSumCovectors
      ![BundleTest.waveFrontSet I S, BundleTest.waveFrontSet I T, BundleTest.waveFrontSet I U]) :
    NoOppositeCovectors
      (S.product T h.noOppositeCovectors_left) U := by
  refine noOppositeCovectors_iff.2 fun x ζ hζ hU ↦ ?_
  obtain ⟨ξ, hξ, η, hη, hξη⟩ := waveFrontSet_product_subset _ hζ
  have h0 := noZeroSumCovectors_iff.1 h x ![ξ, η, -ζ] (fun i ↦ by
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
  have h0 := noZeroSumCovectors_iff.1 h x ![ζ, ξ, η] (fun i ↦ by
    fin_cases i
    exacts [Or.inr hS, hξ, hη]) (by
      simp [Fin.sum_univ_three, add_assoc, show ξ + η = -ζ from hξη])
  exact (BundleTest.mem_waveFrontSet_iff.1 hS).1 (congrFun h0 0)

/-! ### Associativity -/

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
