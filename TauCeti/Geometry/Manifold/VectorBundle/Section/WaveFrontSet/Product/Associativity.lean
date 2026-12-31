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

The condition is stated for finite families of distributional sections of a vector bundle. For two
of them it is Hörmander's condition (`TauCeti.BundleDistribution.noZeroSumCovectors_pair_iff`). For
three scalar distributions it implies that all the products in the associative law are defined, and
it is stronger than Hörmander's condition for each of these products, which does not suffice (see
`Distribution.product_assoc` for an example on the line).

The proof reads both sides in the preferred charts. Reading covectors in a chart is linear and
injective, so the readings of `S`, `T` and `U` have no covectors with zero sum either
(`TauCeti.BundleDistribution.NoZeroSumCovectors.chartReading`), and the Euclidean theorem
`Distribution.product_assoc` applies to them.

## Main declarations

* `TauCeti.BundleDistribution.NoZeroSumCovectors`: the joint wave front condition for a finite
  family.
* `TauCeti.BundleDistribution.NoZeroSumCovectors.product_left`,
  `TauCeti.BundleDistribution.NoZeroSumCovectors.product_right`: under the joint condition for `S`,
  `T`, `U`, the products `(S T) U` and `S (T U)` are defined.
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

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### The joint wave front condition -/

section Condition

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {ι κ : Type*} [Fintype ι] [Fintype κ] {S : ι → BundleDistribution I M F V 𝕜}

/-- The finitely many distributional sections `S i` have **no covectors with zero sum** if at every
point `x` the only way to write `0 = ∑ i, ξ i`, with each `ξ i` either `0` or a covector of the wave
front set of `S i` at `x`, is `ξ = 0`. For two distributional sections this is Hörmander's condition
(`TauCeti.BundleDistribution.noZeroSumCovectors_pair_iff`). This is the manifold version of
`Distribution.NoZeroSumCovectors`. -/
def NoZeroSumCovectors (S : ι → BundleDistribution I M F V 𝕜) : Prop :=
  ∀ (x : M) (ξ : ι → TangentSpace I x →L[ℝ] ℝ),
    (∀ i, ξ i = 0 ∨ TotalSpace.mk x (ξ i) ∈ BundleTest.waveFrontSet I (S i)) →
      ∑ i, ξ i = 0 → ξ = 0

/-- Unfolding `TauCeti.BundleDistribution.NoZeroSumCovectors`. -/
theorem noZeroSumCovectors_iff : NoZeroSumCovectors S ↔
    ∀ (x : M) (ξ : ι → TangentSpace I x →L[ℝ] ℝ),
      (∀ i, ξ i = 0 ∨ TotalSpace.mk x (ξ i) ∈ BundleTest.waveFrontSet I (S i)) →
        ∑ i, ξ i = 0 → ξ = 0 :=
  Iff.rfl

/-- The joint wave front condition passes to subfamilies, and does not depend on the order of the
distributional sections. -/
theorem NoZeroSumCovectors.comp_injective (h : NoZeroSumCovectors S) {f : κ → ι}
    (hf : Function.Injective f) : NoZeroSumCovectors (S ∘ f) := fun x ↦
  forall_eq_zero_of_sum_eq_zero_comp
    (p := fun i ξ ↦ TotalSpace.mk x ξ ∈ BundleTest.waveFrontSet I (S i)) (h x) hf

/-- For two distributional sections the joint condition is Hörmander's condition. -/
theorem noZeroSumCovectors_pair_iff {S T : BundleDistribution I M F V 𝕜} :
    NoZeroSumCovectors ![S, T] ↔ NoOppositeCovectors S T := by
  rw [noOppositeCovectors_iff]
  refine forall_congr' fun x ↦ (forall_eq_zero_of_sum_eq_zero_fin_two_iff
    (p := fun i ξ ↦ TotalSpace.mk x ξ ∈ BundleTest.waveFrontSet I (![S, T] i))).trans <|
      forall_congr' fun ξ ↦
        ⟨fun h hS ↦ h (BundleTest.mem_waveFrontSet_iff.1 hS).1 hS, fun h _ hS ↦ h hS⟩

/-- Under the joint condition any two of the distributional sections satisfy Hörmander's
condition. -/
theorem NoZeroSumCovectors.noOppositeCovectors (h : NoZeroSumCovectors S) {i j : ι}
    (hij : i ≠ j) : NoOppositeCovectors (S i) (S j) := by
  refine noZeroSumCovectors_pair_iff.1 ?_
  convert h.comp_injective (f := ![i, j]) (by
    simp [Function.Injective, Fin.forall_fin_two, hij, hij.symm]) using 1
  ext k : 1
  fin_cases k <;> rfl

end Condition

section Triple

variable {S T U : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `S T` is defined. -/
theorem NoZeroSumCovectors.noOppositeCovectors_left (h : NoZeroSumCovectors ![S, T, U]) :
    NoOppositeCovectors S T :=
  h.noOppositeCovectors (i := 0) (j := 1) (by decide)

/-- If `S`, `T` and `U` have no covectors with zero sum, then the product `T U` is defined. -/
theorem NoZeroSumCovectors.noOppositeCovectors_right (h : NoZeroSumCovectors ![S, T, U]) :
    NoOppositeCovectors T U :=
  h.noOppositeCovectors (i := 1) (j := 2) (by decide)

end Triple

variable [I.Boundaryless]

/-- **The joint wave front condition in charts.** If the scalar distributions `S i` have no
covectors with zero sum, then neither do their readings in the preferred chart at any point. -/
theorem NoZeroSumCovectors.chartReading {ι : Type*} [Fintype ι]
    {S : ι → BundleDistribution I M ℝ (Trivial M ℝ) 𝕜} (h : NoZeroSumCovectors S) (α : M) :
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
theorem NoZeroSumCovectors.product_left (h : NoZeroSumCovectors ![S, T, U]) :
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
theorem NoZeroSumCovectors.product_right (h : NoZeroSumCovectors ![S, T, U]) :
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
theorem product_assoc (h : NoZeroSumCovectors ![S, T, U]) :
    (S.product T h.noOppositeCovectors_left).product U
        h.product_left =
      S.product (T.product U h.noOppositeCovectors_right)
        h.product_right := by
  refine (eq_product_iff _).2 fun α ↦ ?_
  have hα : Distribution.NoZeroSumCovectors
      ![S.chartReading α, T.chartReading α, U.chartReading α] := by
    convert h.chartReading α using 1
    ext i : 1
    fin_cases i <;> rfl
  set c : ℝ := (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ)⁻¹
  rw [chartReading_product]
  congr 1
  -- Both sides are `c` times the threefold product of the readings.
  have hc (P : 𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ)) :
      c • P = (c : ℂ) • P := (Complex.coe_smul c P).symm
  calc _ = ((c : ℂ) • (S.chartReading α).product (T.chartReading α) _).product (U.chartReading α)
          (fun x ↦ (hα.product_left x).smul_left _) := by
        congr 1
        rw [chartReading_product, hc]
    _ = (S.chartReading α).product ((c : ℂ) • (T.chartReading α).product (U.chartReading α) _)
          (fun x ↦ (hα.product_right x).smul_right _) := by
        rw [Distribution.product_smul_left hα.product_left,
          Distribution.product_smul_right hα.product_right, Distribution.product_assoc hα]
    _ = _ := by
        congr 1
        rw [chartReading_product, hc]

end TauCeti.BundleDistribution
