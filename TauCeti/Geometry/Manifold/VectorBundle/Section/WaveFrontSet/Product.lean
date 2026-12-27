/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Submersion
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Distribution.ChartFamily
public import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet
import TauCeti.Analysis.Distribution.OfFun
import TauCeti.Geometry.Manifold.MFDeriv.ModelChart
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.ComplexValued
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.OfSection
import TauCeti.Geometry.Manifold.VectorBundle.Section.WaveFrontSet.Pullback
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Products of scalar distributions on a manifold

Let `M` be a manifold without boundary modelled on a finite-dimensional real inner product space
`E`, and let `S` and `T` be scalar distributions on `M` with values in `ℝ` or in `ℂ`, or more
generally in a field `𝕜` between them
(`TauCeti.BundleDistribution I M ℝ (Bundle.Trivial M ℝ) 𝕜`). Suppose that **no covector of the
wave front set of `S` is opposite to a covector of the wave front set of `T` at the same point**:
if `(x, ξ) ∈ WF(S)` then `(x, -ξ) ∉ WF(T)`. Then `S` and `T` have a product `S T`, a scalar
distribution on `M` (`TauCeti.BundleDistribution.product`). This is Hörmander's product of
distributions on a manifold (Hörmander I, Theorem 8.2.10 and §8.2 after Theorem 8.2.4).

The wave front set of a real distribution is symmetric under `ξ ↦ -ξ`, so when one of the factors
is real the condition says that the two wave front sets are disjoint
(`TauCeti.BundleDistribution.noOppositeCovectors_iff_disjoint`). For complex-valued factors it does
not: two distributions whose wave front sets are the same half-line of covectors at a point, such
as the boundary value `(x + i0)⁻¹` on the line and itself, can be multiplied.

The product is defined chart by chart. Scalar distributions are compatible families of chart
distributions (`TauCeti.BundleDistribution.ofChartReadings`), whose readings
(`TauCeti.BundleDistribution.chartReading`) transform like functions under the chart transitions.
The reading of `S T` in the preferred chart `c_α` at `α` is the Euclidean product
`S_α T_α` (`Distribution.product`) of the readings of `S` and `T`, divided by a constant `c_E`
(`TauCeti.BundleDistribution.chartReading_product`). The readings pair with functions through the
Haar measure `μ_E` of the basis `Module.finBasis ℝ E`
(`TauCeti.BundleDistribution.chartReading_ofSection`), while the Euclidean product extends the
product of functions for the volume of `E` (`Distribution.ofFun_product`). With
`μ_E = c_E • volume`, the reading of a function `f` is `c_E` times the function `f` read in the
chart, and the factor `c_E⁻¹` makes the product extend multiplication by smooth functions
(`TauCeti.BundleDistribution.algebraMap_postcomp_ofSection_product`, with
`TauCeti.BundleDistribution.ofSection_product` for the real case). Three facts make these a
compatible family of distributions with values in `𝕜`.

* The wave front condition on the manifold gives the Euclidean one for the readings
  (`TauCeti.BundleDistribution.noOppositeCovectorsOn_chartReading`): a covector `(c_α y, η)` of the
  wave front set of the reading of `S` is the reading of the covector `η ∘ D c_α(y)` of the wave
  front set of `S`, and reading covectors is linear.
* The Euclidean product is local (`Distribution.restrictCLM_product`) and does not depend on the
  coordinates (`Distribution.compCLMOfOpenPartialHomeomorph_product`), so on the overlap of two
  charts, with transition `κ`, `S_β T_β = (κ^* S_α) (κ^* T_α) = κ^* (S_α T_α)`.
* For `𝕜 = ℝ` the readings are real, and the product of real distributions is real
  (`Distribution.mapCLM_conj_product`); for `𝕜 = ℂ` there is nothing to check.

The product is bilinear and commutative, and its wave front set obeys Hörmander's pointwise bound

`WF(S T) ⊆ {(x, ξ + η) | ξ ∈ Σ_x(S) ∪ {0}, η ∈ Σ_x(T) ∪ {0}}`,

where `Σ_x(S)` is the set of covectors `ξ` at `x` with `(x, ξ) ∈ WF(S)`
(`TauCeti.BundleDistribution.waveFrontSet_product_subset`). It is read in the preferred chart at
`x` from the Euclidean bound `Distribution.waveFrontSet_product_subset`, since reading covectors at
`x` in a chart is a linear injection. In particular `S T` is smooth wherever `S` and `T` are
(`TauCeti.BundleDistribution.singularSupport_product_subset`).

The product extends multiplication by smooth functions. A smooth function `f` has empty wave
front set, also when it is read with values in `𝕜`, so it has no opposite covectors with any `T`
(`TauCeti.BundleDistribution.noOppositeCovectors_ofSection_left`,
`TauCeti.BundleDistribution.noOppositeCovectors_algebraMap_postcomp_ofSection_left`), and its
product with `T` is the multiple `f T : s ↦ T (f s)` (`TauCeti.BundleTest.smulLeftDualCLM`) of `T`
(`TauCeti.BundleDistribution.algebraMap_postcomp_ofSection_product` for values in `𝕜`, and
`TauCeti.BundleDistribution.ofSection_product` for the real case). In the chart at `α` the reading
of `f T` is `f ∘ c_α⁻¹` times the reading of `T`
(`TauCeti.BundleDistribution.chartReading_smulLeftDualCLM`), which is the Euclidean product of the
function `f ∘ c_α⁻¹` with the reading of `T`.

## Main declarations

* `TauCeti.BundleDistribution.NoOppositeCovectors`: Hörmander's condition on `S` and `T`, stated
  for distributional sections of any two bundles, stable under swapping the factors, under
  shrinking the wave front sets and under sums and scalar multiples of either factor.
* `TauCeti.BundleDistribution.noOppositeCovectors_iff_disjoint`: for a real factor the condition
  is disjointness of the wave front sets.
* `TauCeti.BundleDistribution.noOppositeCovectorsOn_chartReading`: Hörmander's condition, read in
  the preferred charts.
* `TauCeti.BundleDistribution.product`: the product `S T`.
* `TauCeti.BundleDistribution.chartReading_product`,
  `TauCeti.BundleDistribution.eq_product_iff`: `S T` is the scalar distribution whose readings are
  the Euclidean products of the readings of `S` and `T`, divided by the constant `c_E` with
  `μ_E = c_E • volume`.
* `TauCeti.BundleDistribution.product_add_left`, `TauCeti.BundleDistribution.product_add_right`,
  `TauCeti.BundleDistribution.product_smul_left`, `TauCeti.BundleDistribution.product_smul_right`:
  bilinearity.
* `TauCeti.BundleDistribution.product_comm`: commutativity.
* `TauCeti.BundleDistribution.product_algebraMap_postcomp`,
  `TauCeti.BundleDistribution.product_conj_postcomp`: the product does not depend on the field of
  values, and commutes with complex conjugation.
* `TauCeti.BundleDistribution.product_congr`, `TauCeti.BundleDistribution.product_zero_left`,
  `TauCeti.BundleDistribution.product_sum_left` and their mirrors: the product depends only on the
  factors, and is additive over finite sums.
* `TauCeti.BundleDistribution.smulLeftDualCLM_product`,
  `TauCeti.BundleDistribution.product_smulLeftDualCLM`: multiplying either factor by a smooth
  function `g` multiplies the product by `g`. In the chart readings this is
  `Distribution.smulLeftCLMOfContDiffOn_product`.
* `TauCeti.BundleDistribution.noOppositeCovectors_of_waveFrontSet_eq_empty_left`,
  `TauCeti.BundleDistribution.noOppositeCovectors_ofSection_left`,
  `TauCeti.BundleDistribution.noOppositeCovectors_algebraMap_postcomp_ofSection_left` and their
  mirrors: a distribution with empty wave front set, such as a smooth function, can be multiplied
  with every distribution.
* `TauCeti.BundleDistribution.ofSection_product`, `TauCeti.BundleDistribution.product_ofSection`:
  the product with a smooth function `f` is the multiple `f T`, with
  `TauCeti.BundleDistribution.algebraMap_postcomp_ofSection_product` and
  `TauCeti.BundleDistribution.product_algebraMap_postcomp_ofSection` for values in `𝕜`.
* `TauCeti.BundleDistribution.waveFrontSet_product_subset`: Hörmander's bound for the wave front
  set of the product.
* `TauCeti.BundleDistribution.singularSupport_product_subset`: the singular support of `S T` lies
  in the union of those of `S` and `T`.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set), §8.2 after
  Theorem 8.2.4 (wave front sets and operations on manifolds) and §6.3 (distributions on manifolds
  as compatible families of chart distributions).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set*, Studia Math. 232 (2016), arXiv:1409.7662v2, Theorem 6.1.
-/

public section

noncomputable section

open Bundle Set Function TopologicalSpace Distribution ContinuousLinearMap InnerProductSpace
  MeasureTheory
open scoped Manifold ContDiff Distributions Pointwise CompactConvergenceCLM

namespace TauCeti.BundleDistribution

variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {𝕜 : Type} [NormedField 𝕜] [NormedAlgebra ℝ 𝕜] [NormedAlgebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]

/-! ### Hörmander's condition -/

section Condition

variable {F F' : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)] [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace F' W)] [FiberBundle F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W I]
  {𝕜' : Type} [NormedField 𝕜'] [NormedAlgebra ℝ 𝕜'] [NormedAlgebra 𝕜' ℂ] [IsScalarTower ℝ 𝕜' ℂ]
  {S S' : BundleDistribution I M F V 𝕜} {T T' : BundleDistribution I M F' W 𝕜'}

/-- The distributional sections `S` and `T`, of possibly different bundles, have **no opposite
covectors** if no covector `(x, ξ)` of the wave front set of `S` has its opposite `(x, -ξ)` in the
wave front set of `T`. This is Hörmander's condition for the product `S T`, the manifold analogue
of `Distribution.NoOppositeCovectorsOn` over single points. -/
def NoOppositeCovectors (S : BundleDistribution I M F V 𝕜) (T : BundleDistribution I M F' W 𝕜') :
    Prop :=
  ∀ x (ξ : TangentSpace I x →L[ℝ] ℝ), TotalSpace.mk x ξ ∈ BundleTest.waveFrontSet I S →
    TotalSpace.mk x (-ξ) ∉ BundleTest.waveFrontSet I T

/-- Unfolding `TauCeti.BundleDistribution.NoOppositeCovectors`. -/
theorem noOppositeCovectors_iff : NoOppositeCovectors S T ↔
    ∀ x (ξ : TangentSpace I x →L[ℝ] ℝ), TotalSpace.mk x ξ ∈ BundleTest.waveFrontSet I S →
      TotalSpace.mk x (-ξ) ∉ BundleTest.waveFrontSet I T :=
  Iff.rfl

theorem NoOppositeCovectors.symm (h : NoOppositeCovectors S T) : NoOppositeCovectors T S :=
  fun x ξ hT hS ↦ h x (-ξ) hS (by rwa [neg_neg])

theorem noOppositeCovectors_comm : NoOppositeCovectors S T ↔ NoOppositeCovectors T S :=
  ⟨.symm, .symm⟩

/-- Hörmander's condition persists when the wave front sets shrink. -/
theorem NoOppositeCovectors.mono {S₁ : BundleDistribution I M F V 𝕜}
    {T₁ : BundleDistribution I M F' W 𝕜'} (h : NoOppositeCovectors S T)
    (hS : BundleTest.waveFrontSet I S₁ ⊆ BundleTest.waveFrontSet I S)
    (hT : BundleTest.waveFrontSet I T₁ ⊆ BundleTest.waveFrontSet I T) :
    NoOppositeCovectors S₁ T₁ :=
  fun x ξ hξ hξ' ↦ h x ξ (hS hξ) (hT hξ')

theorem NoOppositeCovectors.add_left (h : NoOppositeCovectors S T)
    (h' : NoOppositeCovectors S' T) : NoOppositeCovectors (S + S') T :=
  fun x ξ hξ ↦ (BundleTest.waveFrontSet_add_subset S S' hξ).elim (h x ξ) (h' x ξ)

theorem NoOppositeCovectors.add_right (h : NoOppositeCovectors S T)
    (h' : NoOppositeCovectors S T') : NoOppositeCovectors S (T + T') :=
  (h.symm.add_left h'.symm).symm

theorem NoOppositeCovectors.smul_left (h : NoOppositeCovectors S T) (a : 𝕜) :
    NoOppositeCovectors (a • S) T :=
  h.mono (BundleTest.waveFrontSet_smul_subset a S) subset_rfl

theorem NoOppositeCovectors.smul_right (h : NoOppositeCovectors S T) (a : 𝕜') :
    NoOppositeCovectors S (a • T) :=
  (h.symm.smul_left a).symm

/-- A distributional section with empty wave front set has no opposite covectors with any other. -/
theorem noOppositeCovectors_of_waveFrontSet_eq_empty_left (hS : BundleTest.waveFrontSet I S = ∅)
    (T : BundleDistribution I M F' W 𝕜') : NoOppositeCovectors S T :=
  fun _ _ hξ ↦ by simp [hS] at hξ

/-- No distributional section has opposite covectors with one whose wave front set is empty. -/
theorem noOppositeCovectors_of_waveFrontSet_eq_empty_right (hT : BundleTest.waveFrontSet I T = ∅)
    (S : BundleDistribution I M F V 𝕜) : NoOppositeCovectors S T :=
  (noOppositeCovectors_of_waveFrontSet_eq_empty_left hT S).symm

/-- **Hörmander's condition for a real factor.** The wave front set of a real distributional section
is symmetric under `ξ ↦ -ξ`, so if `T` is real then `S` and `T` have no opposite covectors exactly
when their wave front sets are disjoint. For complex-valued `S` and `T` neither condition implies
the other. -/
theorem noOppositeCovectors_iff_disjoint {T : BundleDistribution I M F' W} :
    NoOppositeCovectors S T ↔
      Disjoint (BundleTest.waveFrontSet I S) (BundleTest.waveFrontSet I T) := by
  rw [Set.disjoint_left, noOppositeCovectors_iff]
  simp only [BundleTest.mk_neg_mem_waveFrontSet_iff]
  exact ⟨fun h p ↦ h p.proj p.snd, fun h x ξ ↦ @h ⟨x, ξ⟩⟩

/-- Hörmander's condition does not depend on the fields in which `S` and `T` are taken to have
values. -/
theorem noOppositeCovectors_algebraMap_postcomp_iff :
    NoOppositeCovectors
        (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ S)
        (((algebraMapCLM 𝕜' ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T) ↔
      NoOppositeCovectors S T := by
  simp only [noOppositeCovectors_iff, BundleTest.waveFrontSet_algebraMap_postcomp]

/-- Conjugating both of two complex-valued distributional sections keeps Hörmander's condition,
since it reflects both wave front sets. -/
theorem noOppositeCovectors_conj_postcomp_iff {S : BundleDistribution I M F V ℂ}
    {T : BundleDistribution I M F' W ℂ} :
    NoOppositeCovectors (Complex.conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ S)
        (Complex.conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T) ↔
      NoOppositeCovectors S T := by
  simp only [noOppositeCovectors_iff, BundleTest.mem_waveFrontSet_conj_postcomp_iff]
  exact ⟨fun h x ξ hS hT ↦ h x (-ξ) (by rwa [neg_neg]) (by rwa [neg_neg]),
    fun h x ξ ↦ h x (-ξ)⟩

variable [I.Boundaryless]

/-- Hörmander's condition passes to finite sums in the first factor. -/
theorem NoOppositeCovectors.sum_left {ι : Type*} (s : Finset ι)
    {S : ι → BundleDistribution I M F V 𝕜} (h : ∀ i, NoOppositeCovectors (S i) T) :
    NoOppositeCovectors (∑ i ∈ s, S i) T :=
  fun x ξ hξ ↦ by
    obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 (BundleTest.waveFrontSet_sum_subset s S hξ)
    exact h i x ξ hi

/-- Hörmander's condition passes to finite sums in the second factor. -/
theorem NoOppositeCovectors.sum_right {ι : Type*} (s : Finset ι)
    {T : ι → BundleDistribution I M F' W 𝕜'} (h : ∀ i, NoOppositeCovectors S (T i)) :
    NoOppositeCovectors S (∑ i ∈ s, T i) :=
  (NoOppositeCovectors.sum_left s fun i ↦ (h i).symm).symm

/-- Multiplying the first factor by a smooth function keeps Hörmander's condition, since
`WF(g S) ⊆ WF(S)`. -/
theorem NoOppositeCovectors.smulLeftDualCLM_left (h : NoOppositeCovectors S T)
    (g : C^∞⟮I, M; ℝ⟯) : NoOppositeCovectors (BundleTest.smulLeftDualCLM g S) T :=
  h.mono (fun _ hp ↦ (BundleTest.waveFrontSet_smulLeftDualCLM_subset g S hp).1) subset_rfl

/-- Multiplying the second factor by a smooth function keeps Hörmander's condition. -/
theorem NoOppositeCovectors.smulLeftDualCLM_right (h : NoOppositeCovectors S T)
    (g : C^∞⟮I, M; ℝ⟯) : NoOppositeCovectors S (BundleTest.smulLeftDualCLM g T) :=
  (h.symm.smulLeftDualCLM_left g).symm

end Condition

variable {S S' T T' : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}

variable [I.Boundaryless]

/-- **Hörmander's condition in charts.** If `S` and `T` have no opposite covectors, then at every
point the readings of `S` and `T` in the preferred chart at `α` have no opposite covectors. -/
theorem noOppositeCovectorsOn_chartReading (h : NoOppositeCovectors S T) (α : M) (z : E) :
    NoOppositeCovectorsOn (S.chartReading α) (T.chartReading α) {z} := by
  rw [noOppositeCovectorsOn_singleton_iff]
  intro η hS hT
  set c := scalarDensityChart I α
  -- Write `z = c y`.
  have hz : z ∈ c.target := (Distribution.mem_waveFrontSet_iff.1 hS).1
  obtain ⟨y, hy, rfl⟩ : ∃ y ∈ c.source, c y = z := ⟨c.symm z, c.map_target hz, c.right_inv hz⟩
  -- `neg_comp` does not apply, since `D c(y)` takes values in the tangent space of the model at
  -- `c y` rather than in `E`; both sides are `-⟪η, D c(y) v⟫` at every `v`.
  have hneg : toDual ℝ E (-η) ∘L mfderiv I 𝓘(ℝ, E) c y =
      -(toDual ℝ E η ∘L mfderiv I 𝓘(ℝ, E) c y) := by
    ext v
    rw [map_neg]
    rfl
  exact h y _ (BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading hy hS)
    (hneg ▸ BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading hy hT)

/-- A frequency which is zero or a covector of the wave front set of the reading of `T` at `c_x x`
in the preferred chart `c_x` at `x` is the reading of a covector at `x` which is zero or lies in
the wave front set of `T`. -/
private theorem toDual_comp_mfderiv_mem_insert_zero {x : M} {u : E}
    (hu : u ∈ insert 0 {v | (scalarDensityChart I x x, v) ∈ (T.chartReading x).waveFrontSet}) :
    toDual ℝ E u ∘L mfderiv I 𝓘(ℝ, E) (scalarDensityChart I x) x ∈
      insert 0 {ξ | TotalSpace.mk x ξ ∈ BundleTest.waveFrontSet I T} := by
  rcases hu with rfl | hu
  · -- `⟪0, ·⟫ ∘ D c(x)` is zero at every vector.
    exact Or.inl (ContinuousLinearMap.ext fun _ ↦ by rw [map_zero]; rfl)
  · exact Or.inr (BundleTest.mk_mem_waveFrontSet_of_mem_waveFrontSet_chartReading
      (mem_baseSetChart_source _ x) hu)

/-! ### The product -/

section Product

variable [MeasurableSpace E] [BorelSpace E] (h : NoOppositeCovectors S T)

include h in
/-- The Euclidean product of the readings of `S` and `T` in the preferred chart at `α`, divided by
the constant `c_E` with `μ_E = c_E • volume` for the Haar measure `μ_E` of `Module.finBasis ℝ E`. -/
private def productReading (α : M) :
    𝓓'(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℂ) :=
  (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ)⁻¹ •
    (S.chartReading α).product (T.chartReading α) (noOppositeCovectorsOn_chartReading h α)

/-- The Euclidean products of the readings of `S` and `T` form a compatible family: with the chart
transition `κ = c_α ∘ c_β⁻¹`, `S_β T_β = (κ^* S_α) (κ^* T_α) = κ^* (S_α T_α)`. -/
private theorem isCompatibleChartFamily_productReading :
    IsCompatibleChartFamily I
      (fun α ↦ ⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩)
      (productReading h) := by
  refine isCompatibleChartFamily_iff.2 fun α β B hB hBβ hBα ↦ ?_
  rw [productReading, productReading, map_smul, map_smul, restrictCLM_product hBβ,
    compCLMOfOpenPartialHomeomorph_product]
  congr 2 <;> exact restrictCLM_chartReading_eq_compCLMOfOpenPartialHomeomorph _ α β hB

/-- The Euclidean products of the readings of `S` and `T` have values in `𝕜`, as `S` and `T` do. -/
private theorem productReading_apply_mem_range (α : M)
    (φ : 𝓓(⟨(scalarDensityChart I α).target, (scalarDensityChart I α).open_target⟩, ℝ)) :
    productReading h α φ ∈ range (algebraMap 𝕜 ℂ) :=
  apply_mem_range_algebraMap_of_mapCLM_conj (fun h𝕜 ↦ by
    rw [productReading, map_smul, mapCLM_conj_product]
    congr 2 <;> exact mapCLM_conj_chartReading h𝕜 _ α) φ

variable (S T) in
/-- **The product of scalar distributions on a manifold** (Hörmander I, Theorem 8.2.10). Let `S`
and `T` be scalar distributions such that no covector `(x, ξ)` of the wave front set of `S` has its
opposite `(x, -ξ)` in the wave front set of `T`. Then `S T` is the scalar distribution whose
reading in the preferred chart at each point `α` is the Euclidean product `S_α T_α` of the readings
of `S` and `T`, divided by the constant `c_E` relating the Haar measure in which the readings pair
with functions to the volume (`TauCeti.BundleDistribution.chartReading_product`). It extends
multiplication by smooth functions
(`TauCeti.BundleDistribution.algebraMap_postcomp_ofSection_product`, with
`TauCeti.BundleDistribution.ofSection_product` for the real case). -/
def product : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜 :=
  ofChartReadings (fun _ ↦ le_rfl) extChartAt_mem_scalarDensityChart_target
    (productReading_apply_mem_range h) (isCompatibleChartFamily_productReading h)

/-- **The product in charts.** The reading of `S T` in the preferred chart at `α` is the Euclidean
product of the readings of `S` and `T`, divided by the constant `c_E` with `μ_E = c_E • volume`.
This compares the Haar measure `μ_E` of the basis `Module.finBasis ℝ E`, in which the readings of
functions are regular distributions (`TauCeti.BundleDistribution.chartReading_ofSection`), with the
volume of `E`, for which the Euclidean product extends the product of functions
(`Distribution.ofFun_product`). -/
@[simp]
theorem chartReading_product (α : M) :
    (S.product T h).chartReading α =
      (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ)⁻¹ •
        (S.chartReading α).product (T.chartReading α) (noOppositeCovectorsOn_chartReading h α) := by
  have hα := restrictCLM_chartReading_ofChartReadings (fun _ ↦ le_rfl)
    extChartAt_mem_scalarDensityChart_target (productReading_apply_mem_range h)
    (isCompatibleChartFamily_productReading h) α
  rwa [restrictCLM_self] at hα

/-- **Characterization of the product.** A scalar distribution on `M` is `S T` exactly when its
reading in every preferred chart is the Euclidean product of the readings of `S` and `T`, divided
by the constant `c_E` of `TauCeti.BundleDistribution.chartReading_product`. -/
theorem eq_product_iff {P : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜} :
    P = S.product T h ↔ ∀ α, P.chartReading α =
      (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ)⁻¹ •
        (S.chartReading α).product (T.chartReading α) (noOppositeCovectorsOn_chartReading h α) := by
  refine ⟨fun hP α ↦ hP ▸ chartReading_product h α, fun hP ↦ ?_⟩
  refine (eq_ofChartReadings_iff (fun _ ↦ le_rfl) extChartAt_mem_scalarDensityChart_target
    (productReading_apply_mem_range h) (isCompatibleChartFamily_productReading h)).2 fun α ↦ ?_
  rw [restrictCLM_self, hP α, productReading]

end Product

/-! ### Algebraic properties -/

section Algebra

variable [MeasurableSpace E] [BorelSpace E]

/-- The product only depends on its factors, not on the proof of Hörmander's condition: equal
factors have equal products. -/
theorem product_congr {S₁ T₁ : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜} (hS : S = S₁)
    (hT : T = T₁) (h : NoOppositeCovectors S T) :
    S.product T h = S₁.product T₁ (hS ▸ hT ▸ h) := by
  subst hS hT
  rfl

/-- The product is additive in the first factor. -/
theorem product_add_left (h : NoOppositeCovectors S T) (h' : NoOppositeCovectors S' T) :
    (S + S').product T (h.add_left h') = S.product T h + S'.product T h' := by
  refine ((eq_product_iff (S := S + S') _).2 fun α ↦ ?_).symm
  have hP : ((S + S').chartReading α).product (T.chartReading α)
      (noOppositeCovectorsOn_chartReading (h.add_left h') α) =
        (S.chartReading α).product (T.chartReading α) (noOppositeCovectorsOn_chartReading h α) +
          (S'.chartReading α).product (T.chartReading α)
            (noOppositeCovectorsOn_chartReading h' α) := by
    rw [← Distribution.product_add_left]
    congr 1
    exact chartReading_add S S' α
  rw [chartReading_add, chartReading_product, chartReading_product, hP, smul_add]

/-- The product is additive in the second factor. -/
theorem product_add_right (h : NoOppositeCovectors S T) (h' : NoOppositeCovectors S T') :
    S.product (T + T') (h.add_right h') = S.product T h + S.product T' h' := by
  refine ((eq_product_iff (T := T + T') _).2 fun α ↦ ?_).symm
  have hP : (S.chartReading α).product ((T + T').chartReading α)
      (noOppositeCovectorsOn_chartReading (h.add_right h') α) =
        (S.chartReading α).product (T.chartReading α) (noOppositeCovectorsOn_chartReading h α) +
          (S.chartReading α).product (T'.chartReading α)
            (noOppositeCovectorsOn_chartReading h' α) := by
    rw [← Distribution.product_add_right]
    congr 1
    exact chartReading_add T T' α
  rw [chartReading_add, chartReading_product, chartReading_product, hP, smul_add]

/-- The product is homogeneous in the first factor. -/
theorem product_smul_left (a : 𝕜) (h : NoOppositeCovectors S T) :
    (a • S).product T (h.smul_left a) = a • S.product T h := by
  refine ((eq_product_iff (S := a • S) _).2 fun α ↦ ?_).symm
  rw [chartReading_smul, chartReading_product, smul_comm, ← Distribution.product_smul_left]
  congr 2
  exact (chartReading_smul a S α).symm

/-- The product is homogeneous in the second factor. -/
theorem product_smul_right (a : 𝕜) (h : NoOppositeCovectors S T) :
    S.product (a • T) (h.smul_right a) = a • S.product T h := by
  refine ((eq_product_iff (T := a • T) _).2 fun α ↦ ?_).symm
  rw [chartReading_smul, chartReading_product, smul_comm, ← Distribution.product_smul_right]
  congr 2
  exact (chartReading_smul a T α).symm

/-- The product with zero on the left vanishes. -/
@[simp]
theorem product_zero_left (h : NoOppositeCovectors 0 T) : product 0 T h = 0 := by
  simpa using product_add_left h h

/-- The product with zero on the right vanishes. -/
@[simp]
theorem product_zero_right (h : NoOppositeCovectors S 0) : S.product 0 h = 0 := by
  simpa using product_add_right h h

/-- The product is additive over finite sums in the first factor. -/
theorem product_sum_left {ι : Type*} (s : Finset ι)
    (S : ι → BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) (h : ∀ i, NoOppositeCovectors (S i) T) :
    (∑ i ∈ s, S i).product T (NoOppositeCovectors.sum_left s h) =
      ∑ i ∈ s, (S i).product T (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [product_add_left (h a) (NoOppositeCovectors.sum_left s h), ih]

/-- The product is additive over finite sums in the second factor. -/
theorem product_sum_right {ι : Type*} (s : Finset ι)
    (T : ι → BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) (h : ∀ i, NoOppositeCovectors S (T i)) :
    S.product (∑ i ∈ s, T i) (NoOppositeCovectors.sum_right s h) =
      ∑ i ∈ s, S.product (T i) (h i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [product_add_right (h a) (NoOppositeCovectors.sum_right s h), ih]

/-- **The product is commutative.** -/
theorem product_comm (h : NoOppositeCovectors S T) : T.product S h.symm = S.product T h := by
  refine (eq_product_iff _).2 fun α ↦ ?_
  rw [chartReading_product, Distribution.product_comm]

/-- **The product with a smooth multiple, on the left.** Multiplying the first factor by a smooth
function `g` multiplies the product by `g`: `(g S) T = g (S T)`. -/
theorem smulLeftDualCLM_product (g : C^∞⟮I, M; ℝ⟯) (h : NoOppositeCovectors S T) :
    product (BundleTest.smulLeftDualCLM g S) T (h.smulLeftDualCLM_left g) =
      BundleTest.smulLeftDualCLM g (S.product T h) := by
  refine ((eq_product_iff _).2 fun α ↦ ?_).symm
  rw [chartReading_smulLeftDualCLM, chartReading_product, map_smul,
    ← Distribution.smulLeftCLMOfContDiffOn_product]
  congr 2
  exact (chartReading_smulLeftDualCLM g S α).symm

/-- **The product with a smooth multiple, on the right.** Multiplying the second factor by a smooth
function `g` multiplies the product by `g`: `S (g T) = g (S T)`. -/
theorem product_smulLeftDualCLM (g : C^∞⟮I, M; ℝ⟯) (h : NoOppositeCovectors S T) :
    S.product (BundleTest.smulLeftDualCLM g T) (h.smulLeftDualCLM_right g) =
      BundleTest.smulLeftDualCLM g (S.product T h) := by
  rw [← product_comm, smulLeftDualCLM_product g h.symm, product_comm]

end Algebra

/-! ### Extension of the values and conjugation -/

section Values

variable [MeasurableSpace E] [BorelSpace E]

/-- **The product does not depend on the field of values**: the product of `S` and `T`, read as a
complex-valued distribution, is the product of `S` and `T` read as complex-valued distributions. -/
theorem product_algebraMap_postcomp (h : NoOppositeCovectors S T) :
    product (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ S)
        (((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ T)
        (noOppositeCovectors_algebraMap_postcomp_iff.2 h) =
      ((algebraMapCLM 𝕜 ℂ).restrictScalars ℝ).postcompCompactConvergenceCLM _ (S.product T h) := by
  refine ((eq_product_iff _).2 fun α ↦ ?_).symm
  simp only [chartReading_algebraMap_postcomp, chartReading_product]

/-- **The product commutes with complex conjugation.** -/
theorem product_conj_postcomp {S T : BundleDistribution I M ℝ (Trivial M ℝ) ℂ}
    (h : NoOppositeCovectors S T) :
    product (Complex.conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ S)
        (Complex.conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ T)
        (noOppositeCovectors_conj_postcomp_iff.2 h) =
      Complex.conjCLE.toContinuousLinearMap.postcompCompactConvergenceCLM _ (S.product T h) := by
  refine ((eq_product_iff _).2 fun α ↦ ?_).symm
  simp only [chartReading_conj_postcomp, chartReading_product, map_smul, mapCLM_conj_product]

end Values

/-! ### Products with smooth functions -/

section OfSection

variable [MeasurableSpace E] [BorelSpace E] [SigmaCompactSpace M]

/-- A smooth function, viewed as a scalar distribution, has empty wave front set. -/
private theorem waveFrontSet_ofSection_contMDiffMap (f : C^∞⟮I, M; ℝ⟯) :
    BundleTest.waveFrontSet I (ofSection I ℝ (W := Trivial M ℝ) f) = ∅ :=
  waveFrontSet_ofSection_eq_empty fun y ↦ by
    simp only [contMDiffAt_section_iff, Trivial.fiberBundle_trivializationAt',
      Trivial.trivialization_apply]
    exact f.contMDiff.contMDiffAt

/-- A smooth function has no opposite covectors with any scalar distribution, since its wave front
set is empty. -/
theorem noOppositeCovectors_ofSection_left (f : C^∞⟮I, M; ℝ⟯)
    (T : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    NoOppositeCovectors (ofSection I ℝ (W := Trivial M ℝ) f) T :=
  noOppositeCovectors_of_waveFrontSet_eq_empty_left (waveFrontSet_ofSection_contMDiffMap f) T

/-- No scalar distribution has opposite covectors with a smooth function. -/
theorem noOppositeCovectors_ofSection_right (f : C^∞⟮I, M; ℝ⟯)
    (S : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    NoOppositeCovectors S (ofSection I ℝ (W := Trivial M ℝ) f) :=
  (noOppositeCovectors_ofSection_left f S).symm

/-- A smooth function, viewed as a scalar distribution with values in `𝕜`, has no opposite
covectors with any scalar distribution with values in `𝕜`, since its wave front set is empty, as
that of the real function is (`TauCeti.BundleTest.waveFrontSet_algebraMap_postcomp`). -/
theorem noOppositeCovectors_algebraMap_postcomp_ofSection_left (f : C^∞⟮I, M; ℝ⟯)
    (T : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    NoOppositeCovectors (((algebraMapCLM ℝ 𝕜).restrictScalars ℝ).postcompCompactConvergenceCLM
      _ (ofSection I ℝ (W := Trivial M ℝ) f)) T := by
  refine noOppositeCovectors_of_waveFrontSet_eq_empty_left ?_ T
  -- Read with values in `ℂ`, the function with values in `𝕜` is the function with values in `ℝ`.
  rw [← BundleTest.waveFrontSet_algebraMap_postcomp, ← waveFrontSet_ofSection_contMDiffMap f,
    ← BundleTest.waveFrontSet_algebraMap_postcomp (𝕜 := ℝ)]
  congr 1
  ext s
  simp only [postcompCompactConvergenceCLM_apply_apply, coe_restrictScalars', algebraMapCLM_apply,
    ← IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ]

/-- No scalar distribution with values in `𝕜` has opposite covectors with a smooth function viewed
as a scalar distribution with values in `𝕜`. -/
theorem noOppositeCovectors_algebraMap_postcomp_ofSection_right (f : C^∞⟮I, M; ℝ⟯)
    (S : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜) :
    NoOppositeCovectors S (((algebraMapCLM ℝ 𝕜).restrictScalars ℝ).postcompCompactConvergenceCLM
      _ (ofSection I ℝ (W := Trivial M ℝ) f)) :=
  (noOppositeCovectors_algebraMap_postcomp_ofSection_left f S).symm

/-- Let `R` be a scalar distribution whose readings are those of a smooth function `f`, that is,
`f` read with values in `𝕜`. Then its product with a scalar distribution `T` is the multiple `f T`
of `T`. -/
private theorem product_eq_smulLeftDualCLM_of_chartReading_eq (f : C^∞⟮I, M; ℝ⟯)
    {R : BundleDistribution I M ℝ (Trivial M ℝ) 𝕜}
    (hRf : ∀ α, R.chartReading α = (ofSection I ℝ (W := Trivial M ℝ) f).chartReading α)
    (h : NoOppositeCovectors R T) : R.product T h = BundleTest.smulLeftDualCLM f T := by
  refine ((eq_product_iff h).2 fun α ↦ ?_).symm
  set c := scalarDensityChart I α
  set k : ℝ := ((Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : NNReal) : ℝ)
  have hk : k ≠ 0 := Measure.coe_addHaarScalarFactor_ne_zero (Module.finBasis ℝ E).addHaar volume
  have hg : ContDiffOn ℝ ∞ (f ∘ c.symm) c.target :=
    contMDiffOn_iff_contDiffOn.1 (f.contMDiff.comp_contMDiffOn (contMDiffOn_baseSetChart_symm _ α))
  -- The reading of `f` at `α` is `k` times the regular distribution of `f ∘ c⁻¹` for the volume.
  set R₀ := ofFun ⟨c.target, c.open_target⟩ (fun y ↦ ((f ∘ c.symm) y : ℂ)) volume ⊤
  have hR : R.chartReading α = (k : ℂ) • R₀ := by
    rw [hRf, chartReading_ofSection (f.contMDiff.continuous.locallyIntegrableSection_trivial I),
      ofFun_addHaar_eq_smul _ _ volume, Complex.coe_smul]
    -- Both functions are `y ↦ f (c⁻¹ y)`; `R₀` writes it through `Function.comp`.
    rfl
  have hRT (y : E) : NoOppositeCovectorsOn R₀ (T.chartReading α) {y} := by
    have hy := (noOppositeCovectorsOn_chartReading h α y).smul_left (k : ℂ)⁻¹
    rwa [hR, inv_smul_smul₀ (Complex.ofReal_ne_zero.2 hk)] at hy
  have hprod : (R.chartReading α).product (T.chartReading α)
      (noOppositeCovectorsOn_chartReading h α) = (k : ℂ) • R₀.product (T.chartReading α) hRT := by
    rw [← Distribution.product_smul_left hRT]
    -- The two products differ only in their first factors, equal by `hR`, and in proofs.
    simp only [hR]
  rw [chartReading_smulLeftDualCLM, hprod, ofFun_product hg, Complex.coe_smul (E := 𝓓'(_, ℂ)),
    inv_smul_smul₀ hk]

/-- **The product with a smooth function, on the left.** The product of a smooth function `f`,
viewed as a scalar distribution, with a real scalar distribution `T` is the multiple `f T` of `T`
(`TauCeti.BundleTest.smulLeftDualCLM`). For values in a larger field, see
`TauCeti.BundleDistribution.algebraMap_postcomp_ofSection_product`. -/
@[simp]
theorem ofSection_product (f : C^∞⟮I, M; ℝ⟯) {T : BundleDistribution I M ℝ (Trivial M ℝ)}
    (h : NoOppositeCovectors (ofSection I ℝ (W := Trivial M ℝ) f) T) :
    (ofSection I ℝ (W := Trivial M ℝ) f).product T h = BundleTest.smulLeftDualCLM f T :=
  product_eq_smulLeftDualCLM_of_chartReading_eq f (fun _ ↦ rfl) h

/-- **The product with a smooth function, on the right.** The product of a real scalar distribution
`T` with a smooth function `f`, viewed as a scalar distribution, is the multiple `f T` of `T`. -/
@[simp]
theorem product_ofSection (f : C^∞⟮I, M; ℝ⟯) {T : BundleDistribution I M ℝ (Trivial M ℝ)}
    (h : NoOppositeCovectors T (ofSection I ℝ (W := Trivial M ℝ) f)) :
    T.product (ofSection I ℝ (W := Trivial M ℝ) f) h = BundleTest.smulLeftDualCLM f T := by
  rw [← product_comm h, ofSection_product]

/-- **The product with a smooth function, for values in `𝕜`.** The product of a smooth real function
`f`, viewed as a scalar distribution with values in `𝕜`, with a scalar distribution `T` with values
in `𝕜`, for instance a complex-valued one, is the multiple `f T` of `T`. -/
theorem algebraMap_postcomp_ofSection_product (f : C^∞⟮I, M; ℝ⟯)
    (h : NoOppositeCovectors (((algebraMapCLM ℝ 𝕜).restrictScalars ℝ).postcompCompactConvergenceCLM
      _ (ofSection I ℝ (W := Trivial M ℝ) f)) T) :
    product (((algebraMapCLM ℝ 𝕜).restrictScalars ℝ).postcompCompactConvergenceCLM
      _ (ofSection I ℝ (W := Trivial M ℝ) f)) T h = BundleTest.smulLeftDualCLM f T :=
  product_eq_smulLeftDualCLM_of_chartReading_eq f (chartReading_algebraMap_postcomp _) h

/-- **The product with a smooth function, on the right, for values in `𝕜`.** The product of a
scalar distribution `T` with values in `𝕜` with a smooth real function `f`, viewed as a scalar
distribution with values in `𝕜`, is the multiple `f T` of `T`. -/
theorem product_algebraMap_postcomp_ofSection (f : C^∞⟮I, M; ℝ⟯)
    (h : NoOppositeCovectors T
      (((algebraMapCLM ℝ 𝕜).restrictScalars ℝ).postcompCompactConvergenceCLM
        _ (ofSection I ℝ (W := Trivial M ℝ) f))) :
    T.product (((algebraMapCLM ℝ 𝕜).restrictScalars ℝ).postcompCompactConvergenceCLM
      _ (ofSection I ℝ (W := Trivial M ℝ) f)) h = BundleTest.smulLeftDualCLM f T := by
  rw [← product_comm h, algebraMap_postcomp_ofSection_product]

end OfSection

/-! ### The wave front set of the product -/

section WaveFrontSet

variable [MeasurableSpace E] [BorelSpace E] (h : NoOppositeCovectors S T)

/-- **The wave front set of a product** (Hörmander I, Theorem 8.2.10). If no covector `(x, ξ)` of
the wave front set of `S` has its opposite `(x, -ξ)` in the wave front set of `T`, then every
covector `(x, ζ)` of the wave front set of `S T` is a sum `ζ = ξ + η`, where `ξ` is `0` or a
covector of `WF(S)` at `x`, and `η` is `0` or a covector of `WF(T)` at `x`. -/
theorem waveFrontSet_product_subset :
    BundleTest.waveFrontSet I (S.product T h) ⊆
      {p | p.snd ∈ insert 0 {ξ | TotalSpace.mk p.proj ξ ∈ BundleTest.waveFrontSet I S} +
        insert 0 {η | TotalSpace.mk p.proj η ∈ BundleTest.waveFrontSet I T}} := by
  rintro ⟨x, ζ⟩ hp
  obtain ⟨hζ, hns⟩ := BundleTest.mem_waveFrontSet_iff.1 hp
  set c := scalarDensityChart I x
  have hx : x ∈ c.source := mem_baseSetChart_source _ x
  have hc : ContMDiffOn I 𝓘(ℝ, E) ∞ c c.source := contMDiffOn_baseSetChart _ x
  have hcs : ContMDiffOn 𝓘(ℝ, E) I ∞ c.symm c.target := contMDiffOn_baseSetChart_symm _ x
  -- Read `ζ` in the chart `c` at `x`: it is a covector of the wave front set of `S_x T_x`, which
  -- is that of the reading of `S T`, a nonzero multiple of `S_x T_x`.
  have hk : (Measure.addHaarScalarFactor (Module.finBasis ℝ E).addHaar volume : ℝ)⁻¹ • (1 : ℂ) ≠
      0 :=
    smul_ne_zero (inv_ne_zero
      (Measure.coe_addHaarScalarFactor_ne_zero (Module.finBasis ℝ E).addHaar volume)) one_ne_zero
  have hmem : (c x, (toDual ℝ E).symm (ζ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x))) ∈
      ((S.product T h).chartReading x).waveFrontSet :=
    Distribution.mem_waveFrontSet_iff.2 ⟨c.map_source hx,
      mt (c.toDual_symm_comp_mfderiv_symm_eq_zero_iff hc hcs hx).1 hζ,
      fun hsm ↦ hns ((isMicrolocallySmoothAt_iff_chartReading _ x hx ζ).2 hsm)⟩
  rw [chartReading_product, ← smul_one_smul ℂ, waveFrontSet_smul hk] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Distribution.waveFrontSet_product_subset _ hmem
  -- The frequencies `a` and `b` are the readings of covectors of `WF(S)` and `WF(T)` at `x`, or
  -- zero, and `ζ` is recovered from its reading `a + b`.
  refine ⟨_, toDual_comp_mfderiv_mem_insert_zero ha, _, toDual_comp_mfderiv_mem_insert_zero hb, ?_⟩
  have hζ := c.toDual_toDual_symm_comp_mfderiv_symm_comp_mfderiv hc hcs hx ζ
  rw [show (toDual ℝ E).symm (ζ ∘L mfderiv 𝓘(ℝ, E) I c.symm (c x)) = a + b from hab.symm,
    map_add] at hζ
  rw [← hζ]
  -- `add_comp` does not apply, since `D c(x)` takes values in the tangent space of the model at
  -- `c x` rather than in `E`; both sides are `⟪a, D c(x) v⟫ + ⟪b, D c(x) v⟫` at every `v`.
  rfl

/-- **The singular support of a product.** The product `S T` is smooth wherever both `S` and `T`
are: its singular support lies in the union of theirs. -/
theorem singularSupport_product_subset :
    BundleTest.singularSupport I (S.product T h) ⊆
      BundleTest.singularSupport I S ∪ BundleTest.singularSupport I T := by
  rw [← BundleTest.proj_image_waveFrontSet, ← BundleTest.proj_image_waveFrontSet,
    ← BundleTest.proj_image_waveFrontSet]
  rintro _ ⟨⟨x, ζ⟩, hp, rfl⟩
  obtain ⟨a, ha, b, hb, hab⟩ := waveFrontSet_product_subset h hp
  -- The covector `ζ = a + b` is nonzero, so `a` or `b` is a covector of a wave front set.
  rcases ha with rfl | ha
  · rcases hb with rfl | hb
    · exact ((BundleTest.mem_waveFrontSet_iff.1 hp).1 (by simpa using hab.symm)).elim
    · exact Or.inr ⟨_, hb, rfl⟩
  · exact Or.inl ⟨_, ha, rfl⟩

end WaveFrontSet

end TauCeti.BundleDistribution
