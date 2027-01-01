/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Haar integration on discrete quotients by open subgroups

Let `G` be a separable group with separately continuous multiplication, an open subgroup
`J : Subgroup G`, and a left-invariant measure `μ`. Then the quotient `G ⧸ J` is discrete and
countable (`QuotientGroup.countable_of_isOpen`), and the pushforward of `μ` along
`QuotientGroup.mk : G → G ⧸ J` is `μ J • Measure.count`
(`MeasureTheory.Measure.map_quotientGroup_mk_of_isOpen`). Consequently:

* Lebesgue integrals of functions factoring through `G ⧸ J` (or invariant under right
  multiplication by `J`) reduce to `μ J * ∑' q : G ⧸ J, f q`
  (`MeasureTheory.lintegral_comp_quotientGroup_mk_of_isOpen`,
  `MeasureTheory.lintegral_eq_mul_tsum_quotientGroup_of_isOpen`).
* For a measurable subgroup `J` of any group, `μ J * ∑' q : G ⧸ J, f q` is at most the integral
  (`MeasureTheory.mul_tsum_le_lintegral_comp_quotientGroup_mk`).
* When `μ J ≠ 0` and `μ J ≠ ⊤`, integrability of `f ∘ QuotientGroup.mk` is equivalent to
  summability of `q ↦ ‖f q‖` (`MeasureTheory.integrable_comp_quotientGroup_mk_iff`).
* Bochner integrals into any real normed space reduce to `μ.real J • ∫ q, f q ∂Measure.count`
  (`MeasureTheory.integral_comp_quotientGroup_mk_eq_smul_integral_count`); into any
  finite-dimensional real normed space they reduce unconditionally to
  `μ.real J • ∑' q : G ⧸ J, f q` (`MeasureTheory.integral_comp_quotientGroup_mk_of_isOpen`,
  `MeasureTheory.integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen`), and into an arbitrary
  real Banach space the same identity holds whenever `q ↦ ‖f q‖` is summable
  (`MeasureTheory.integral_comp_quotientGroup_mk_of_summable_norm`).
* Against `μ` weighted by a function on `G ⧸ J` vanishing off a finite set `T`, such integrals
  are finite sums over `T`
  (`MeasureTheory.integral_withDensity_comp_quotientGroup_mk_eq_smul_sum`).
* All of these have additive companions via `@[to_additive]`.

Compare `OpenSubgroup.integral_eq_measureReal_smul_sum` in
`TauCeti.MeasureTheory.Group.OpenSubgroup`, which expresses the integral of a
right-`H`-invariant function vanishing off finitely many cosets as a finite sum over a `Finset` of
coset representatives; here the sum may run over infinitely many cosets of `G ⧸ J` via `tsum`,
without assuming finitely many supporting cosets or finiteness of `μ J`.

## Provenance

Adapted from `New.integral_comp_quotientMk` in `src/New/Spanning/MainTerm/KloostermanSum.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision
`72fead102f663d5c7a407964a13dc0cf9d977207` (Apache 2.0, Copyright 2026 Anthropic, PBC), generalized
from `ℂ` and second-countable Borel topological groups to arbitrary finite-dimensional real normed
spaces and real Banach spaces, separable `OpensMeasurableSpace` groups with separately continuous
multiplication, arbitrary open subgroups (dropping `μ J ≠ ⊤`), and `@[to_additive]` companions.
-/

public section

open MeasureTheory Measure Set TopologicalSpace
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Pushforward of a left-invariant measure to `G ⧸ J` -/

section QuotientPushforward

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [MeasurableSpace G] [OpensMeasurableSpace G] {J : Subgroup G}

/-- The quotient projection `G → G ⧸ J` onto the discrete quotient by an open subgroup `J` is
measurable for any measurable space structure on `G ⧸ J`. -/
@[to_additive /-- The quotient projection `G → G ⧸ J` onto the discrete quotient by an open
additive subgroup `J` is measurable for any measurable space structure on `G ⧸ J`. -/]
theorem measurable_quotientGroup_mk_of_isOpen (hJ : IsOpen (J : Set G))
    [MeasurableSpace (G ⧸ J)] :
    Measurable (QuotientGroup.mk : G → G ⧸ J) := by
  have : DiscreteTopology (G ⧸ J) := QuotientGroup.discreteTopology hJ
  exact fun s _ ↦ ((isOpen_discrete s).preimage QuotientGroup.continuous_mk).measurableSet

variable [MeasurableMul G]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [MeasurableMul G] in
/-- The fibre of `G → G ⧸ J` over the coset of `a` is the preimage of `J` under left multiplication
by `a⁻¹`. -/
@[to_additive /-- The fibre of `G → G ⧸ J` over the coset of `a` is the preimage of `J` under left
addition of `-a`. -/]
private theorem preimage_quotientGroup_mk_singleton (a : G) :
    (QuotientGroup.mk : G → G ⧸ J) ⁻¹' {(a : G ⧸ J)} = (fun y : G ↦ a⁻¹ * y) ⁻¹' J :=
  Set.ext fun y ↦ by simp [eq_comm (b := (a : G ⧸ J)), QuotientGroup.eq]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [OpensMeasurableSpace G] in
/-- The left cosets of a subgroup `J` all have the measure of `J`, for a left-invariant measure. -/
@[to_additive /-- The left cosets of an additive subgroup `J` all have the measure of `J`, for a
left-invariant measure. -/]
theorem measure_preimage_quotientGroup_mk_singleton (μ : Measure G) [μ.IsMulLeftInvariant]
    (q : G ⧸ J) : μ ((QuotientGroup.mk : G → G ⧸ J) ⁻¹' {q}) = μ J := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
  rw [preimage_quotientGroup_mk_singleton, measure_preimage_mul]

omit [TopologicalSpace G] [SeparatelyContinuousMul G] [OpensMeasurableSpace G] in
/-- For a measurable subgroup `J`, which may have uncountably many cosets, `μ J * ∑' q : G ⧸ J, f q`
is at most the Lebesgue integral over `G` of the function induced by `f`. If `J` is an open subgroup
of a separable group, the two are equal
(`MeasureTheory.lintegral_comp_quotientGroup_mk_of_isOpen`). -/
@[to_additive /-- For a measurable additive subgroup `J`, which may have uncountably many cosets,
`μ J * ∑' q : G ⧸ J, f q` is at most the Lebesgue integral over `G` of the function induced by `f`.
If `J` is an open subgroup of a separable group, the two are equal
(`MeasureTheory.lintegral_comp_quotientAddGroup_mk_of_isOpen`). -/]
theorem mul_tsum_le_lintegral_comp_quotientGroup_mk (μ : Measure G) [μ.IsMulLeftInvariant]
    (hJ : MeasurableSet (J : Set G)) (f : G ⧸ J → ℝ≥0∞) :
    μ J * ∑' q : G ⧸ J, f q ≤ ∫⁻ y : G, f (y : G ⧸ J) ∂μ := by
  have hmeas (q : G ⧸ J) : MeasurableSet ((QuotientGroup.mk : G → G ⧸ J) ⁻¹' {q}) := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    exact preimage_quotientGroup_mk_singleton a ▸ measurable_const_mul a⁻¹ hJ
  have hq (q : G ⧸ J) : ∫⁻ y in (QuotientGroup.mk : G → G ⧸ J) ⁻¹' {q}, f (y : G ⧸ J) ∂μ =
      μ J * f q := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ f q) (hmeas q) fun y hy ↦ congrArg f hy,
      setLIntegral_const, measure_preimage_quotientGroup_mk_singleton, mul_comm]
  rw [← ENNReal.tsum_mul_left, tsum_eq_iSup_sum]
  refine iSup_le fun s ↦ ?_
  simp_rw [← hq]
  rw [← lintegral_biUnion_finset (fun q _ q' _ h ↦ Disjoint.preimage _ (by simpa using h))
    fun q _ ↦ hmeas q]
  exact setLIntegral_le_lintegral _ _

variable [SeparableSpace G]

/-- Pushing forward a left-invariant measure `μ` on a separable group with separately continuous
multiplication along the quotient map `G → G ⧸ J` by an open subgroup `J` yields
`μ J • Measure.count`. -/
@[to_additive /-- Pushing forward a left-invariant measure `μ` on a separable additive group with
separately continuous addition along the quotient map `G → G ⧸ J` by an open additive subgroup `J`
yields `μ J • Measure.count`. -/]
theorem Measure.map_quotientGroup_mk_of_isOpen (μ : Measure G) [μ.IsMulLeftInvariant]
    (hJ : IsOpen (J : Set G)) [MeasurableSpace (G ⧸ J)] [DiscreteMeasurableSpace (G ⧸ J)] :
    μ.map (QuotientGroup.mk : G → G ⧸ J) = μ J • Measure.count := by
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  refine Measure.ext_of_singleton fun q ↦ ?_
  rw [Measure.map_apply hmk (measurableSet_singleton _),
    measure_preimage_quotientGroup_mk_singleton, smul_apply, Measure.count_singleton, smul_eq_mul,
    mul_one]

variable {μ : Measure G} [μ.IsMulLeftInvariant]

/-- The Lebesgue integral over `G` of a function factoring through the discrete quotient `G ⧸ J`
by an open subgroup `J` equals `μ J * ∑' q : G ⧸ J, f q`. -/
@[to_additive /-- The Lebesgue integral over `G` of a function factoring through the discrete
quotient `G ⧸ J` by an open additive subgroup `J` equals `μ J * ∑' q : G ⧸ J, f q`. -/]
theorem lintegral_comp_quotientGroup_mk_of_isOpen (hJ : IsOpen (J : Set G)) (f : G ⧸ J → ℝ≥0∞) :
    ∫⁻ y : G, f (y : G ⧸ J) ∂μ = μ J * ∑' q : G ⧸ J, f q := by
  let _ : MeasurableSpace (G ⧸ J) := ⊤
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  rw [← lintegral_map (f := f) measurable_from_top hmk, μ.map_quotientGroup_mk_of_isOpen hJ,
    lintegral_smul_measure, lintegral_count, smul_eq_mul]

/-- The Lebesgue integral over `G` of a right-`J`-invariant function `f : G → ℝ≥0∞` equals
`μ J * ∑' q : G ⧸ J, f q.out`. -/
@[to_additive lintegral_eq_mul_tsum_quotientAddGroup_of_isOpen
  /-- The Lebesgue integral over `G` of a right-`J`-invariant function `f : G → ℝ≥0∞`
  equals `μ J * ∑' q : G ⧸ J, f q.out`. -/]
theorem lintegral_eq_mul_tsum_quotientGroup_of_isOpen (hJ : IsOpen (J : Set G)) {f : G → ℝ≥0∞}
    (hf : ∀ y : G, ∀ k ∈ J, f (y * k) = f y) :
    ∫⁻ y : G, f y ∂μ = μ J * ∑' q : G ⧸ J, f q.out := by
  simpa only [QuotientGroup.apply_out_mk hf] using
    lintegral_comp_quotientGroup_mk_of_isOpen (μ := μ) hJ (fun q : G ⧸ J ↦ f q.out)

end QuotientPushforward

/-! ### Bochner integration on discrete quotients by open subgroups -/

section QuotientBochner

variable {G E : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]
  [SeparableSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  {μ : Measure G} [μ.IsMulLeftInvariant] {J : Subgroup G} [NormedAddCommGroup E]

/-- When `J` is an open subgroup with `0 < μ J < ⊤`, a function `f ∘ QuotientGroup.mk` on `G` is
integrable with respect to a left-invariant measure `μ` if and only if `q ↦ ‖f q‖` is summable. -/
@[to_additive /-- When `J` is an open additive subgroup with `0 < μ J < ⊤`, a function
`f ∘ QuotientAddGroup.mk` on `G` is integrable with respect to a left-invariant measure `μ` if and
only if `q ↦ ‖f q‖` is summable. -/]
theorem integrable_comp_quotientGroup_mk_iff (hJ : IsOpen (J : Set G))
    (h0 : μ J ≠ 0) (htop : μ J ≠ ⊤) (f : G ⧸ J → E) :
    Integrable (fun y : G ↦ f (y : G ⧸ J)) μ ↔ Summable fun q : G ⧸ J ↦ ‖f q‖ := by
  let _ : MeasurableSpace (G ⧸ J) := ⊤
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  rw [← Function.comp_def f QuotientGroup.mk,
    ← integrable_map_measure (StronglyMeasurable.of_discrete.aestronglyMeasurable)
      hmk.aemeasurable,
    μ.map_quotientGroup_mk_of_isOpen hJ, integrable_smul_measure h0 htop, integrable_count_iff]

/-- The Bochner integral over `G` of a function factoring through the discrete quotient `G ⧸ J`
by an open subgroup `J` equals `μ.real J • ∫ q : G ⧸ J, f q ∂Measure.count`. -/
@[to_additive integral_comp_quotientAddGroup_mk_eq_smul_integral_count
  /-- The Bochner integral over `G` of a function factoring through the discrete
  quotient `G ⧸ J` by an open additive subgroup `J` equals
  `μ.real J • ∫ q : G ⧸ J, f q ∂Measure.count`. -/]
theorem integral_comp_quotientGroup_mk_eq_smul_integral_count [NormedSpace ℝ E]
    (hJ : IsOpen (J : Set G)) [MeasurableSpace (G ⧸ J)] [DiscreteMeasurableSpace (G ⧸ J)]
    (f : G ⧸ J → E) :
    ∫ y : G, f (y : G ⧸ J) ∂μ = μ.real J • ∫ q : G ⧸ J, f q ∂Measure.count := by
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  have hmk : Measurable (QuotientGroup.mk : G → G ⧸ J) :=
    measurable_quotientGroup_mk_of_isOpen hJ
  rw [← integral_map hmk.aemeasurable StronglyMeasurable.of_discrete.aestronglyMeasurable,
    μ.map_quotientGroup_mk_of_isOpen hJ, integral_smul_measure, measureReal_def]

/-- The Bochner integral over `G` of an absolutely summable function factoring through the discrete
quotient `G ⧸ J` by an open subgroup `J` equals `μ.real J • ∑' q : G ⧸ J, f q`, for any real
Banach space `E`. -/
@[to_additive /-- The Bochner integral over `G` of an absolutely summable function factoring
through the discrete quotient `G ⧸ J` by an open additive subgroup `J` equals
`μ.real J • ∑' q : G ⧸ J, f q`, for any real Banach space `E`. -/]
theorem integral_comp_quotientGroup_mk_of_summable_norm [NormedSpace ℝ E] [CompleteSpace E]
    (hJ : IsOpen (J : Set G)) {f : G ⧸ J → E} (hf : Summable fun q : G ⧸ J ↦ ‖f q‖) :
    ∫ y : G, f (y : G ⧸ J) ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by
  let _ : MeasurableSpace (G ⧸ J) := ⊤
  have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
  rw [integral_comp_quotientGroup_mk_eq_smul_integral_count hJ f]
  simpa using congrArg (μ.real J • ·) (integral_countable (integrable_count_iff.2 hf))

/-- The Bochner integral over `G` of a function factoring through the discrete quotient `G ⧸ J`
by an open subgroup `J` into a finite-dimensional real normed space `E` equals
`μ.real J • ∑' q : G ⧸ J, f q`. If the sum fails to converge or `μ J = ⊤`, both sides are `0`. -/
@[to_additive /-- The Bochner integral over `G` of a function factoring through the discrete
quotient `G ⧸ J` by an open additive subgroup `J` into a finite-dimensional real normed space `E`
equals `μ.real J • ∑' q : G ⧸ J, f q`. If the sum fails to converge or `μ J = ⊤`, both sides are
`0`. -/]
theorem integral_comp_quotientGroup_mk_of_isOpen [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hJ : IsOpen (J : Set G)) (f : G ⧸ J → E) :
    ∫ y : G, f (y : G ⧸ J) ∂μ = μ.real J • ∑' q : G ⧸ J, f q := by
  by_cases hf : Summable fun q : G ⧸ J ↦ ‖f q‖
  · exact integral_comp_quotientGroup_mk_of_summable_norm hJ hf
  · let _ : MeasurableSpace (G ⧸ J) := ⊤
    have : Countable (G ⧸ J) := QuotientGroup.countable_of_isOpen hJ
    rw [integral_comp_quotientGroup_mk_eq_smul_integral_count hJ f,
      integral_undef (mt integrable_count_iff.1 hf),
      tsum_eq_zero_of_not_summable (mt summable_norm_iff.2 hf), smul_zero]

/-- The Bochner integral over `G` of a right-`J`-invariant function `f : G → E` into a
finite-dimensional real normed space `E` equals `μ.real J • ∑' q : G ⧸ J, f q.out`.
Compare `OpenSubgroup.integral_eq_measureReal_smul_sum` for the case of finitely many supporting
cosets. -/
@[to_additive integral_eq_measureReal_smul_tsum_quotientAddGroup_of_isOpen
  /-- The Bochner integral over `G` of a right-`J`-invariant function `f : G → E` into a
  finite-dimensional real normed space `E` equals `μ.real J • ∑' q : G ⧸ J, f q.out`. -/]
theorem integral_eq_measureReal_smul_tsum_quotientGroup_of_isOpen [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hJ : IsOpen (J : Set G)) {f : G → E}
    (hf : ∀ y : G, ∀ k ∈ J, f (y * k) = f y) :
    ∫ y : G, f y ∂μ = μ.real J • ∑' q : G ⧸ J, f q.out := by
  simpa only [QuotientGroup.apply_out_mk hf] using
    integral_comp_quotientGroup_mk_of_isOpen (μ := μ) hJ (fun q : G ⧸ J ↦ f q.out)

/-- The Bochner integral over `G` of a function factoring through the discrete quotient `G ⧸ J`
by an open subgroup `J`, against `μ` weighted by a function `ψ ≥ 0` on `G ⧸ J` that vanishes off a
finite set `T`, equals `μ.real J • ∑ q ∈ T, ψ q • f q`. -/
@[to_additive integral_withDensity_comp_quotientAddGroup_mk_eq_smul_sum
  /-- The Bochner integral over `G` of a function factoring through the discrete
quotient `G ⧸ J` by an open additive subgroup `J`, against `μ` weighted by a function `ψ ≥ 0` on
`G ⧸ J` that vanishes off a finite set `T`, equals `μ.real J • ∑ q ∈ T, ψ q • f q`. -/]
theorem integral_withDensity_comp_quotientGroup_mk_eq_smul_sum [NormedSpace ℝ E]
    [CompleteSpace E] (hJ : IsOpen (J : Set G)) {T : Finset (G ⧸ J)} {ψ : G ⧸ J → ℝ≥0}
    (hψ : ∀ q ∉ T, ψ q = 0) (f : G ⧸ J → E) :
    ∫ y : G, f (y : G ⧸ J) ∂μ.withDensity (fun y ↦ (ψ (y : G ⧸ J) : ℝ≥0∞)) =
      μ.real J • ∑ q ∈ T, ψ q • f q := by
  let _ : MeasurableSpace (G ⧸ J) := ⊤
  have hψm : Measurable fun y : G ↦ ψ (y : G ⧸ J) :=
    (show Measurable ψ from fun _ _ ↦ MeasurableSpace.measurableSet_top).comp
      (measurable_quotientGroup_mk_of_isOpen hJ)
  rw [integral_withDensity_eq_integral_smul hψm,
    integral_comp_quotientGroup_mk_of_summable_norm (f := fun q ↦ ψ q • f q) hJ
      (summable_of_ne_finset_zero (s := T) fun q hq ↦ by simp [hψ q hq]),
    tsum_eq_sum (s := T) fun q hq ↦ by rw [hψ q hq, zero_smul]]

end QuotientBochner

end MeasureTheory
