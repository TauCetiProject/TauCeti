/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
public import Mathlib.MeasureTheory.Function.Holder
public import TauCeti.MeasureTheory.Function.Lp.One
public import TauCeti.MeasureTheory.Function.SimpleFunc.Dense
import TauCeti.Algebra.BigOperators.Group.Finset.Indicator
import TauCeti.MeasureTheory.Function.LpSeminorm.DisjointSum
import TauCeti.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Indicator classes in `Lᵖ`

The class `MeasureTheory.indicatorConstLp p hs hμs c` of `s.indicator fun _ => c` is linear in the
constant `c`: Mathlib provides additivity, `MeasureTheory.indicatorConstLp_add`, and this file adds
compatibility with scalar multiplication, bundling both as the linear map
`TauCeti.indicatorConstLpₗ`. Together with the norm formula
`MeasureTheory.norm_indicatorConstLp`, this makes `c ↦ indicatorConstLp p hs hμs c` a bounded
linear map, so closed subspaces of `Lᵖ` can be tested on indicator classes of a dense set of
constants. When `μ s` is positive this map multiplies distances by `μ(s) ^ (1 / p)`, so it embeds
the constants into `Lᵖ`. Conversely, for a fixed nonzero constant, indicator classes on sets of
finite measure that are close in `Lᵖ` come from sets whose symmetric difference has small
measure; this holds for every `p ≠ 0`, including `p = ∞`.

For finite exponents, the `Lᵖ` seminorm of a fixed `Lᵖ` function on sets whose measure tends to
zero tends to zero (`MeasureTheory.MemLp.tendsto_eLpNorm_restrict_of_tendsto_measure`), for any
`p < ∞` and any `ContinuousENorm` codomain, so for `1 ≤ p < ∞` cutting the function off to varying
sets is continuous when the measures of their symmetric differences tend to zero
(`MeasureTheory.MemLp.tendsto_toLp_indicator`). The ambient measure need not be finite.

Indicator classes of pairwise disjoint sets of finite measure span a weighted finite `ℓᵖ`
space inside `Lᵖ`, `0 < p < ∞`: the norm of
`∑ i, indicatorConstLp p (hs i) (hμs i) (c i)` is `(∑ i, μ(s i) * ‖c i‖ ^ p) ^ (1 / p)`. An
`Lᵖ` class represented by `φ ∘ G` for a simple function `G` is the sum of the indicator classes
of the fibres of `G` with constants `φ w`. For every exponent, the indicator classes of a fixed
nonzero constant on pairwise disjoint sets of finite positive measure are linearly independent, so
infinitely many such sets make `Lᵖ` infinite-dimensional.

For finite exponents, the indicator classes of the partial unions of a sequence of sets converge
to the indicator class of the union when the union has finite measure. Hence a closed additive
submonoid of `Lᵖ` containing the indicator classes of a pairwise disjoint sequence contains the
indicator class of its union. The indicator maps `c ↦ indicatorConstLp p hs hμs c` of two sets
differ in operator norm by at most `μ(s ∆ t) ^ (1 / p)`, so for finite exponents they are even
countably additive in operator norm.

In `L∞` the indicator of any measurable set is essentially bounded, whatever its measure. The
class `TauCeti.linftyIndicator μ R s hs` of `1_s` in `Lp R ∞ μ` (for any normed additive group `R`
with `1`) therefore needs no finiteness of `μ s`, unlike `indicatorConstLp`. It is additive on
disjoint sets, nonnegative when `0 ≤ (1 : R)`, vanishes on null sets (and conversely when `1 ≠ 0`),
identifies sets up to almost-everywhere equality, and equals the constant one at `univ`. For any
scalar action on `Lᵖ`, multiplying by `linftyIndicator μ 𝕜 s hs` is the indicator cutoff, both
almost everywhere and as a `MemLp.toLp` class; on constant indicator classes it intersects the
supporting sets.

## Main declarations

* `TauCeti.indicatorConstLp_eq_zero_iff`: an `Lᵖ` constant indicator class vanishes if and only if
  the set has measure zero or the constant is zero.
* `TauCeti.indicatorConstLp_congr_ae`: indicator classes of almost everywhere equal sets are equal.
* `TauCeti.memLp_indicator_const_iff`: for `p < ∞`, the indicator of a set with a constant value
  is in `Lᵖ` if and only if the constant is zero or the set has finite measure.
* `TauCeti.eNorm_indicatorConstLp`, `TauCeti.eNorm_indicatorConstLp'`: the indicator class `c 𝟙_s`
  has extended norm `‖c‖ μ(s)^(1/p)` (for `0 < p < ∞`, or for `p ≠ 0` when `μ s ≠ 0`);
  `TauCeti.eNorm_indicatorConstLp_one` is the case `p = 1`.
* `TauCeti.dist_indicatorConstLp_eq_dist_mul`: on a measurable set `s` of finite positive measure,
  the indicator classes of `a` and `b` are at distance `‖a - b‖ μ(s) ^ (1 / p)`.
* `TauCeti.eLpNorm_indicatorConstLp_comp`, `TauCeti.eLpNorm_indicatorConstLp_comp'`,
  `TauCeti.eLpNorm_indicatorConstLp_comp_le_mul_iff`: postcomposition with `indicatorConstLp`
  scales every `L^q` seminorm by `μ(s)^(1/p)` on any measure space.
* `TauCeti.exists_measure_symmDiff_lt_of_dist_indicatorConstLp_lt`: indicator classes of a fixed
  nonzero constant that are close in `Lᵖ` come from sets with small symmetric difference.
* `TauCeti.indicatorConstLp_smul`: the indicator class of `a • c` is `a` times that of `c`.
* `TauCeti.indicatorConstLp_eq_smul_one`: a scalar indicator class `c 𝟙_s` is `c • 𝟙_s`.
* `TauCeti.indicatorConstLpₗ`: the indicator class `indicatorConstLp p hs hμs c` as a linear map
  in `c`.
* `TauCeti.indicatorConstLpL`: the same map `c ↦ indicatorConstLp p hs hμs c` as a continuous
  linear map.
* `ContinuousLinearMap.norm_comp_indicatorConstLpL_le`: for a continuous linear map `T` on `Lᵖ`,
  the map `c ↦ T (1_s c)` has norm at most `‖T‖ μ(s) ^ (1 / p)`.
* `TauCeti.norm_indicatorConstLpL_sub_le`: the indicator maps of two sets differ in operator norm
  by at most `μ(s ∆ t) ^ (1 / p)`.
* `TauCeti.hasSum_indicatorConstLpL`: for a finite exponent, the indicator maps of countably many
  pairwise disjoint sets sum in operator norm to the indicator map of their union.
* `MeasureTheory.MemLp.toLp_indicator_eq_indicatorConstLp`: the cut-off to `s` of a function that is
  a.e. equal to a constant `c` on `s` is the indicator class of `c`.
* `TauCeti.integral_comp_sum_indicatorConstLp`, `TauCeti.norm_sum_indicatorConstLp`,
  `TauCeti.eNorm_sum_indicatorConstLp`: the integral of `φ` along, and the `Lᵖ` norm and extended
  norm (`0 < p < ∞`) of, a sum of indicator classes of pairwise disjoint sets, with the `L¹` case
  `TauCeti.norm_sum_indicatorConstLp_one`;
  `TauCeti.norm_sum_indicatorConstLp_le` bounds the `Lᵖ` norm of such a sum.
* `TauCeti.eNorm_sum_indicatorConstLp_eq_eLpNorm`,
  `TauCeti.eLpNorm_mul_eNorm_sum_indicatorConstLp`: for every
  exponent, the extended norm of a sum of indicator classes of pairwise disjoint sets is the `Lᵖ`
  seminorm of the cell function of the norms of the constants, and the mixed seminorms of
  `Lᵖ`-valued cell functions can be taken in either order.
* `TauCeti.linearIndependent_indicatorConstLp`,
  `TauCeti.not_finiteDimensional_Lp_of_pairwise_disjoint`: indicator classes of disjoint sets of
  finite positive measure are linearly independent, and infinitely many of them make `Lᵖ`
  infinite-dimensional.
* `TauCeti.norm_toLp_smul_eq_norm_sum_indicatorConstLp`,
  `TauCeti.norm_sum_indicatorConstLp_smul_le`: rescaling the constants by `μ(s i) ^ (1 / p)`
  compares the `Lᵖ` norm of a sum of indicator classes of pairwise disjoint sets with an `ℓᵖ` norm.
* `TauCeti.tendsto_indicatorConstLp_of_monotone`: for a finite exponent, the indicator classes of
  an increasing family of measurable sets converge to the class of their union of finite measure.
* `TauCeti.indicatorConstLp_sdiff`, `TauCeti.sum_indicatorConstLp`,
  `TauCeti.hasSum_indicatorConstLp`: indicator classes are subtractive, finitely additive, and for a
  finite exponent countably additive on pairwise disjoint sets whose union has finite measure.
* `TauCeti.eq_sum_indicatorConstLp_fiber`: an `Lᵖ` class represented by `φ ∘ G`, for a simple
  function `G`, as a sum of indicator classes of the fibres of `G`.
* `TauCeti.eq_zero_of_sum_indicatorConstLp_eq_zero`: if a sum of indicator classes of pairwise
  disjoint sets vanishes in `Lᵖ`, then so does its constant on every set of positive measure.
* `TauCeti.indicatorConstLp_iUnion_mem`: for `p < ∞`, a closed additive submonoid of `Lᵖ`
  containing the indicator classes of a countable pairwise disjoint family of sets contains that
  of their union.
* `MeasureTheory.SimpleFunc.memLp_indicator`, `MeasureTheory.SimpleFunc.integrable_indicator`: a
  simple function cut off to a null-measurable set of finite measure lies in every `Lᵖ`.
* `TauCeti.linftyIndicator μ R s hs`: the class in `Lp R ∞ μ` of the indicator of a measurable set.
* `MeasureTheory.SimpleFunc.toLpTop_piecewise_const_zero`: the class of a simple function
  `c • 1_s` is `c • linftyIndicator μ R s hs`.
* `ContinuousLinearMap.ext_indicatorConstLp`,
  `ContinuousLinearMap.eq_zero_of_apply_indicatorConstLp`: continuous semilinear maps out of `Lᵖ`,
  `p ≠ ∞`, are determined by their values on all finite-measure constant indicator classes.
* `LinearIsometry.ext_indicatorConstLp`: the same for linear isometries out of `Lᵖ`, `p ≠ ∞`.
* `ContinuousLinearMap.compLp_indicatorConstLp`: postcomposition with a continuous linear map
  sends the indicator class of `c` to that of its image.
* `ContinuousLinearMap.eNorm_apply_indicatorConstLp_le`: a continuous linear map `T` out of `Lᵖ`
  sends `c 𝟙_s` to a vector of norm at most `‖T‖ ‖c‖ μ(s)^(1/p)`.
  `ContinuousLinearMap.eNorm_apply_indicatorConstLp_one_le` is the case of scalar `L¹` and `c = 1`.
* `ContinuousLinearMap.ext_indicatorConstLp_singleton`,
  `ContinuousLinearMap.eq_zero_of_apply_indicatorConstLp_singleton`: continuous semilinear maps out
  of counting-measure `Lᵖ`, `p ≠ ∞`, are determined by their values on singleton-supported vectors.
* `ContinuousLinearMap.lpPairing_eq_of_apply_indicatorConstLp_eq`: a continuous linear map out of
  `Lᵖ`, `p ≠ ∞`, given on indicator classes by integration against `g ∈ L^q` through a bilinear
  map `B` is the integral pairing `B.lpPairing` with `g`.
* `LinearMap.ext_linftyIndicator`: a continuous semilinear map out of `Lp R ∞ μ`, for a proper
  normed ring `R`, is determined by its values at the classes `linftyIndicator μ R s hs`.
* `PositiveLinearMap.ext_linftyIndicator`: the same for positive linear functionals on real `L∞`,
  which are automatically continuous.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace TauCeti

section Zero

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]

/-- An `Lᵖ` constant indicator class vanishes if and only if either the set has measure zero or
the constant is zero. -/
@[simp]
theorem indicatorConstLp_eq_zero_iff {s : Set α} {hs : MeasurableSet s} {hμs : μ s ≠ ∞} {c : E} :
    indicatorConstLp p hs hμs c = 0 ↔ μ s = 0 ∨ c = 0 := by
  by_cases hc : c = 0
  · simp only [hc, or_true, iff_true]
    exact Lp.ext <| indicatorConstLp_coeFn.trans <|
      (Filter.EventuallyEq.of_eq (by ext x; simp : s.indicator (fun _ ↦ (0 : E)) = 0)).trans
        (Lp.coeFn_zero E p μ).symm
  · simp only [hc, or_false, ← indicatorConstLp_empty (p := p) (μ := μ) (c := c),
      indicatorConstLp_inj hs hμs .empty (by simp) hc, ae_eq_empty]

/-- Indicator classes of almost everywhere equal sets are equal. -/
theorem indicatorConstLp_congr_ae {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) (hst : s =ᵐ[μ] t) (c : E) :
    indicatorConstLp p hs hμs c = indicatorConstLp p ht hμt c :=
  Lp.ext <| indicatorConstLp_coeFn.trans <|
    (indicator_ae_eq_of_ae_eq_set hst).trans indicatorConstLp_coeFn.symm

/-- For an exponent `p < ∞`, the indicator of a set with a constant value is in `Lᵖ` if and only
if the constant is zero or the set has finite measure. -/
theorem memLp_indicator_const_iff {s : Set α} (hs : NullMeasurableSet s μ)
    (hp : p ≠ ∞) {c : E} : MemLp (s.indicator fun _ ↦ c) p μ ↔ c = 0 ∨ μ s ≠ ∞ := by
  refine ⟨fun h ↦ or_iff_not_imp_left.2 fun hc hμs ↦ ?_, memLp_indicator_const p hs c⟩
  rcases eq_or_ne p 0 with rfl | hp0
  · have hsupp : Function.support (fun x ↦ ‖s.indicator (fun _ ↦ c) x‖ₑ) = s := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx, hc]
    have hlt := h.measure_support_lt_top
    rw [hsupp, hμs] at hlt
    exact lt_irrefl _ hlt
  · have := h.eLpNorm_lt_top
    rw [eLpNorm_indicator_const hs hp0 hp, hμs,
      ENNReal.top_rpow_of_pos (by simp [ENNReal.toReal_pos hp0 hp]),
      ENNReal.mul_top (eNorm_ne_zero.2 hc)] at this
    exact lt_irrefl _ this

/-- For an exponent `0 < p < ∞`, the extended norm of the indicator class `c 𝟙_s` in `Lᵖ` is
`‖c‖ μ(s)^(1/p)`. -/
theorem eNorm_indicatorConstLp (hp0 : p ≠ 0) (hp : p ≠ ∞) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (c : E) :
    ‖indicatorConstLp p hs hμs c‖ₑ = ‖c‖ₑ * μ s ^ (1 / p.toReal) := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
    eLpNorm_indicator_const hs.nullMeasurableSet hp0 hp]

/-- For an exponent `p ≠ 0` and a set `s` of positive finite measure, the extended norm of the
indicator class `c 𝟙_s` in `Lᵖ` is `‖c‖ μ(s)^(1/p)`. This includes `p = ∞`. -/
theorem eNorm_indicatorConstLp' (hp0 : p ≠ 0) {s : Set α} (hs : MeasurableSet s)
    (hμs : μ s ≠ ∞) (hμs0 : μ s ≠ 0) (c : E) :
    ‖indicatorConstLp p hs hμs c‖ₑ = ‖c‖ₑ * μ s ^ (1 / p.toReal) := by
  rw [Lp.eNorm_def, eLpNorm_congr_ae indicatorConstLp_coeFn,
    eLpNorm_indicator_const' hs.nullMeasurableSet hμs0 hp0]

/-- The extended norm of the indicator class `c 𝟙_s` in `L¹` is `‖c‖ μ(s)`. -/
theorem eNorm_indicatorConstLp_one {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E) :
    ‖indicatorConstLp 1 hs hμs c‖ₑ = ‖c‖ₑ * μ s := by
  simpa using eNorm_indicatorConstLp one_ne_zero ENNReal.one_ne_top hs hμs c

end Zero

section Distance

open scoped symmDiff

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  {s : Set α}

/-- For `p ≠ 0` and a measurable set `s` of finite positive measure, the indicator classes of two
constants on `s` are at distance `‖a - b‖ μ(s) ^ (1 / p)` in `Lᵖ`. -/
theorem dist_indicatorConstLp_eq_dist_mul (hp0 : p ≠ 0) (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (hμs0 : μ s ≠ 0) (a b : E) :
    dist (indicatorConstLp p hs hμs a) (indicatorConstLp p hs hμs b) =
      dist a b * μ.real s ^ (1 / p.toReal) := by
  rw [Lp.dist_eq_norm, neg_add_eq_sub, indicatorConstLp_sub, norm_indicatorConstLp' hp0 hμs0,
    dist_comm, dist_eq_norm]

/-- Postcomposition with a constant-indicator map of a positive finite-mass set scales every
`L^q` seminorm on any measure space by `μ(s) ^ (1 / p)`, for all `1 ≤ p ≤ ∞`. -/
theorem eLpNorm_indicatorConstLp_comp' [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {q : ℝ≥0∞} (hs : MeasurableSet s) (hμs0 : μ s ≠ 0) (hμs : μ s ≠ ∞)
    (f : Ω → E) :
    eLpNorm (fun ω ↦ indicatorConstLp p hs hμs (f ω)) q μ₀ =
      μ s ^ (1 / p.toReal) * eLpNorm f q μ₀ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hpos : 0 < μ.real s ^ (1 / p.toReal) :=
    Real.rpow_pos_of_pos (ENNReal.toReal_pos hμs0 hμs) _
  let c : NNReal := Real.toNNReal (μ.real s ^ (1 / p.toReal))
  have hc : (c : ℝ) = μ.real s ^ (1 / p.toReal) := Real.coe_toNNReal _ hpos.le
  have hlip : LipschitzWith c (indicatorConstLp (μ := μ) p hs hμs : E → Lp E p μ) :=
    lipschitzWith_iff_dist_le_mul.2 fun a b ↦ by
      rw [dist_indicatorConstLp_eq_dist_mul hp0 hs hμs hμs0, hc, mul_comm]
  have hanti : AntilipschitzWith c⁻¹ (indicatorConstLp (μ := μ) p hs hμs : E → Lp E p μ) :=
    antilipschitzWith_iff_le_mul_dist.2 fun a b ↦ by
      rw [dist_indicatorConstLp_eq_dist_mul hp0 hs hμs hμs0, NNReal.coe_inv, hc,
        mul_comm (dist a b), ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
  have hae : AEStronglyMeasurable (fun ω ↦ indicatorConstLp p hs hμs (f ω)) μ₀ ↔
      AEStronglyMeasurable f μ₀ :=
    (hanti.isUniformEmbedding hlip.uniformContinuous).isEmbedding.aestronglyMeasurable_comp_iff
  by_cases hf : AEStronglyMeasurable f μ₀
  · rw [← eLpNorm_eNorm _ (hae.2 hf)]
    simp only [eNorm_indicatorConstLp' hp0 hs hμs hμs0, mul_comm _ (μ s ^ (1 / p.toReal))]
    rw [eLpNorm_const_mul_ennreal hf.eNorm.aestronglyMeasurable, eLpNorm_eNorm _ hf]
  · rw [eLpNorm_of_not_aestronglyMeasurable (mt hae.1 hf), eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμs0) hμs).ne']

/-- Postcomposition with a constant-indicator map scales every `L^q` seminorm on any measure space
by the norm factor of the indicator, for `1 ≤ p < ∞`. -/
theorem eLpNorm_indicatorConstLp_comp [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {q : ℝ≥0∞} (hp : p ≠ ∞) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (f : Ω → E) :
    eLpNorm (fun ω ↦ indicatorConstLp p hs hμs (f ω)) q μ₀ =
      μ s ^ (1 / p.toReal) * eLpNorm f q μ₀ := by
  rcases eq_or_ne (μ s) 0 with h0 | h0
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
    have hfun : (fun ω ↦ indicatorConstLp p hs hμs (f ω)) = 0 := by
      funext ω
      exact indicatorConstLp_eq_zero_iff.2 (.inl h0)
    rw [hfun, eLpNorm_zero, h0,
      ENNReal.zero_rpow_of_pos (one_div_pos.2 (ENNReal.toReal_pos hp0 hp)), zero_mul]
  · exact eLpNorm_indicatorConstLp_comp' hs h0 hμs f

/-- A positive finite-mass constant indicator preserves seminorm bounds on any measure space, for
all `1 ≤ p ≤ ∞`: its common norm factor cancels. -/
theorem eLpNorm_indicatorConstLp_comp_le_mul_iff [Fact (1 ≤ p)] {Ω : Type*} [MeasurableSpace Ω]
    {μ₀ : Measure Ω} {q : ℝ≥0∞} (hs : MeasurableSet s) (hμs0 : μ s ≠ 0) (hμs : μ s ≠ ∞)
    (f g : Ω → E) (C : ℝ≥0∞) :
    eLpNorm (fun ω ↦ indicatorConstLp p hs hμs (f ω)) q μ₀ ≤
        C * eLpNorm (fun ω ↦ indicatorConstLp p hs hμs (g ω)) q μ₀ ↔
      eLpNorm f q μ₀ ≤ C * eLpNorm g q μ₀ := by
  rw [eLpNorm_indicatorConstLp_comp' hs hμs0 hμs,
    eLpNorm_indicatorConstLp_comp' hs hμs0 hμs, mul_left_comm C]
  exact ENNReal.mul_le_mul_iff_right (ENNReal.rpow_pos (pos_iff_ne_zero.2 hμs0) hμs).ne'
    (ENNReal.rpow_ne_top_of_ne_zero hμs0 hμs)

/-- For `p ≠ 0` and a fixed nonzero constant `x`, indicator classes of `x` on measurable sets of
finite measure that are close in `Lᵖ` come from sets whose symmetric difference has small
measure. -/
theorem exists_measure_symmDiff_lt_of_dist_indicatorConstLp_lt (hp0 : p ≠ 0) {x : E} (hx : x ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ ⦃s t : Set α⦄ (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (ht : MeasurableSet t)
      (hμt : μ t ≠ ∞), dist (indicatorConstLp p hs hμs x) (indicatorConstLp p ht hμt x) < δ →
        μ (s ∆ t) < ENNReal.ofReal ε := by
  refine ⟨‖x‖ * ε ^ (1 / p.toReal), by positivity, fun s t hs hμs ht hμt h ↦ ?_⟩
  by_cases h0 : μ (s ∆ t) = 0
  · rw [h0]
    exact ENNReal.ofReal_pos.2 hε
  rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp' hp0 h0] at h
  have h' := lt_of_mul_lt_mul_left h (norm_nonneg x)
  rcases (ENNReal.toReal_nonneg (a := p)).eq_or_lt with hp | hp
  · simp [← hp] at h'
  · rw [ENNReal.lt_ofReal_iff_toReal_lt (measure_symmDiff_ne_top hμs hμt), ← measureReal_def]
    exact (Real.rpow_lt_rpow_iff measureReal_nonneg hε.le (by positivity)).1 h'

end Distance

section SMul

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {s : Set α}

/-- A version of `Set.indicator_const_smul` for `MeasureTheory.indicatorConstLp`. -/
theorem indicatorConstLp_smul (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (a : 𝕜) (c : E) :
    indicatorConstLp p hs hμs (a • c) = a • indicatorConstLp p hs hμs c := by
  refine Lp.ext ?_
  filter_upwards [indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := a • c),
    Lp.coeFn_smul a (indicatorConstLp p hs hμs c),
    indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hx : x ∈ s <;> simp [hx]

/-- A scalar indicator class `c 𝟙_s` is `c` times the indicator class `𝟙_s`. -/
theorem indicatorConstLp_eq_smul_one (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : 𝕜) :
    indicatorConstLp p hs hμs c = c • indicatorConstLp p hs hμs (1 : 𝕜) := by
  rw [← indicatorConstLp_smul, smul_eq_mul, mul_one]

variable (𝕜 p) in
/-- `MeasureTheory.indicatorConstLp` as a linear map in the constant. -/
@[expose, simps]
noncomputable def indicatorConstLpₗ (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    E →ₗ[𝕜] Lp E p μ where
  toFun := indicatorConstLp p hs hμs
  map_add' _ _ := indicatorConstLp_add.symm
  map_smul' := indicatorConstLp_smul hs hμs

variable (𝕜 p) in
/-- `TauCeti.indicatorConstLpₗ` as a continuous linear map from the constants to `Lᵖ`. Its norm
is at most `μ(s) ^ (1 / p)`, by `MeasureTheory.norm_indicatorConstLp_le`. -/
noncomputable def indicatorConstLpL [Fact (1 ≤ p)] (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    E →L[𝕜] Lp E p μ :=
  (indicatorConstLpₗ 𝕜 p hs hμs).mkContinuous (μ.real s ^ (1 / p.toReal)) fun c ↦
    (norm_indicatorConstLp_le (hs := hs) (hμs := hμs) (c := c)).trans_eq (mul_comm _ _)

/-- `TauCeti.indicatorConstLpL` sends a constant to its indicator class. -/
@[simp]
theorem indicatorConstLpL_apply [Fact (1 ≤ p)] (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E) :
    indicatorConstLpL 𝕜 p hs hμs c = indicatorConstLp p hs hμs c := by
  simp [indicatorConstLpL]

/-- Indicator maps of equal sets are equal; this transports the measurability and finiteness
proofs. -/
theorem indicatorConstLpL_congr [Fact (1 ≤ p)] {s t : Set α} (hst : s = t) (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) :
    (indicatorConstLpL 𝕜 p hs hμs : E →L[𝕜] Lp E p μ) = indicatorConstLpL 𝕜 p ht hμt := by
  subst hst
  rfl

end SMul

section NormedField

variable {α 𝕜 E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {s : Set α}

variable (𝕜 E) in
/-- The operator norm of `TauCeti.indicatorConstLpL` is at most `μ(s) ^ (1 / p)`. -/
theorem norm_indicatorConstLpL_le [Fact (1 ≤ p)] (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ‖(indicatorConstLpL 𝕜 p hs hμs : E →L[𝕜] Lp E p μ)‖ ≤ μ.real s ^ (1 / p.toReal) :=
  LinearMap.mkContinuous_norm_le _ (Real.rpow_nonneg measureReal_nonneg _) _

/-- For a continuous linear map `T` on `Lᵖ`, the map `c ↦ T (1_s c)` on the constants has norm at
most `‖T‖ μ(s) ^ (1 / p)`. On an atom `s` this is the bound of the discussion of atomic measure
spaces before Proposition 1.3.3 of Hytönen, van Neerven, Veraar and Weis, *Analysis in Banach
Spaces*, Vol. I, as corrected in the authors' Volume I errata, entry for p. 39
(<https://fa.ewi.tudelft.nl/~neerven/ABS/errata-vol1.pdf>). -/
theorem _root_.ContinuousLinearMap.norm_comp_indicatorConstLpL_le {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [Fact (1 ≤ p)] (T : Lp E p μ →L[𝕜] F)
    (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ‖T.comp (indicatorConstLpL 𝕜 p hs hμs)‖ ≤ ‖T‖ * μ.real s ^ (1 / p.toReal) :=
  (T.opNorm_comp_le _).trans
    (mul_le_mul_of_nonneg_left (norm_indicatorConstLpL_le 𝕜 E hs hμs) (norm_nonneg T))

open scoped symmDiff in
/-- The indicator maps `c ↦ 𝟙_s c` of two sets of finite measure differ in operator norm by at
most `μ(s ∆ t) ^ (1 / p)`. -/
theorem norm_indicatorConstLpL_sub_le [Fact (1 ≤ p)] {s t : Set α} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμs : μ s ≠ ∞) (hμt : μ t ≠ ∞) :
    ‖(indicatorConstLpL 𝕜 p hs hμs - indicatorConstLpL 𝕜 p ht hμt : E →L[𝕜] Lp E p μ)‖ ≤
      μ.real (s ∆ t) ^ (1 / p.toReal) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg measureReal_nonneg _) fun c ↦ ?_
  rw [sub_apply, indicatorConstLpL_apply, indicatorConstLpL_apply,
    ← dist_eq_norm, dist_indicatorConstLp_eq_norm, mul_comm]
  exact norm_indicatorConstLp_le

end NormedField

section Operations

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]

/-- The indicator class of a difference `s \ t` with `t ⊆ s` is the difference of the indicator
classes. -/
theorem indicatorConstLp_sdiff {s t : Set α} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hμs : μ s ≠ ∞) (hts : t ⊆ s) (c : E) :
    indicatorConstLp p (hs.diff ht) (ne_top_of_le_ne_top hμs (measure_mono Set.sdiff_subset)) c =
      indicatorConstLp p hs hμs c -
        indicatorConstLp p ht (ne_top_of_le_ne_top hμs (measure_mono hts)) c := by
  rw [eq_sub_iff_add_eq, ← indicatorConstLp_disjoint_union _ _ _ _ Set.disjoint_sdiff_left]
  congr 1
  exact Set.sdiff_union_of_subset hts

section Disjoint

variable {ι : Type*} [Fintype ι] {s : ι → Set α}

/-- Integrating `φ` along a sum of indicator classes of pairwise disjoint sets of finite measure,
for a map `φ` vanishing at `0`, gives the sum of the values `φ (c i)` weighted by the measures of
the sets. -/
theorem integral_comp_sum_indicatorConstLp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [CompleteSpace F] (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) (c : ι → E) {φ : E → F} (hφ : φ 0 = 0) :
    ∫ x, φ ((∑ i, indicatorConstLp p (hs i) (hμs i) (c i)) x) ∂μ =
      ∑ i, μ.real (s i) • φ (c i) := by
  -- Almost everywhere, at most one of the indicator functions is nonzero.
  have hae : (fun x ↦ φ ((∑ i, indicatorConstLp p (hs i) (hμs i) (c i)) x)) =ᵐ[μ]
      fun x ↦ ∑ i, (s i).indicator (fun _ ↦ φ (c i)) x := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i ↦ indicatorConstLp p (hs i) (hμs i) (c i),
      ae_all_iff.2 fun i ↦ indicatorConstLp_coeFn (p := p) (hs := hs i) (hμs := hμs i)
        (c := c i)] with x h₁ h₂
    simp only [h₁, h₂]
    exact Finset.comp_sum_indicator hd c hφ x
  rw [integral_congr_ae hae, integral_finsetSum _ fun i _ ↦
    (integrableOn_const (hμs i)).integrable_indicator (hs i)]
  exact Finset.sum_congr rfl fun i _ ↦ integral_indicator_const _ (hs i)

/-- For `0 < p < ∞`, the `Lᵖ` norm of a sum of indicator classes of pairwise disjoint sets of
finite measure is `(∑ i, μ(s i) * ‖c i‖ ^ p) ^ (1 / p)`. -/
theorem norm_sum_indicatorConstLp (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint s)) (c : ι → E) :
    ‖∑ i, indicatorConstLp p (hs i) (hμs i) (c i)‖ =
      (∑ i, μ.real (s i) * ‖c i‖ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  have h := integral_comp_sum_indicatorConstLp (p := p) hs hμs hd c
    (φ := fun x ↦ ‖x‖ ^ p.toReal) (by simp [hp'.ne'])
  simp only [smul_eq_mul] at h
  rw [Lp.norm_def, (Lp.memLp _).eLpNorm_eq_integral_rpow_norm hp₀ hp, h,
    ENNReal.toReal_ofReal (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _),
    one_div]

/-- The extended norm of a sum of indicator classes of pairwise disjoint sets of finite measure is
the `Lᵖ` seminorm of the function equal to `‖c i‖ₑ` on `s i` and to `0` off their union. -/
theorem eNorm_sum_indicatorConstLp_eq_eLpNorm (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint s)) (c : ι → E) :
    ‖∑ i, indicatorConstLp p (hs i) (hμs i) (c i)‖ₑ =
      eLpNorm (fun a ↦ ∑ i, (s i).indicator (fun _ ↦ ‖c i‖ₑ) a) p μ := by
  have hae : ⇑(∑ i, indicatorConstLp p (hs i) (hμs i) (c i)) =ᵐ[μ]
      fun a ↦ ∑ i, (s i).indicator (fun _ ↦ c i) a := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        fun i ↦ indicatorConstLp p (hs i) (hμs i) (c i),
      ae_all_iff.2 fun i ↦ indicatorConstLp_coeFn (p := p) (hs := hs i) (hμs := hμs i)
        (c := c i)] with a h₁ h₂
    simp only [h₁, h₂]
  have hm : AEStronglyMeasurable (fun a ↦ ∑ i, (s i).indicator (fun _ ↦ c i) a) μ :=
    (Lp.aestronglyMeasurable _).congr hae
  rw [Lp.eNorm_def, eLpNorm_congr_ae hae, ← eLpNorm_eNorm _ hm]
  simp_rw [Finset.comp_sum_indicator hd c (φ := fun x ↦ ‖x‖ₑ) eNorm_zero]

/-- For `0 < p < ∞`, the extended `Lᵖ` norm of a sum of indicator classes of pairwise disjoint sets
of finite measure is `(∑ i, μ(s i) * ‖c i‖ₑ ^ p) ^ (1 / p)`. -/
theorem eNorm_sum_indicatorConstLp (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint s)) (c : ι → E) :
    ‖∑ i, indicatorConstLp p (hs i) (hμs i) (c i)‖ₑ =
      (∑ i, μ (s i) * ‖c i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  rw [eNorm_sum_indicatorConstLp_eq_eLpNorm hs hμs hd, eLpNorm_sum_indicator_const hp₀ hp hs hd,
    one_div]

/-- The `L¹` norm of a sum of indicator classes of pairwise disjoint sets of finite measure is the
sum of the norms of the constants, weighted by the measures of the sets. -/
theorem norm_sum_indicatorConstLp_one (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) (c : ι → E) :
    ‖∑ i, indicatorConstLp 1 (hs i) (hμs i) (c i)‖ = ∑ i, μ.real (s i) * ‖c i‖ := by
  simpa using norm_sum_indicatorConstLp one_ne_zero ENNReal.one_ne_top hs hμs hd c

/-- **Mixed seminorms of `Lᵖ`-valued cell functions.** For pairwise disjoint sets `s i` of finite
measure, a weight `w` and values `y i t` depending on a second variable, the `Lᵖ(ν)` seminorm in
`t` of `w t ‖∑ i, 𝟙_{s i} y i t‖_{Lᵖ(μ)}` is the `Lᵖ(μ)` seminorm of the cell function of the
`Lᵖ(ν)` seminorms of `t ↦ w t ‖y i t‖`. -/
theorem eLpNorm_mul_eNorm_sum_indicatorConstLp {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) {w : β → ℝ≥0∞} (hw : AEMeasurable w ν)
    {y : ι → β → E} (hy : ∀ i, AEStronglyMeasurable (y i) ν) :
    eLpNorm (fun t ↦ w t * ‖∑ i, indicatorConstLp p (hs i) (hμs i) (y i t)‖ₑ) p ν =
      eLpNorm (fun a ↦ ∑ i, (s i).indicator (fun _ ↦ eLpNorm (fun t ↦ w t * ‖y i t‖ₑ) p ν) a)
        p μ := by
  have h (t : β) : w t * ‖∑ i, indicatorConstLp p (hs i) (hμs i) (y i t)‖ₑ =
      eLpNorm (fun a ↦ ∑ i, (s i).indicator (fun _ ↦ w t * ‖y i t‖ₑ) a) p μ := by
    rw [eNorm_sum_indicatorConstLp_eq_eLpNorm hs hμs hd,
      ← eLpNorm_const_mul_ennreal (measurable_sum_indicator_const hs _).aestronglyMeasurable]
    congr 1 with a
    exact Finset.comp_sum_indicator hd _ (φ := (w t * ·)) (mul_zero _) a
  simp_rw [h]
  exact eLpNorm_eLpNorm_sum_indicator hs hd (fun i ↦ hw.mul (hy i).eNorm) p

/-- A sum of indicator classes `c i 𝟙_{s i}` of pairwise disjoint sets contained in a set `t` of
finite measure, with constants of norm at most `C`, has `Lᵖ` norm at most `C μ(t) ^ (1 / p)`. -/
theorem norm_sum_indicatorConstLp_le (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) {t : Set α} (ht : MeasurableSet t)
    (hμt : μ t ≠ ∞) (hst : ∀ i, s i ⊆ t) {c : ι → E} {C : ℝ} (hC : 0 ≤ C) (hc : ∀ i, ‖c i‖ ≤ C) :
    ‖∑ i, indicatorConstLp p (hs i) (hμs i) (c i)‖ ≤ C * μ.real t ^ (1 / p.toReal) := by
  calc ‖∑ i, indicatorConstLp p (hs i) (hμs i) (c i)‖
      ≤ ‖indicatorConstLp p ht hμt C‖ := by
        refine Lp.norm_le_norm_of_ae_le ?_
        filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
            fun i ↦ indicatorConstLp p (hs i) (hμs i) (c i),
          ae_all_iff.2 fun i ↦ indicatorConstLp_coeFn (p := p) (hs := hs i) (hμs := hμs i)
            (c := c i),
          indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt) (c := C)] with x h₁ h₂ h₃
        rw [h₁, h₃]
        simp only [h₂]
        by_cases hx : ∃ k, x ∈ s k
        · obtain ⟨k, hk⟩ := hx
          rw [Finset.sum_indicator_apply_of_mem (hd.set_pairwise _) (Finset.mem_univ k) hk]
          simpa [hst k hk, abs_of_nonneg hC] using hc k
        · simp only [not_exists] at hx
          simp [hx]
    _ ≤ C * μ.real t ^ (1 / p.toReal) := by
        simpa only [Real.norm_of_nonneg hC] using
          norm_indicatorConstLp_le (p := p) (hs := ht) (hμs := hμt) (c := C)

/-- For `0 < p < ∞` and pairwise disjoint sets `s i` of finite measure, rescaling each `y i` by a
scalar of norm `μ(s i) ^ (1 / p)` gives a family whose `ℓᵖ` norm is the `Lᵖ` norm of
`∑ i, 𝟙_{s i} y i`. -/
theorem norm_toLp_smul_eq_norm_sum_indicatorConstLp {𝕜 : Type*} [Norm 𝕜] [SMul 𝕜 E]
    [NormSMulClass 𝕜 E] (hp₀ : p ≠ 0) (hp : p ≠ ∞) (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (hd : Pairwise (Function.onFun Disjoint s)) {c : ι → 𝕜}
    (hc : ∀ i, ‖c i‖ = μ.real (s i) ^ p.toReal⁻¹) (y : ι → E) :
    ‖WithLp.toLp p fun i ↦ c i • y i‖ = ‖∑ i, indicatorConstLp p (hs i) (hμs i) (y i)‖ := by
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
  rw [norm_sum_indicatorConstLp hp₀ hp hs hμs hd, PiLp.norm_eq_sum hp']
  refine congrArg (· ^ _) (Finset.sum_congr rfl fun i _ ↦ ?_)
  simp only [norm_smul, hc]
  rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul measureReal_nonneg,
    inv_mul_cancel₀ hp'.ne', Real.rpow_one]

/-- On pairwise disjoint sets `s i` of finite measure, rescaling the coordinates of `x` by scalars
with `μ(s i) ^ (1 / p) * ‖c i‖ ≤ 1` gives a sum `∑ i, 𝟙_{s i} c i x i` whose `Lᵖ` norm is at most
the `ℓᵖ` norm of `x`, for every exponent `p`. -/
theorem norm_sum_indicatorConstLp_smul_le {𝕜 : Type*} [SeminormedAddGroup 𝕜] [SMulZeroClass 𝕜 E]
    [IsBoundedSMul 𝕜 E] (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞)
    (hd : Pairwise (Function.onFun Disjoint s)) {c : ι → 𝕜}
    (hc : ∀ i, μ.real (s i) ^ p.toReal⁻¹ * ‖c i‖ ≤ 1) (x : PiLp p fun _ : ι ↦ E) :
    ‖∑ i, indicatorConstLp p (hs i) (hμs i) (c i • x i)‖ ≤ ‖x‖ := by
  rcases eq_or_ne p 0 with rfl | hp₀
  · rw [Lp.norm_def, eLpNorm_exponent_zero (Lp.aestronglyMeasurable _), ENNReal.toReal_zero,
      PiLp.norm_eq_card]
    positivity
  rcases eq_or_ne p ∞ with rfl | hp
  · -- at `p = ∞` the scalars have norm at most one
    have hμU : μ (⋃ i, s i) ≠ ∞ := (measure_iUnion_fintype_le μ s).trans_lt
      (ENNReal.sum_lt_top.2 fun i _ ↦ (hμs i).lt_top) |>.ne
    refine (norm_sum_indicatorConstLp_le hs hμs hd (MeasurableSet.iUnion hs) hμU
      (Set.subset_iUnion s) (norm_nonneg x) fun i ↦ ?_).trans (by simp)
    exact (norm_smul_le _ _).trans <|
      (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hc i)).trans
        (PiLp.norm_apply_le x i)
  · have hp' : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp
    rw [norm_sum_indicatorConstLp hp₀ hp hs hμs hd, PiLp.norm_eq_sum hp']
    refine Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ by positivity)
      (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
    -- `μ(s i) * ‖c i‖ ^ p = (μ(s i) ^ (1 / p) * ‖c i‖) ^ p ≤ 1`
    have h : μ.real (s i) * ‖c i‖ ^ p.toReal ≤ 1 := by
      have := Real.rpow_le_one (by positivity) (hc i) hp'.le
      rwa [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul measureReal_nonneg,
        inv_mul_cancel₀ hp'.ne', Real.rpow_one] at this
    calc μ.real (s i) * ‖c i • x i‖ ^ p.toReal
        ≤ μ.real (s i) * (‖c i‖ * ‖x i‖) ^ p.toReal := by
          gcongr
          exact norm_smul_le _ _
      _ = (μ.real (s i) * ‖c i‖ ^ p.toReal) * ‖x i‖ ^ p.toReal := by
          rw [Real.mul_rpow (norm_nonneg _) (norm_nonneg _), mul_assoc]
      _ ≤ ‖x i‖ ^ p.toReal := mul_le_of_le_one_left (by positivity) h

/-- An `Lᵖ` class that is almost everywhere `φ ∘ G`, for a simple function `G`, is the sum over a
finite set `S` of values of `G` of the indicator classes of the fibres `G ⁻¹' {w}` with constants
`φ w`, provided that `φ ∘ G` vanishes wherever `G` takes a value outside `S`. -/
theorem eq_sum_indicatorConstLp_fiber {F : Type*} {G : SimpleFunc α F} {φ : F → E}
    {S : Finset F} (hS : ∀ a, G a ∉ S → φ (G a) = 0) (hμS : ∀ w : S, μ (G ⁻¹' {w.val}) ≠ ∞)
    {x : Lp E p μ} (hx : x =ᵐ[μ] fun a ↦ φ (G a)) :
    x = ∑ w : S, indicatorConstLp p (G.measurableSet_fiber w.val) (hμS w) (φ w.val) := by
  refine Lp.ext ?_
  filter_upwards [hx, Lp.coeFn_fun_finsetSum Finset.univ
      fun w : S ↦ indicatorConstLp p (G.measurableSet_fiber w.val) (hμS w) (φ w.val),
    ae_all_iff.2 fun w : S ↦ indicatorConstLp_coeFn (p := p) (hs := G.measurableSet_fiber w.val)
      (hμs := hμS w) (c := φ w.val)] with a h₀ h₁ h₂
  simp only [h₀, h₁, h₂]
  by_cases h : G a ∈ S
  · rw [Finset.sum_eq_single (⟨G a, h⟩ : S)]
    · simp
    · intro w _ hw
      have hw' : a ∉ G ⁻¹' {w.val} := fun ha ↦ hw (Subtype.ext (Set.mem_singleton_iff.1 ha).symm)
      simp [hw']
    · simp
  · refine (hS a h).trans (Finset.sum_eq_zero fun w _ ↦ ?_).symm
    have hw : a ∉ G ⁻¹' {w.val} := fun ha ↦ h ((Set.mem_singleton_iff.1 ha) ▸ w.property)
    simp [hw]

/-- **The fibre decomposition of a simple `Lᵖ` class.** For `p < ∞`, if an `Lᵖ` class `g` is
almost everywhere a simple function `f`, then the fibres `f ⁻¹' {y}` over the nonzero values `y`
of `f` have finite measure and are pairwise disjoint, and `g` is the sum of their indicator
classes with constants `y`. -/
theorem exists_eq_sum_indicatorConstLp_fiber [DecidableEq E] (hp : p ≠ ∞)
    {f : SimpleFunc α E} {g : Lp E p μ} (hfg : g =ᵐ[μ] f) :
    ∃ hμ : ∀ y : (f.range.erase 0 : Finset E), μ (f ⁻¹' {y.val}) ≠ ∞,
      Pairwise (Function.onFun Disjoint fun y : (f.range.erase 0 : Finset E) ↦ f ⁻¹' {y.val}) ∧
        g = ∑ y, indicatorConstLp p (f.measurableSet_fiber y.val) (hμ y) y.val := by
  have hμ (y : (f.range.erase 0 : Finset E)) : μ (f ⁻¹' {y.val}) ≠ ∞ :=
    (SimpleFunc.measure_preimage_lt_top_of_memLp hp f ((Lp.memLp g).ae_eq hfg) y.val
      (Finset.ne_of_mem_erase y.property)).ne
  exact ⟨hμ, (pairwise_disjoint_fiber (⇑f)).comp_of_injective Subtype.val_injective,
    eq_sum_indicatorConstLp_fiber (φ := id)
      (fun a ↦ Finset.eq_of_mem_of_notMem_erase (f.mem_range_self a)) hμ hfg⟩

/-- If the simple function `∑ i, 𝟙_{s i} x i` vanishes in `Lᵖ`, for pairwise disjoint measurable
sets `s i` of finite measure, then so does its value `x i` on every set of positive measure. -/
theorem eq_zero_of_sum_indicatorConstLp_eq_zero {hs : ∀ i, MeasurableSet (s i)}
    {hμs : ∀ i, μ (s i) ≠ ∞} (hd : Pairwise (Function.onFun Disjoint s)) {x : ι → E}
    (h : ∑ i, indicatorConstLp p (hs i) (hμs i) (x i) = 0) {i : ι} (hi : μ (s i) ≠ 0) :
    x i = 0 := by
  classical
  have hsum : ∀ᵐ a ∂μ, ∑ j, (s j).indicator (fun _ => x j) a = 0 := by
    filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ
        (fun j => indicatorConstLp p (hs j) (hμs j) (x j)),
      ae_all_iff.2 fun j => indicatorConstLp_coeFn (hs := hs j) (hμs := hμs j) (c := x j),
      (by rw [h]; exact Lp.coeFn_zero E p μ :
        ⇑(∑ j, indicatorConstLp p (hs j) (hμs j) (x j)) =ᵐ[μ] 0)] with a ha hind h0
    rw [ha, Pi.zero_apply] at h0
    rw [← h0]
    exact Finset.sum_congr rfl fun j _ => (hind j).symm
  have hx : ∀ᵐ _ ∂μ.restrict (s i), x i = 0 := by
    filter_upwards [ae_restrict_of_ae hsum, ae_restrict_mem (hs i)] with a ha hai
    rwa [Finset.sum_eq_single i (fun j _ hj => Set.indicator_of_notMem
        (fun haj => (hd hj).ne_of_mem haj hai rfl) _) (by simp),
      Set.indicator_of_mem hai] at ha
  have : (ae (μ.restrict (s i))).NeBot := ae_neBot.2 (by rwa [Ne, Measure.restrict_eq_zero])
  exact hx.exists.choose_spec

end Disjoint

section Countable

open Filter
open scoped symmDiff Topology

variable {ι : Type*} {s : ι → Set α}

/-- The indicator class of a finite union of pairwise disjoint sets of finite measure is the sum
of the indicator classes of the sets. -/
theorem sum_indicatorConstLp (t : Finset ι) (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (hd : (t : Set ι).PairwiseDisjoint s) (c : E) :
    ∑ i ∈ t, indicatorConstLp p (hs i) (hμs i) c =
      indicatorConstLp p (t.measurableSet_biUnion fun i _ ↦ hs i)
        (measure_biUnion_lt_top t.finite_toSet fun i _ ↦ (hμs i).lt_top).ne c := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact (indicatorConstLp_eq_zero_iff.2 (.inl (by simp))).symm
  | insert i t hi ih =>
    have hd' : (t : Set ι).PairwiseDisjoint s :=
      hd.subset (Finset.coe_subset.2 (Finset.subset_insert i t))
    rw [Finset.sum_insert hi, ih hd', ← indicatorConstLp_disjoint_union (hs i)
      (t.measurableSet_biUnion fun j _ ↦ hs j) (hμs i) _
      (Set.disjoint_iUnion₂_right.2 fun j hj ↦ hd (by simp) (by simp [hj])
        fun h ↦ hi (h ▸ hj))]
    congr 1
    rw [Finset.set_biUnion_insert]

/-- For a finite exponent, the indicator classes of an increasing family of measurable sets
converge to the indicator class of their union, provided the union has finite measure. -/
theorem tendsto_indicatorConstLp_of_monotone [Fact (1 ≤ p)] (hp : p ≠ ∞) [Preorder ι]
    [IsCountablyGenerated (atTop : Filter ι)] {u : Set α} {hu : MeasurableSet u} {hμu : μ u ≠ ∞}
    {t : ι → Set α} (ht : ∀ i, MeasurableSet (t i)) (hmono : Monotone t) (htu : ⋃ i, t i = u)
    (c : E) :
    Tendsto (fun i ↦ indicatorConstLp p (ht i)
        (ne_top_of_le_ne_top hμu (measure_mono (htu ▸ Set.subset_iUnion t i))) c) atTop
      (𝓝 (indicatorConstLp p hu hμu c)) := by
  subst htu
  exact tendsto_indicatorConstLp_set hp (tendsto_measure_symmDiff_iUnion_of_monotone ht hmono hμu)

/-- **Countable additivity of indicator classes.** For a finite exponent, the classes in `Lᵖ` of
the indicators of countably many pairwise disjoint measurable sets whose union has finite measure
sum to the class of the indicator of the union. -/
theorem hasSum_indicatorConstLp [Countable ι] [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (hμ : μ (⋃ i, s i) ≠ ∞) (c : E) :
    HasSum (fun i ↦ indicatorConstLp p (hs i)
        (ne_top_of_le_ne_top hμ (measure_mono (Set.subset_iUnion s i))) c)
      (indicatorConstLp p (MeasurableSet.iUnion hs) hμ c) := by
  have hsum := fun t : Finset ι ↦ sum_indicatorConstLp t hs
    (fun i ↦ ne_top_of_le_ne_top hμ (measure_mono (Set.subset_iUnion s i)))
    (hd.set_pairwise (t : Set ι)) c (p := p)
  simp_rw [HasSum, hsum, SummationFilter.unconditional_filter]
  exact tendsto_indicatorConstLp_of_monotone hp
    (fun t : Finset ι ↦ t.measurableSet_biUnion fun i _ ↦ hs i)
    (fun t t' h ↦ Set.biUnion_subset_biUnion_left h) (Set.iUnion_eq_iUnion_finset s).symm c

/-- If a closed additive submonoid of `Lᵖ`, `p < ∞`, contains the indicator classes of the members
of a countable pairwise disjoint family of measurable sets, it contains the indicator class of
their union, provided the union has finite measure. -/
theorem indicatorConstLp_iUnion_mem [Countable ι] [Fact (1 ≤ p)] {S : Type*}
    [SetLike S (Lp E p μ)] [AddSubmonoidClass S (Lp E p μ)] {V : S}
    (hV : IsClosed (V : Set (Lp E p μ))) (hp : p ≠ ∞) (hs : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Function.onFun Disjoint s)) (hμ : μ (⋃ i, s i) ≠ ∞) {c : E}
    (hsV : ∀ i (hμi : μ (s i) ≠ ∞), indicatorConstLp p (hs i) hμi c ∈ V) :
    indicatorConstLp p (MeasurableSet.iUnion hs) hμ c ∈ V :=
  hV.mem_of_tendsto (hasSum_indicatorConstLp hp hs hd hμ c)
    (Eventually.of_forall fun _ ↦ sum_mem fun i _ ↦ hsV i _)

end Countable

end Operations

section CountableNormedField

open Filter
open scoped symmDiff Topology

variable {α 𝕜 E ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E] {s : ι → Set α}

/-- For a finite exponent, the indicator maps `c ↦ 𝟙_{sᵢ} c` of pairwise disjoint measurable sets
whose union has finite measure sum in operator norm to the indicator map of their union. -/
theorem hasSum_indicatorConstLpL [Countable ι] [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (hs : ∀ i, MeasurableSet (s i)) (hd : Pairwise (Function.onFun Disjoint s))
    (hμ : μ (⋃ i, s i) ≠ ∞) :
    HasSum (fun i ↦ (indicatorConstLpL 𝕜 p (hs i)
        (ne_top_of_le_ne_top hμ (measure_mono (Set.subset_iUnion s i))) : E →L[𝕜] Lp E p μ))
      (indicatorConstLpL 𝕜 p (MeasurableSet.iUnion hs) hμ) := by
  have hsub (t : Finset ι) : ⋃ i ∈ t, s i ⊆ ⋃ i, s i :=
    Set.iUnion₂_subset fun i _ ↦ Set.subset_iUnion s i
  have hμt (t : Finset ι) : μ (⋃ i ∈ t, s i) ≠ ∞ := ne_top_of_le_ne_top hμ (measure_mono (hsub t))
  have hsum (t : Finset ι) : ∑ i ∈ t, (indicatorConstLpL 𝕜 p (hs i)
      (ne_top_of_le_ne_top hμ (measure_mono (Set.subset_iUnion s i))) : E →L[𝕜] Lp E p μ) =
        indicatorConstLpL 𝕜 p (t.measurableSet_biUnion fun i _ ↦ hs i) (hμt t) := by
    ext1 c
    rw [sum_apply]
    simp only [indicatorConstLpL_apply]
    exact sum_indicatorConstLp t hs _ (hd.set_pairwise _) c
  simp_rw [HasSum, hsum, SummationFilter.unconditional_filter]
  -- The measures of the symmetric differences with the union tend to zero.
  have hmono : Monotone fun t : Finset ι ↦ ⋃ i ∈ t, s i :=
    fun t t' h ↦ Set.biUnion_subset_biUnion_left h
  have hlim : Tendsto (fun t : Finset ι ↦ μ ((⋃ i ∈ t, s i) ∆ ⋃ i, s i)) atTop (𝓝 0) := by
    have hU : ⋃ t : Finset ι, ⋃ i ∈ t, s i = ⋃ i, s i := (Set.iUnion_eq_iUnion_finset s).symm
    have := tendsto_measure_symmDiff_iUnion_of_monotone (μ := μ)
      (fun t : Finset ι ↦ t.measurableSet_biUnion fun i _ ↦ hs i) hmono (hU ▸ hμ)
    rwa [hU] at this
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
  have hlim' : Tendsto (fun t : Finset ι ↦ μ.real ((⋃ i ∈ t, s i) ∆ ⋃ i, s i) ^ (1 / p.toReal))
      atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).rpow_const
      (p := 1 / p.toReal) (.inr (by positivity))
    rwa [Function.comp_def, ENNReal.toReal_zero, Real.zero_rpow (by positivity)] at h
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun t ↦ ?_)
    hlim')
  exact norm_indicatorConstLpL_sub_le _ _ _ _

end CountableNormedField

section LinearIndependent

variable {α 𝕜 E ι : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} [NormedAddCommGroup E]
  {s : ι → Set α}

/-- **Indicator classes of disjoint sets are linearly independent.** For pairwise disjoint
measurable sets `s i` of finite positive measure and a nonzero vector `c`, the indicator classes
`𝟙_{s i} c` are linearly independent in `Lᵖ`, for every exponent `p`. -/
theorem linearIndependent_indicatorConstLp [NormedRing 𝕜] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [NoZeroSMulDivisors 𝕜 E] (hs : ∀ i, MeasurableSet (s i))
    (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0) (hd : Pairwise (Function.onFun Disjoint s))
    {c : E} (hc : c ≠ 0) :
    LinearIndependent 𝕜 fun i ↦ indicatorConstLp p (hs i) (hμs i) c := by
  refine linearIndependent_iff'.2 fun t g hg j hj ↦ ?_
  have hg' : ∑ i : t, indicatorConstLp p (hs i) (hμs i) (g i • c) = 0 := by
    simp_rw [indicatorConstLp_smul]
    rwa [Finset.sum_coe_sort t fun i ↦ g i • indicatorConstLp p (hs i) (hμs i) c]
  have hzero : g j • c = 0 :=
    eq_zero_of_sum_indicatorConstLp_eq_zero (s := fun i : t ↦ s i)
      (hd.comp_of_injective Subtype.val_injective) hg' (i := ⟨j, hj⟩) (hμs₀ j)
  exact (NoZeroSMulDivisors.eq_zero_or_eq_zero_of_smul_eq_zero hzero).resolve_right hc

/-- **`Lᵖ` is infinite-dimensional along infinitely many disjoint sets.** If `μ` carries
infinitely many pairwise disjoint measurable sets of finite positive measure, then `Lᵖ(μ; E)` is
infinite-dimensional for every exponent `p` and every nonzero `E`. -/
theorem not_finiteDimensional_Lp_of_pairwise_disjoint [NormedDivisionRing 𝕜] [Module 𝕜 E]
    [IsBoundedSMul 𝕜 E] [Infinite ι] [Nontrivial E]
    (hs : ∀ i, MeasurableSet (s i)) (hμs : ∀ i, μ (s i) ≠ ∞) (hμs₀ : ∀ i, μ (s i) ≠ 0)
    (hd : Pairwise (Function.onFun Disjoint s)) : ¬ FiniteDimensional 𝕜 (Lp E p μ) := by
  obtain ⟨c, hc⟩ := exists_ne (0 : E)
  intro _
  exact Module.Finite.not_linearIndependent_of_infinite _
    (linearIndependent_indicatorConstLp (𝕜 := 𝕜) (p := p) hs hμs hμs₀ hd hc)

end LinearIndependent

section Seminormed

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞}
  [SeminormedAddCommGroup E] {s : Set α}

section IndicatorContinuousOn

variable [TopologicalSpace α] [OpensMeasurableSpace α] [SecondCountableTopologyEither α E]

/-- A function that is continuous and bounded on a measurable set of finite measure, extended by
zero outside it, lies in every `L^p` space. -/
theorem memLp_indicator_of_continuousOn_of_norm_le (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    {g : α → E} (hg : ContinuousOn g s) {M : ℝ} (hM : ∀ x ∈ s, ‖g x‖ ≤ M) :
    MemLp (s.indicator g) p μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  rw [memLp_indicator_iff_restrict hs.nullMeasurableSet]
  exact MemLp.of_eNorm_bound (hg.aestronglyMeasurable hs) ENNReal.ofReal_ne_top
    ((ae_restrict_iff' hs).2 (ae_of_all _ fun x hx ↦
      ofReal_norm (g x) ▸ ENNReal.ofReal_le_ofReal (hM x hx)))

end IndicatorContinuousOn

/-- A simple function cut off to a null-measurable set of finite measure lies in every `Lᵖ`
space. -/
theorem _root_.MeasureTheory.SimpleFunc.memLp_indicator (g : SimpleFunc α E)
    (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) : MemLp (s.indicator g) p μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hμs
  obtain ⟨C, hgC⟩ := SimpleFunc.exists_forall_le (g.map fun x ↦ ‖x‖)
  rw [memLp_indicator_iff_restrict hs]
  exact MemLp.of_eNorm_bound g.aestronglyMeasurable ENNReal.ofReal_ne_top
    (.of_forall fun x ↦ ofReal_norm (g x) ▸ ENNReal.ofReal_le_ofReal (hgC x))

/-- A simple function cut off to a null-measurable set of finite measure is integrable. -/
theorem _root_.MeasureTheory.SimpleFunc.integrable_indicator (g : SimpleFunc α E)
    (hs : NullMeasurableSet s μ) (hμs : μ s ≠ ∞) : Integrable (s.indicator g) μ :=
  memLp_one_iff_integrable.1 (g.memLp_indicator hs hμs)

end Seminormed

end TauCeti

namespace MeasureTheory.MemLp

open Filter Set
open scoped Topology ENNReal symmDiff

/-- The `Lᵖ` seminorm of a fixed `Lᵖ` function on sets whose measure tends to zero tends to zero,
for `p < ∞`. -/
theorem tendsto_eLpNorm_restrict_of_tendsto_measure {α E ι : Type*} {_ : MeasurableSpace α}
    [TopologicalSpace E] [ContinuousENorm E] {μ : Measure α} {p : ℝ≥0∞} {f : α → E}
    (hf : MemLp f p μ) (hp_top : p ≠ ∞) {l : Filter ι} {s : ι → Set α}
    (h : Tendsto (fun i ↦ μ (s i)) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm f p (μ.restrict (s i))) l (𝓝 0) := by
  rcases eq_or_ne p 0 with rfl | hp0
  · simp_rw [eLpNorm_exponent_zero hf.aestronglyMeasurable.restrict]
    exact tendsto_const_nhds
  · have hp' : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hfin : ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ ≠ ∞ :=
      (lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top hp0 hp_top hf.eLpNorm_lt_top).ne
    simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hf.aestronglyMeasurable.restrict]
    simpa [ENNReal.zero_rpow_of_pos (inv_pos.2 hp')] using
      (tendsto_setLIntegral_zero hfin h).ennrpow_const (1 / p.toReal)

/-- Cutting a fixed `Lᵖ` function off to sets converging in symmetric-difference measure
converges in `Lᵖ`, for `1 ≤ p < ∞`. Neither the ambient measure nor the sets need have
finite measure. -/
theorem tendsto_toLp_indicator {α E ι : Type*} {_ : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {f : α → E} (hf : MemLp f p μ) (hp : p ≠ ∞)
    {l : Filter ι} {s : ι → Set α} {t : Set α}
    (hs : ∀ i, NullMeasurableSet (s i) μ) (ht : NullMeasurableSet t μ)
    (h : Tendsto (fun i ↦ μ (s i ∆ t)) l (𝓝 0)) :
    Tendsto (fun i ↦ (hf.indicator (hs i)).toLp ((s i).indicator f))
      l (𝓝 ((hf.indicator ht).toLp (t.indicator f))) := by
  rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'']
  simp_rw [eLpNorm_indicator_sub_indicator f (hs _) ht,
    eLpNorm_indicator_eq_eLpNorm_restrict ((hs _).symmDiff ht)]
  exact hf.tendsto_eLpNorm_restrict_of_tendsto_measure hp h

/-- On a set where `f` agrees almost everywhere with a constant `c`, the cut-off of `f` to the set
is the indicator class of `c` in `Lᵖ`. -/
theorem toLp_indicator_eq_indicatorConstLp {α E : Type*} {_ : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {f : α → E} (hf : MemLp f p μ)
    {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) {c : E}
    (hfc : f =ᵐ[μ.restrict s] fun _ ↦ c) :
    (hf.indicator hs.nullMeasurableSet).toLp (s.indicator f) = indicatorConstLp p hs hμs c :=
  Lp.ext <| (hf.indicator hs.nullMeasurableSet).coeFn_toLp.trans <|
    ((ae_eq_restrict_iff_indicator_ae_eq hs).1 hfc).trans indicatorConstLp_coeFn.symm

end MeasureTheory.MemLp

noncomputable section

open Set
open scoped ENNReal

namespace TauCeti

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}

section LinftyIndicator

variable {R : Type*} [NormedAddCommGroup R] [One R]

variable (μ R) in
/-- The class in `Lp R ∞ μ` of the indicator function of a measurable set. Unlike
`MeasureTheory.indicatorConstLp`, it needs no finiteness of `μ s`. -/
def linftyIndicator (s : Set α) (hs : MeasurableSet s) : Lp R ∞ μ :=
  ((SimpleFunc.piecewise s hs (SimpleFunc.const α (1 : R)) 0).memLp_top μ).toLp _

/-- The class `TauCeti.linftyIndicator μ R s hs` is almost everywhere the indicator of `s`. -/
theorem coeFn_linftyIndicator (hs : MeasurableSet s) :
    linftyIndicator μ R s hs =ᵐ[μ] s.indicator 1 := by
  filter_upwards [MemLp.coeFn_toLp
    ((SimpleFunc.piecewise s hs (SimpleFunc.const α (1 : R)) 0).memLp_top μ)] with x hx
  rw [linftyIndicator, hx]
  by_cases hxs : x ∈ s <;> simp [hxs]

/-- A constant multiple of an indicator, as a simple function, has class a multiple of
`TauCeti.linftyIndicator`. -/
@[simp]
theorem _root_.MeasureTheory.SimpleFunc.toLpTop_piecewise_const_zero
    {𝕜 R : Type*} [NormedRing 𝕜] [NormedRing R] [Module 𝕜 R] [IsBoundedSMul 𝕜 R]
    (hs : MeasurableSet s) (c : R) :
    SimpleFunc.toLpTop μ 𝕜 (SimpleFunc.piecewise s hs (SimpleFunc.const α c) 0) =
      c • linftyIndicator μ R s hs := by
  refine Lp.ext ?_
  filter_upwards [SimpleFunc.coeFn_toLpTop (μ := μ) (𝕜 := 𝕜)
      (SimpleFunc.piecewise s hs (SimpleFunc.const α c) 0),
    Lp.coeFn_smul c (linftyIndicator μ R s hs),
    coeFn_linftyIndicator (μ := μ) (R := R) hs] with x h₁ h₂ h₃
  rw [h₁, h₂, Pi.smul_apply, h₃]
  by_cases hx : x ∈ s <;> simp [hx]

section SMul

variable {𝕜 E : Type*} [NormedRing 𝕜] [NormedAddCommGroup E] [MulActionWithZero 𝕜 E]
  [IsBoundedSMul 𝕜 E] {p : ℝ≥0∞}

/-- Heterogeneous `L∞` scalar multiplication by an indicator is almost everywhere the indicator
cutoff. -/
theorem coeFn_linftyIndicator_smul (hs : MeasurableSet s) (f : Lp E p μ) :
    (linftyIndicator μ 𝕜 s hs • f : Lp E p μ) =ᵐ[μ] s.indicator f := by
  filter_upwards [Lp.coeFn_lpSMul (r := p) (linftyIndicator μ 𝕜 s hs) f,
    coeFn_linftyIndicator (μ := μ) (R := 𝕜) hs] with x hx hsx
  rw [hx, Pi.smul_apply', hsx]
  by_cases h : x ∈ s <;> simp [h]

/-- Heterogeneous `L∞` scalar multiplication by an indicator agrees with the `MemLp.toLp`
cutoff. -/
theorem linftyIndicator_smul_eq_toLp (hs : MeasurableSet s) (f : Lp E p μ) :
    (linftyIndicator μ 𝕜 s hs • f : Lp E p μ) =
      ((Lp.memLp f).indicator hs.nullMeasurableSet).toLp (s.indicator f) :=
  Lp.ext ((coeFn_linftyIndicator_smul hs f).trans
    ((Lp.memLp f).indicator hs.nullMeasurableSet).coeFn_toLp.symm)

/-- Cutting off a constant indicator class by `L∞` scalar multiplication intersects its supporting
set. -/
@[simp]
theorem linftyIndicator_smul_indicatorConstLp (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hμt : μ t ≠ ∞) (c : E) :
    (linftyIndicator μ 𝕜 s hs • indicatorConstLp p ht hμt c : Lp E p μ) =
      indicatorConstLp p (hs.inter ht)
        (ne_top_of_le_ne_top hμt (measure_mono inter_subset_right)) c := by
  apply Lp.ext
  filter_upwards [coeFn_linftyIndicator_smul (𝕜 := 𝕜) hs (indicatorConstLp p ht hμt c),
    indicatorConstLp_coeFn (p := p) (hs := ht) (hμs := hμt) (c := c),
    indicatorConstLp_coeFn (p := p) (hs := hs.inter ht)
      (hμs := ne_top_of_le_ne_top hμt (measure_mono inter_subset_right)) (c := c)]
      with x hx ht hst
  rw [hx, hst]
  by_cases h : x ∈ s <;> by_cases h' : x ∈ t <;> simp [h, h', ht]

end SMul

/-- The indicator of the empty set vanishes in `L∞`. -/
@[simp]
theorem linftyIndicator_empty : linftyIndicator μ R ∅ MeasurableSet.empty = 0 := by
  simp [linftyIndicator]

/-- The indicator of the whole space is the constant one in `L∞`. -/
@[simp]
theorem linftyIndicator_univ : linftyIndicator μ R univ MeasurableSet.univ = 1 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linftyIndicator (μ := μ) (R := R) MeasurableSet.univ,
    Lp.coeFn_one (E := R) (μ := μ)] with x h h1
  rw [h, h1, Set.indicator_univ]

/-- Indicators of disjoint measurable sets add in `L∞`. -/
theorem linftyIndicator_union (hs : MeasurableSet s) (ht : MeasurableSet t) (hst : Disjoint s t) :
    linftyIndicator μ R (s ∪ t) (hs.union ht) =
      linftyIndicator μ R s hs + linftyIndicator μ R t ht := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linftyIndicator (μ := μ) (R := R) (hs.union ht),
    coeFn_linftyIndicator (μ := μ) (R := R) hs, coeFn_linftyIndicator (μ := μ) (R := R) ht,
    Lp.coeFn_add (linftyIndicator μ R s hs) (linftyIndicator μ R t ht)] with x h hsx htx hadd
  rw [h, hadd, Pi.add_apply, hsx, htx, Set.indicator_union_of_disjoint hst]

/-- The indicator of a measurable set is nonnegative in `L∞`. -/
theorem linftyIndicator_nonneg [PartialOrder R] [ZeroLEOneClass R] (hs : MeasurableSet s) :
    0 ≤ linftyIndicator μ R s hs := by
  rw [← Lp.coeFn_nonneg]
  filter_upwards [coeFn_linftyIndicator (μ := μ) (R := R) hs] with x hx
  rw [hx]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) x

/-- The indicator of a measurable set has `L∞` norm at most `‖1‖`. -/
theorem norm_linftyIndicator_le (hs : MeasurableSet s) :
    ‖linftyIndicator μ R s hs‖ ≤ ‖(1 : R)‖ := by
  refine Lp.norm_le_of_ae_bound_top (norm_nonneg _) ?_
  filter_upwards [coeFn_linftyIndicator (μ := μ) (R := R) hs] with x hx
  rw [hx]
  exact norm_indicator_le_norm_self (f := 1) x

/-- The indicator of a null set vanishes in `L∞`. -/
theorem linftyIndicator_of_measure_eq_zero (hs : MeasurableSet s) (h : μ s = 0) :
    linftyIndicator μ R s hs = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_linftyIndicator (μ := μ) (R := R) hs, Lp.coeFn_zero R ∞ μ,
    measure_eq_zero_iff_ae_notMem.1 h] with x hx h0 hxs
  rw [hx, h0, Set.indicator_of_notMem hxs, Pi.zero_apply]

/-- Two measurable-set unit indicators in `Lp R ∞ μ` agree if and only if their underlying sets
agree almost everywhere, provided `(1 : R) ≠ 0`. -/
theorem linftyIndicator_inj [NeZero (1 : R)] (hs : MeasurableSet s) (ht : MeasurableSet t) :
    linftyIndicator μ R s hs = linftyIndicator μ R t ht ↔ s =ᵐ[μ] t := by
  rw [Lp.ext_iff, ← Filter.indicator_const_eventuallyEq (one_ne_zero (α := R))]
  exact ⟨fun h ↦ (coeFn_linftyIndicator hs).symm.trans (h.trans (coeFn_linftyIndicator ht)),
    fun h ↦ (coeFn_linftyIndicator hs).trans (h.trans (coeFn_linftyIndicator ht).symm)⟩

/-- The unit indicator of a measurable set vanishes in `Lp R ∞ μ` if and only if the set is
`μ`-null, provided `(1 : R) ≠ 0`. -/
@[simp]
theorem linftyIndicator_eq_zero_iff [NeZero (1 : R)] (hs : MeasurableSet s) :
    linftyIndicator μ R s hs = 0 ↔ μ s = 0 := by
  rw [← linftyIndicator_empty (μ := μ) (R := R), linftyIndicator_inj hs MeasurableSet.empty,
    ae_eq_empty]

end LinftyIndicator

section LinftyIndicatorIntegral

variable {R : Type*} [NormedRing R] [NormedSpace ℝ R]

/-- The integral of a function against the indicator class of a measurable set is its integral
over that set. -/
theorem integral_linftyIndicator_mul (hs : MeasurableSet s) (w : α → R) :
    ∫ x, linftyIndicator μ R s hs x * w x ∂μ = ∫ x in s, w x ∂μ := by
  rw [← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_linftyIndicator (μ := μ) (R := R) hs] with x hx
  simp [hx, ← Set.indicator_mul_left]

end LinftyIndicatorIntegral

end TauCeti

namespace ContinuousLinearMap

open MeasureTheory
open scoped ENNReal

/-- Two continuous semilinear maps out of `Lᵖ`, `p ≠ ∞`, that agree on all finite-measure constant
indicator classes are equal. -/
theorem ext_indicatorConstLp
    {α 𝕜₁ 𝕜₂ E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedRing 𝕜₁] [Semiring 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂}
    [NormedAddCommGroup E] [Module 𝕜₁ E] [IsBoundedSMul 𝕜₁ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜₂ F] [T2Space F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S T : Lp E p μ →SL[σ₁₂] F}
    (h : ∀ (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E),
      S (indicatorConstLp p hs hμs c) = T (indicatorConstLp p hs hμs c)) : S = T := by
  refine ContinuousLinearMap.ext fun f ↦ ?_
  refine Lp.induction (p := p) hp (fun f ↦ S f = T f) ?_ ?_
    (isClosed_eq S.continuous T.continuous) f
  · intro c s hs hμs
    rw [Lp.simpleFunc.coe_indicatorConst]
    exact h s hs hμs.ne c
  · intro f g _ _ _ hfg₁ hfg₂
    rw [map_add, map_add, hfg₁, hfg₂]

/-- A continuous semilinear map out of `Lᵖ`, `p ≠ ∞`, that vanishes on all finite-measure constant
indicator classes is zero. -/
theorem eq_zero_of_apply_indicatorConstLp
    {α 𝕜₁ 𝕜₂ E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedRing 𝕜₁] [Semiring 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂}
    [NormedAddCommGroup E] [Module 𝕜₁ E] [IsBoundedSMul 𝕜₁ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜₂ F] [T2Space F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : Lp E p μ →SL[σ₁₂] F)
    (h : ∀ (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E),
      T (indicatorConstLp p hs hμs c) = 0) : T = 0 :=
  ext_indicatorConstLp hp fun s hs hμs c ↦ by
    rw [zero_apply]
    exact h s hs hμs c

/-- Postcomposition with a continuous (semi)linear map commutes with `indicatorConstLp`. -/
@[simp]
theorem compLp_indicatorConstLp {α 𝕜 𝕜' E F : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'}
    [RingHomIsometric σ] (L : E →SL[σ] F) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞)
    (c : E) : L.compLp (indicatorConstLp p hs hμs c) = indicatorConstLp p hs hμs (L c) := by
  refine Lp.ext ?_
  filter_upwards [L.coeFn_compLp (indicatorConstLp p hs hμs c),
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp p hs hμs c) =ᵐ[μ] _),
    (indicatorConstLp_coeFn : ⇑(indicatorConstLp p hs hμs (L c)) =ᵐ[μ] _)] with x hx₁ hx₂ hx₃
  rw [hx₁, hx₂, hx₃]
  exact (congrFun (Set.indicator_comp_of_zero (f := fun _ ↦ c) (map_zero L)) x).symm

/-- A continuous semilinear map `T` out of `Lᵖ` sends the indicator class `c 𝟙_s` to a vector of
norm at most `‖T‖ ‖c‖ μ(s)^(1/p)`. -/
theorem eNorm_apply_indicatorConstLp_le {α 𝕜 𝕜' E F : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} [Fact (1 ≤ p)] [NontriviallyNormedField 𝕜]
    [NontriviallyNormedField 𝕜'] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
    (T : Lp E p μ →SL[σ] F) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E) :
    ‖T (indicatorConstLp p hs hμs c)‖ₑ ≤ ‖T‖ₑ * (‖c‖ₑ * μ s ^ (1 / p.toReal)) :=
  T.le_opENorm_of_le eNorm_indicatorConstLp_le

/-- A continuous semilinear map `T` out of scalar `L¹` sends the indicator class of `s` to a vector
of norm at most `‖T‖ μ(s)`. -/
theorem eNorm_apply_indicatorConstLp_one_le {α 𝕜 𝕜' F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NontriviallyNormedField 𝕜] [NontriviallyNormedField 𝕜'] [SeminormedAddCommGroup F]
    [NormedSpace 𝕜' F] {σ : 𝕜 →+* 𝕜'} [RingHomIsometric σ]
    (T : Lp 𝕜 1 μ →SL[σ] F) {s : Set α} (hs : MeasurableSet s) (hμs : μ s ≠ ∞) :
    ‖T (indicatorConstLp 1 hs hμs (1 : 𝕜))‖ₑ ≤ ‖T‖ₑ * μ s := by
  simpa using T.eNorm_apply_indicatorConstLp_le hs hμs (1 : 𝕜)

/-- Two continuous semilinear maps out of counting-measure `Lᵖ`, `p ≠ ∞`, that agree on all
singleton-supported vectors are equal. No countability of the index space is needed. -/
theorem ext_indicatorConstLp_singleton
    {α 𝕜₁ 𝕜₂ E F : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedRing 𝕜₁] [Semiring 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂}
    [NormedAddCommGroup E] [Module 𝕜₁ E] [IsBoundedSMul 𝕜₁ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜₂ F] [T2Space F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {S T : Lp E p (Measure.count : Measure α) →SL[σ₁₂] F}
    (h : ∀ (i : α) (v : E),
      S (indicatorConstLp p (measurableSet_singleton i) (by simp) v) =
        T (indicatorConstLp p (measurableSet_singleton i) (by simp) v)) : S = T := by
  refine ext_indicatorConstLp hp fun s hs hμs c ↦ ?_
  obtain ⟨t, rfl⟩ := (Measure.count_apply_lt_top.mp hμs.lt_top).exists_finset_coe
  have hsum : ∑ i ∈ t, indicatorConstLp (μ := (Measure.count : Measure α)) p
      (measurableSet_singleton i) (by simp) c = indicatorConstLp p hs hμs c := by
    refine (TauCeti.sum_indicatorConstLp t (fun i ↦ measurableSet_singleton i)
      (fun i ↦ by simp) (fun i _ j _ hij ↦ Set.disjoint_singleton.2 hij) c).trans ?_
    congr 1
    ext x
    simp
  rw [← hsum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ h i c

/-- A continuous semilinear map out of counting-measure `Lᵖ`, `p ≠ ∞`, that vanishes on all
singleton-supported vectors is zero. No countability of the index space is needed. -/
theorem eq_zero_of_apply_indicatorConstLp_singleton
    {α 𝕜₁ 𝕜₂ E F : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [NormedRing 𝕜₁] [Semiring 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂}
    [NormedAddCommGroup E] [Module 𝕜₁ E] [IsBoundedSMul 𝕜₁ E]
    [TopologicalSpace F] [AddCommMonoid F] [Module 𝕜₂ F] [T2Space F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (T : Lp E p (Measure.count : Measure α) →SL[σ₁₂] F)
    (h : ∀ (i : α) (v : E),
      T (indicatorConstLp p (measurableSet_singleton i) (by simp) v) = 0) : T = 0 :=
  ext_indicatorConstLp_singleton hp fun i v ↦ by
    rw [zero_apply]
    exact h i v

/-- Let `1 ≤ p < ∞`, let `q` be the Hölder conjugate exponent and let `B` be a continuous bilinear
map. If `g ∈ L^q(μ; E')` is a density of the continuous linear map `Φ` out of `Lᵖ(μ; E)` with
respect to `B`, in the sense that `Φ (𝟙_s c) = ∫_s B (g x) c dμ` for all measurable `s` of finite
measure and all `c ∈ E`, then `Φ` is the integral pairing `f ↦ ∫ B (g x) (f x) dμ` with `g`. -/
theorem lpPairing_eq_of_apply_indicatorConstLp_eq {α 𝕜 E E' G : Type*} [MeasurableSpace α]
    {μ : Measure α} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    [NormedSpace ℝ G] [SMulCommClass ℝ 𝕜 G] [CompleteSpace G] {p q : ℝ≥0∞} [Fact (1 ≤ p)]
    [Fact (1 ≤ q)] [p.HolderConjugate q] (B : E' →L[𝕜] E →L[𝕜] G) (hp : p ≠ ∞)
    {Φ : Lp E p μ →L[𝕜] G} {g : α → E'} (hg : MemLp g q μ)
    (hΦ : ∀ (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E),
      Φ (indicatorConstLp p hs hμs c) = ∫ x in s, B (g x) c ∂μ) :
    B.lpPairing μ q p (hg.toLp g) = Φ := by
  refine ext_indicatorConstLp hp fun s hs hμs c ↦ ?_
  rw [lpPairing_eq_integral, hΦ s hs hμs c, ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp, indicatorConstLp_coeFn (p := p) (hs := hs) (hμs := hμs) (c := c)]
    with x h₁ h₂
  rw [h₁, h₂]
  by_cases hx : x ∈ s <;> simp [hx]

end ContinuousLinearMap

namespace LinearIsometry

open MeasureTheory
open scoped ENNReal

/-- Two semilinear isometries out of `Lᵖ`, `p ≠ ∞`, that agree on all finite-measure constant
indicator classes are equal. -/
theorem ext_indicatorConstLp
    {α 𝕜₁ 𝕜₂ E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedRing 𝕜₁] [Semiring 𝕜₂] {σ₁₂ : 𝕜₁ →+* 𝕜₂}
    [NormedAddCommGroup E] [Module 𝕜₁ E] [IsBoundedSMul 𝕜₁ E]
    [NormedAddCommGroup F] [Module 𝕜₂ F]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    {e e' : Lp E p μ →ₛₗᵢ[σ₁₂] F}
    (h : ∀ (s : Set α) (hs : MeasurableSet s) (hμs : μ s ≠ ∞) (c : E),
      e (indicatorConstLp p hs hμs c) = e' (indicatorConstLp p hs hμs c)) : e = e' :=
  toContinuousLinearMap_injective (ContinuousLinearMap.ext_indicatorConstLp hp h)

end LinearIsometry

namespace LinearMap

open MeasureTheory TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A continuous semilinear map out of `Lp R ∞ μ`, for a proper normed ring `R`, is determined by
its values at the indicators of measurable sets. -/
theorem ext_linftyIndicator {R 𝕜' E : Type*} [NormedRing R] [ProperSpace R] [Semiring 𝕜']
    {σ : R →+* 𝕜'} [AddCommMonoid E] [Module 𝕜' E] [TopologicalSpace E] [T2Space E]
    {f g : Lp R ∞ μ →ₛₗ[σ] E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s (hs : MeasurableSet s),
      f (linftyIndicator μ R s hs) = g (linftyIndicator μ R s hs)) :
    f = g := by
  have hsimple : f ∘ₛₗ SimpleFunc.toLpTop μ R = g ∘ₛₗ SimpleFunc.toLpTop μ R := by
    ext φ
    induction φ using SimpleFunc.induction with
    | const c hs => simp [h]
    | add _ hφ hψ => simp_all
  exact LinearMap.coe_injective <|
    SimpleFunc.denseRange_toLpTop.equalizer hf hg (congrArg DFunLike.coe hsimple)

end LinearMap

namespace PositiveLinearMap

open MeasureTheory TauCeti

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- A positive linear functional on real `L∞` is determined by its values at the indicators of
measurable sets. -/
theorem ext_linftyIndicator {M N : Lp ℝ ∞ μ →ₚ[ℝ] ℝ}
    (h : ∀ s (hs : MeasurableSet s),
      M (linftyIndicator μ ℝ s hs) = N (linftyIndicator μ ℝ s hs)) :
    M = N := by
  have := LinearMap.ext_linftyIndicator (f := M.toLinearMap) (g := N.toLinearMap)
    M.continuous_lpTop N.continuous_lpTop h
  ext φ
  exact LinearMap.congr_fun this φ

end PositiveLinearMap

end
