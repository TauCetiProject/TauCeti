/-
Copyright (c) 2026 Kitware, Inc. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jon Crall, Claude Fable 5
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Integral.Lebesgue.Norm
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Continuity
import TauCeti.MeasureTheory.OuterMeasure.AE

/-! # Convergence in measure: bounds, continuous transformations, and algebraic operations

A standard way to consume concentration inequalities: if for each index `i` the
deviation `edist (f i x) (g x)` exceeds some deterministic `rate i` only on a
set of small measure, and `rate` tends to `0`, then `f` tends to `g` in
measure.  This is how "with high probability, the error is at most `rate i`"
statements are converted into `MeasureTheory.TendstoInMeasure`.

No measurability is required of the exceptional sets, since the squeeze only
uses monotonicity of the (outer) measure; the index runs along an arbitrary
filter, matching the generality of `MeasureTheory.TendstoInMeasure`.

Convergence in mean absolute norm implies vanishing tail measures even when the measure spaces
vary with the index. Convergence in mean square implies convergence in measure, with
integrability of the squared deviations required only eventually along the filter. Chebyshev-type
bounds with an auxiliary truncation level give measures tending to zero. Real functions tending to
zero in measure have upper tails of measure tending to zero.

This file also develops continuous and algebraic stability of `MeasureTheory.TendstoInMeasure`:
* Pairing (`TendstoInMeasure.prodMk`), uniformly continuous unary and binary maps
  (`TendstoInMeasure.uniformContinuous_comp`, `TendstoInMeasure.uniformContinuous₂_comp`), and
  uniform-group and constant-scalar operations (`add`, `neg`, `sub`, `const_smul`) preserve
  convergence in measure along arbitrary filters on arbitrary measure spaces without measurability
  hypotheses.
* On finite measure spaces, continuous unary and binary transformations preserve convergence along
  arbitrary filters whenever the transformed functions are eventually almost everywhere strongly
  measurable (`TendstoInMeasure.continuous_comp`, `TendstoInMeasure.continuous_comp₂`).
* On finite measure spaces, almost-everywhere strongly measurable functions are tight in distance
  (`MeasureTheory.tendsto_measure_dist_ge_atTop`), so bounded scalar multiplication
  (`TendstoInMeasure.smul`, `Filter.Tendsto.smul_tendstoInMeasure`) and bounded multiplication
  (`TendstoInMeasure.mul`) preserve convergence in measure along an arbitrary filter when the
  limits are almost-everywhere strongly measurable (without measurability assumptions on the
  approximating families).
* Finite sums preserve convergence in measure (`TendstoInMeasure.finset_sum`), and on finite
  measure spaces multiplication by a fixed almost-everywhere strongly measurable factor preserves
  vanishing upper tails of extended nonnegative functions
  (`MeasureTheory.tendsto_measure_le_enorm_mul`), such as square energies in probability.

Convergence in measure transfers to an absolutely continuous finite measure, and is unchanged
between equivalent finite measures. Conversely, one family converging in measure under two
measures to limits that differ almost everywhere separates them: the measures are mutually
singular (`MeasureTheory.TendstoInMeasure.mutuallySingular`). Convergence in measure can be
localized: it suffices that on sets whose complements have small measure the functions agree
with families converging in measure
(`MeasureTheory.tendstoInMeasure_of_eqOn_of_tendsto_measure_compl`).

## Main results

* `TauCeti.tendstoInMeasure_of_weakType_of_tendsto_eLpNorm`: an operator that is additive
  almost everywhere on integrable functions and satisfies a weak-type `(1, 1)` bound sends a
  family converging in `L¹` to an integrable function to a family converging in measure.
* `MeasureTheory.TendstoInMeasure.mutuallySingular`: a family converging in measure under two
  measures to limits that differ almost everywhere makes the measures mutually singular.
* `MeasureTheory.TendstoInMeasure.eLpNorm_le`: `Lᵖ` bounds pass to limits in measure along a
  countably generated filter, with measurability required only eventually.
  `MeasureTheory.TendstoInMeasure.eLpNorm_le_of_tendsto` is the form for bounds that vary along the
  filter and converge.
* `MeasureTheory.TendstoInMeasure.bdd_smul`: pointwise scalar multiplication by a uniformly
  bounded function preserves convergence in measure without measurability or finiteness.
* `MeasureTheory.TendstoInMeasure.of_norm_le_mul`: a family dominated, eventually in the filter
  and almost everywhere, by a constant multiple of a real family tending to `0` in measure tends
  to `0` in measure, without measurability or finiteness.
* `MeasureTheory.tendsto_measure_ge_of_tendsto_lintegral`: extended nonnegative functions whose
  integrals tend to `0` have tails of measure tending to `0`, even on varying measure spaces.
* `MeasureTheory.tendstoInMeasure_of_tendsto_integral_norm_sq`: convergence in mean square
  implies convergence in measure for any measure and filter;
  `MeasureTheory.tendstoInMeasure_of_tendsto_lintegral_enorm_sq` is the form with the lower
  integral of the squared deviations, which needs no integrability.
* `MeasureTheory.tendstoInMeasure_div_of_integral_sq_le`: `X i / c i` tends to `0` in measure if
  the second moment of `X i` is at most `u i` and `u i / c i ^ 2` tends to `0`.
* `MeasureTheory.tendsto_measure_compl_of_ae_eventually_mem`: on a finite measure space, the
  complements of null-measurable events containing almost every point eventually along a countably
  generated filter have measure tending to zero.
* `MeasureTheory.tendsto_measure_ge_of_ae_tendsto_zero`: on a finite measure space, almost
  everywhere measurable `ℝ≥0∞`-valued functions tending to `0` almost everywhere along a countably
  generated filter tend to `0` in measure.
* `MeasureTheory.tendsto_measure_ge_of_ae_eventually_le`: fixed-threshold tail convergence to
  zero of measurable `ℝ≥0∞`-valued errors transfers along a countably generated filter on a
  finite measure space to a measurable family dominated eventually in the filter for almost every
  sample point.
* `MeasureTheory.tendstoInMeasure_of_tendsto_ae_of_isCountablyGenerated`: on a finite measure
  space, convergence almost everywhere along a countably generated filter implies convergence in
  measure.
* `MeasureTheory.TendstoInMeasure.ae_tendsto_of_ae_exists_tendsto`: along a countably generated
  filter, if almost every path has some limit, then almost every path converges to the limit in
  measure.
* `MeasureTheory.exists_tendstoInMeasure_of_forall_countable`: on a finite measure space, a family
  with almost everywhere limits along every countable set of indices converges in measure.
* `MeasureTheory.tendsto_measure_lintegral_mono`,
  `MeasureTheory.tendsto_measure_lintegral_enorm_sq_bdd_mul`, and
  `MeasureTheory.tendsto_measure_lintegral_enorm_add_sq`: inner-measure monotonicity transfer
  and algebraic stability for convergence in measure of slice square lower integrals.
* `MeasureTheory.tendsto_measure_ge_of_eventually_le`: tail-measure convergence transfers
  along any filter from a dominating family to a family dominated outside exceptional sets of
  vanishing measure.
* `MeasureTheory.exists_subseq_ae_tendsto_of_tendsto_integral_norm_sub_sq`: a sequence converging
  in mean square has an almost everywhere convergent subsequence.
* `MeasureTheory.exists_subseq_ae_tendsto_of_tendsto_lintegral_enorm_sub`: the same for a
  sequence converging in `L¹`; in particular an `L¹` limit of constants is almost everywhere
  constant (`MeasureTheory.exists_ae_eq_const_of_tendsto_lintegral_enorm_sub`).
* `MeasureTheory.exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm`: extended nonnegative functions
  tending to `0` in `Lᵖ` along a countably generated filter tend to `0` almost everywhere along a
  sequence, without any measurability assumption.
* `MeasureTheory.exists_seq_tendsto_ae_zero_of_le_sum` and
  `MeasureTheory.tendsto_eLpNorm_of_le_sum`: the same for a family dominated almost everywhere by
  a finite sum of families tending to `0` in `Lᵖ`, which then tends to `0` in `Lᵖ` itself when it
  is almost everywhere measurable and `1 ≤ p`.
* `MeasureTheory.ae_le_of_tendsto_integral_norm_sub_sq`: almost everywhere bounds
  `φ x (f n x) ≤ c n`, for continuous `φ x`, pass to the limit in mean square.
* `MeasureTheory.tendsto_measure_lt_of_le_add`: vanishing upper tails pass to a function
  dominated by another one plus a deterministic term tending to `0`.
* `MeasureTheory.tendsto_measure_of_subset_biUnion_finset`: an event eventually covered by
  finitely many events of vanishing measure has vanishing measure, along any filter and on varying
  spaces.
* `Topology.IsInducing.tendsto_measure_notMem_nhds_iff`: convergence in measure to a constant
  can be checked on a family of metric-valued tests inducing the topology, even when the
  measure spaces vary with the index.
* `IsCompact.exists_mem_uniformity_forall_measure_le_edist_le`: a process continuous in measure at
  the times of a compact set is uniformly continuous in measure there.
* `TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_edist`: the `edist`
  form, for an `ℝ≥0∞`-valued rate and a target with an extended distance.
* `TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_dist`: the `dist`
  form, for a real-valued rate and a pseudometric target.
* `TauCeti.tendstoInMeasure_of_tendsto_measure_dist_le_rate`: the
  high-probability phrasing for a probability measure, with hypothesis
  `μ {x | dist (f i x) (g x) ≤ rate i} → 1`; here null-measurability of the
  good events (eventually along the filter) is genuinely needed, since an outer
  measure can assign full measure to both a set and its complement.
* `TauCeti.tendsto_measure_of_le_ofReal_div_sq_add`: a measure bounded by `δ / ε²` plus a
  term tending to zero for every `δ > 0` tends to zero.
* `TauCeti.tendsto_measure_lt_of_tendstoInMeasure`: real functions tending to zero in measure
  have upper tails of measure tending to zero.
* `TauCeti.tendsto_measure_dist_ge_of_tendsto`: for a fixed threshold `ε > 0`, a vanishing
  concentration tail at `ε / 2` around centers `a i` converging to `c` yields a vanishing tail
  around `c` at `ε` on possibly varying measure spaces.
* `TauCeti.TendstoInProbability`: convergence to a constant in probability on varying measure
  spaces, characterized by vanishing positive-threshold deviation tails in
  `TauCeti.tendstoInProbability_iff_dist`.
* `TauCeti.TendstoInProbability.of_tendsto_center`: vanishing tails at every positive threshold
  around convergent centers give convergence in probability to the limit.
  `TauCeti.tendstoInProbability_iff_tendstoInMeasure` identifies it with convergence in measure
  when the domain and measure are fixed.
* `Filter.Tendsto.tendstoInProbability_const`: a convergent family of constants converges in
  probability.
* `MeasureTheory.TendstoInMeasure.prodMk`: convergence in measure of paired functions,
  for arbitrary measures and filters, without measurability assumptions.
* `MeasureTheory.TendstoInMeasure.pi`: the same for finite families of functions.
* `MeasureTheory.TendstoInMeasure.continuous_comp`: continuous unary transformations on
  finite measure spaces along arbitrary filters.
* `MeasureTheory.TendstoInMeasure.continuous_comp₂`: the corresponding binary transformation
  theorem, obtained by pairing and unary composition.
* `MeasureTheory.TendstoInMeasure.congr_of_tendsto_measure_ne`: convergence in measure survives
  changing the functions on events whose measures tend to `0`.
* `MeasureTheory.tendstoInMeasure_of_measure_ne_le_mul`: a process on `ℝ≥0` whose values at times
  `a ≤ b` differ with measure at most `(b - a) C` is continuous in measure.
* `MeasureTheory.TendstoInMeasure.uniformContinuous_comp` and
  `MeasureTheory.TendstoInMeasure.uniformContinuous₂_comp`: post-composition with uniformly
  continuous unary and binary maps on arbitrary measure spaces.
* `MeasureTheory.TendstoInMeasure.add`, `neg`, `sub`, `const_smul`: uniform-group and constant
  scalar operations on arbitrary measure spaces.
* `MeasureTheory.tendsto_measure_dist_ge_atTop`: distance tightness of almost-everywhere strongly
  measurable functions on finite measure spaces, and its real-measure norm form
  `MeasureTheory.tendsto_measureReal_norm_ge_atTop`.
* `MeasureTheory.TendstoInMeasure.smul`, `Filter.Tendsto.smul_tendstoInMeasure`, and
  `MeasureTheory.TendstoInMeasure.mul`: joint bounded scalar multiplication and multiplication on
  finite measure spaces.

## Provenance

The high-probability rate lemmas in `namespace TauCeti` are adapted from the Davis--Kahan/DKPS
formalization, `ForMathlib/MeasureTheory/Function/ConvergenceInMeasure.lean` at `fc38eb4`,
by Claude Fable 5 (Kitware, Inc., Apache-2.0).

`MeasureTheory.tendsto_measure_ge_of_ae_tendsto_zero` is adapted from
`BrownianMotion/SemimartingaleIntegral/Closedness.lean` in
<https://github.com/RemyDegenne/brownian-motion> at commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5` (Copyright (c) 2026 Rémy Degenne, Apache 2.0), where it
is proved for double sequences of measurable functions. The generalization and its proof are not
from there.
-/

public section

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal NNReal Topology

variable {α ι E : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι}

/--
If `f i` is within `rate i` of `g` outside a set whose measure tends to `0`,
and `rate` tends to `0`, then `f` tends to `g` in measure.

This is the form in which concentration inequalities ("with high probability,
`edist (f i x) (g x) ≤ rate i`") are consumed.  No measurability of the
exceptional sets is needed: the proof only uses monotonicity of the measure.
-/
theorem tendstoInMeasure_of_tendsto_measure_rate_lt_edist [EDist E]
    {f : ι → α → E} {g : α → E} {rate : ι → ℝ≥0∞} (hrate : Tendsto rate l (𝓝 0))
    (h : Tendsto (fun i => μ {x | rate i < edist (f i x) (g x)}) l (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hrate.eventually_lt_const hε] with i hi
  exact measure_mono fun x hx => hi.trans_le hx

/--
If a real-valued rate tends to zero and the measure of the events
`{x | rate i < dist (f i x) (g x)}` tends to zero, then `f` converges to `g`
in measure. The rate may be negative, and no measurability assumption on the
exceptional sets is required.
-/
theorem tendstoInMeasure_of_tendsto_measure_rate_lt_dist [PseudoMetricSpace E]
    {f : ι → α → E} {g : α → E} {rate : ι → ℝ} (hrate : Tendsto rate l (𝓝 0))
    (h : Tendsto (fun i => μ {x | rate i < dist (f i x) (g x)}) l (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun i => zero_le) ?_
  filter_upwards [hrate.eventually_lt_const hε] with i hi
  exact measure_mono fun x hx => hi.trans_le hx

/--
**High-probability phrasing.** If, for a probability measure, the events
"`f i` is within `rate i` of `g`" have probability tending to `1` and `rate`
tends to `0`, then `f` tends to `g` in measure.

Unlike `tendstoInMeasure_of_tendsto_measure_rate_lt_dist`, null-measurability
of the good events cannot be dropped here (it is required only eventually along
`l`): an outer measure can assign measure `1` to both a set and its complement,
so `μ s → 1` alone says nothing about `μ sᶜ`.
-/
theorem tendstoInMeasure_of_tendsto_measure_dist_le_rate [PseudoMetricSpace E]
    [IsProbabilityMeasure μ] {f : ι → α → E} {g : α → E} {rate : ι → ℝ}
    (hrate : Tendsto rate l (𝓝 0))
    (hmeas : ∀ᶠ i in l, NullMeasurableSet {x | dist (f i x) (g x) ≤ rate i} μ)
    (hprob : Tendsto (fun i => μ {x | dist (f i x) (g x) ≤ rate i}) l (𝓝 1)) :
    TendstoInMeasure μ f l g := by
  refine tendstoInMeasure_of_tendsto_measure_rate_lt_dist hrate ?_
  have h := ENNReal.Tendsto.sub tendsto_const_nhds hprob (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h
  refine h.congr' ?_
  filter_upwards [hmeas] with i hi
  rw [← prob_compl_eq_one_sub₀ hi, Set.compl_ofPred]
  simp_rw [not_le]

/-- If, for every `δ > 0`, the measure of `A k` is at most `δ / ε²` plus a term `B δ k` tending to
zero along `l`, then the measure of `A k` tends to zero. This is how Chebyshev-type estimates
with an auxiliary truncation level `δ` are turned into convergence in probability. -/
theorem tendsto_measure_of_le_ofReal_div_sq_add {A : ι → Set α} {B : ℝ → ι → ℝ≥0∞} {ε : ℝ}
    (htail : ∀ δ > 0, Tendsto (B δ) l (𝓝 0))
    (hbound : ∀ δ > 0, ∀ k, μ (A k) ≤ ENNReal.ofReal (δ / ε ^ 2) + B δ k) :
    Tendsto (fun k ↦ μ (A k)) l (𝓝 0) := by
  -- For `ε = 0` the bound is `B 1 k` itself.
  by_cases hε : ε = 0
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (htail 1 one_pos)
      (fun _ ↦ zero_le) fun k ↦ ?_
    simpa [hε] using hbound 1 one_pos k
  refine ENNReal.tendsto_nhds_zero.2 fun c hc ↦ ?_
  by_cases hctop : c = ∞
  · simp [hctop]
  have hcpos : 0 < c.toReal := ENNReal.toReal_pos hc.ne' hctop
  let δ := c.toReal * ε ^ 2 / 2
  have hδ : 0 < δ := by positivity
  have hhalf : 0 < ENNReal.ofReal (c.toReal / 2) := by positivity
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (htail δ hδ) _ hhalf] with k hk
  have hquot : δ / ε ^ 2 = c.toReal / 2 := by
    dsimp [δ]
    field_simp
  calc
    μ (A k) ≤ ENNReal.ofReal (δ / ε ^ 2) + B δ k := hbound δ hδ k
    _ ≤ ENNReal.ofReal (c.toReal / 2) + ENNReal.ofReal (c.toReal / 2) := by
      rw [hquot]
      exact add_le_add le_rfl hk
    _ = c := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves,
        ENNReal.ofReal_toReal hctop]

/-- If real functions `f i` tend to zero in measure, then for every `δ > 0` the measure of the
upper tail `{x | δ < f i x}` tends to zero. -/
theorem tendsto_measure_lt_of_tendstoInMeasure {f : ι → α → ℝ}
    (hf : TendstoInMeasure μ f l fun _ ↦ 0) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun i ↦ μ {x | δ < f i x}) l (𝓝 0) := by
  have htail := (tendstoInMeasure_iff_norm.1 hf) δ hδ
  simp only [sub_zero, Real.norm_eq_abs] at htail
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun x hx ↦ by
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact hx.le.trans (le_abs_self _)

end TauCeti

namespace TauCeti

open Filter MeasureTheory
open scoped Topology

/-- `X` converges in probability to `c` along `l` if, for each positive threshold, the outer
measure under `μ i` of deviations at least that large tends to zero. No measurability of `X i`
is required. -/
def TendstoInProbability {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [Dist E] (μ : ∀ i, Measure (Ω i)) (X : ∀ i, Ω i → E) (l : Filter ι)
    (c : E) : Prop :=
  ∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0)

/-- Convergence in probability on varying spaces is equivalent to vanishing deviation tails
at every positive distance threshold. -/
theorem tendstoInProbability_iff_dist {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {E : Type*} [Dist E] {μ : ∀ i, Measure (Ω i)} {X : ∀ i, Ω i → E} {l : Filter ι}
    {c : E} :
    TendstoInProbability μ X l c ↔
      ∀ ε > 0, Tendsto (fun i ↦ μ i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) :=
  Iff.rfl

/-- For a fixed measure `μ` and a pseudometric codomain, `TendstoInProbability` is Mathlib's
`TendstoInMeasure` to the constant function. Finiteness of `μ` is not required. -/
@[simp]
theorem tendstoInProbability_iff_tendstoInMeasure {ι Ω E : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace E] {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι} {c : E} :
    TendstoInProbability (fun _ ↦ μ) X l c ↔ TendstoInMeasure μ X l (fun _ ↦ c) :=
  tendstoInMeasure_iff_dist.symm

/-- **Tail transfer from center convergence and concentration.** If deterministic centers
`a : ι → E` converge to `c` along a filter `l` and, for a fixed threshold `0 < ε`, the measure of
the concentration tail `ε / 2 ≤ dist (X i ω) (a i)` on possibly varying measure spaces tends to
`0`, then the measure of `ε ≤ dist (X i ω) c` tends to `0` along `l`.
See `TendstoInProbability.of_tendsto_center` for the all-threshold conclusion. -/
theorem tendsto_measure_dist_ge_of_tendsto {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)}
    {X : (i : ι) → Ω i → E} {a : ι → E} {c : E}
    (ha : Tendsto a l (𝓝 c))
    {ε : ℝ} (hε : 0 < ε)
    (hfluc : Tendsto (fun i ↦ P i {ω | ε / 2 ≤ dist (X i ω) (a i)}) l (𝓝 0)) :
    Tendsto (fun i ↦ P i {ω | ε ≤ dist (X i ω) c}) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfluc
    (.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [Metric.tendsto_nhds.1 ha (ε / 2) (half_pos hε)] with i hi
  refine measure_mono fun ω hω ↦ ?_
  simp only [Set.mem_ofPred_eq] at hω ⊢
  linarith [dist_triangle (X i ω) (a i) c]

/-- If the centers `a i` tend to `c` and the deviation tails around them vanish at every
positive threshold, then `X` converges in probability to `c` on the varying measure spaces. -/
theorem TendstoInProbability.of_tendsto_center {ι E : Type*} [PseudoMetricSpace E] {l : Filter ι}
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {X : ∀ i, Ω i → E} {a : ι → E} {c : E} (ha : Tendsto a l (𝓝 c))
    (hfluc : ∀ ε > 0, Tendsto (fun i ↦ P i {ω | ε ≤ dist (X i ω) (a i)}) l (𝓝 0)) :
    TendstoInProbability P X l c :=
  tendstoInProbability_iff_dist.mpr fun ε hε ↦
    tendsto_measure_dist_ge_of_tendsto ha hε (hfluc (ε / 2) (half_pos hε))

/-- If the constants `c i` converge to `a`, then they converge to `a` in probability, as constant
functions. -/
theorem _root_.Filter.Tendsto.tendstoInProbability_const {ι E : Type*} [PseudoMetricSpace E]
    {l : Filter ι} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)}
    {c : ι → E} {a : E} (hc : Tendsto c l (𝓝 a)) :
    TendstoInProbability P (fun i _ ↦ c i) l a :=
  .of_tendsto_center hc fun ε hε ↦ by simpa [hε.not_ge] using tendsto_const_nhds

end TauCeti

namespace MeasureTheory.TendstoInMeasure

open Filter
open scoped Topology ENNReal

/-- Pairing functions preserves convergence in measure, without measurability or finiteness
assumptions on the measure, and along an arbitrary filter. -/
theorem prodMk {α ι E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂] {l : Filter ι}
    {f₁ : ι → α → E₁} {f₂ : ι → α → E₂} {g₁ : α → E₁} {g₂ : α → E₂}
    (h₁ : TendstoInMeasure μ f₁ l g₁) (h₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ (f₁ i x, f₂ i x)) l (fun x ↦ (g₁ x, g₂ x)) := by
  intro ε hε
  have hsum := (h₁ ε hε).add (h₂ ε hε)
  rw [zero_add] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ zero_le) fun i ↦ ?_
  simpa only [Prod.edist_eq, le_max_iff, Set.ofPred_or] using
    measure_union_le {x | ε ≤ edist (f₁ i x) (g₁ x)} {x | ε ≤ edist (f₂ i x) (g₂ x)}

/-- A continuous transformation preserves convergence in measure on a finite measure space
along an arbitrary filter, provided the transformed functions are eventually almost everywhere
strongly measurable. The transformation need not be uniformly continuous or bounded. -/
theorem continuous_comp {α ι E₁ E₂ : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂]
    {l : Filter ι} {f : ι → α → E₁} {g : α → E₁}
    (h : TendstoInMeasure μ f l g) {φ : E₁ → E₂} (hφ : Continuous φ)
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ φ (f i x)) μ) :
    TendstoInMeasure μ (fun i x ↦ φ (f i x)) l (fun x ↦ φ (g x)) := by
  classical
  rw [tendstoInMeasure_iff_tendsto_toNNReal]
  intro ε hε
  by_contra hbad
  obtain ⟨s, hs, hfreq⟩ := not_tendsto_iff_exists_frequently_notMem.1 hbad
  obtain ⟨δ, hδ, hsub⟩ := NNReal.nhds_zero_basis.mem_iff.1 hs
  let r : ℕ → ℝ≥0∞ := fun n ↦ (2⁻¹ : ℝ≥0∞) ^ n
  have hr : Tendsto r atTop (𝓝 0) :=
    ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
  have hselect (n : ℕ) : ∃ i, AEStronglyMeasurable (fun x ↦ φ (f i x)) μ ∧
      μ {x | r n ≤ edist (f i x) (g x)} ≤ r n ∧
      δ ≤ (μ {x | ε ≤ edist (φ (f i x)) (φ (g x))}).toNNReal := by
    have hrpos : 0 < r n := ENNReal.pow_pos (by norm_num) _
    have hevent := (h (r n) hrpos).eventually (gt_mem_nhds hrpos)
    obtain ⟨i, hi, hfi, hri⟩ := (hfreq.and_eventually (hf.and hevent)).exists
    exact ⟨i, hfi, hri.le, Set.notMem_Iio.1 (Set.notMem_subset hsub hi)⟩
  choose ns hmeas hbound hbadbound using hselect
  have hseq : TendstoInMeasure μ (fun n ↦ f (ns n)) atTop g := by
    apply TauCeti.tendstoInMeasure_of_tendsto_measure_rate_lt_edist hr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hr (fun _ ↦ zero_le)
    intro n
    have hsubset : {x | r n < edist (f (ns n) x) (g x)} ⊆
        {x | r n ≤ edist (f (ns n) x) (g x)} := by
      intro x hx
      simp only [Set.mem_ofPred_eq] at hx ⊢
      exact le_of_lt hx
    exact (measure_mono hsubset).trans (hbound n)
  obtain ⟨ks, _, hlim⟩ := hseq.exists_seq_tendsto_ae
  have hcomp := tendstoInMeasure_of_tendsto_ae (fun n ↦ hmeas (ks n))
    (hlim.mono fun x hx ↦ (hφ.tendsto (g x)).comp hx)
  have hzero := tendstoInMeasure_iff_tendsto_toNNReal.mp hcomp ε hε
  exact (not_lt_of_ge (ge_of_tendsto' hzero (fun n ↦ hbadbound (ks n)))) hδ

/-- A continuous binary transformation preserves convergence in measure on a finite measure
space along an arbitrary filter, provided the transformed functions are eventually
almost everywhere strongly measurable. -/
theorem continuous_comp₂ {α ι E₁ E₂ E₃ : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂]
    [PseudoEMetricSpace E₃] {l : Filter ι}
    {f₁ : ι → α → E₁} {f₂ : ι → α → E₂} {g₁ : α → E₁} {g₂ : α → E₂}
    (h₁ : TendstoInMeasure μ f₁ l g₁) (h₂ : TendstoInMeasure μ f₂ l g₂)
    {φ : E₁ → E₂ → E₃} (hφ : Continuous (Function.uncurry φ))
    (hf : ∀ᶠ i in l, AEStronglyMeasurable (fun x ↦ φ (f₁ i x) (f₂ i x)) μ) :
    TendstoInMeasure μ (fun i x ↦ φ (f₁ i x) (f₂ i x)) l
      (fun x ↦ φ (g₁ x) (g₂ x)) :=
  (h₁.prodMk h₂).continuous_comp hφ hf

end MeasureTheory.TendstoInMeasure

namespace MeasureTheory

open Filter Topology
open scoped ENNReal

/-- Sectionwise convergence in measure almost everywhere implies convergence in measure on a
product of two finite measures if the distances to the limit are eventually jointly measurable. -/
theorem tendstoInMeasure_prod_of_ae_tendstoInMeasure
    {α β E ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [EDist E]
    {μ : Measure α} {ν : Measure β} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {l : Filter ι} [l.IsCountablyGenerated] {f : ι → α × β → E} {g : α × β → E}
    (hf : ∀ᶠ i in l, Measurable (fun p ↦ edist (f i p) (g p)))
    (h : ∀ᵐ x ∂μ, TendstoInMeasure ν (fun n y ↦ f n (x, y)) l (fun y ↦ g (x, y))) :
    TendstoInMeasure (μ.prod ν) f l g := by
  intro ε hε
  let s (n : ι) := {p | ε ≤ edist (f n p) (g p)}
  have hs : ∀ᶠ i in l, MeasurableSet (s i) :=
    hf.mono fun _ hi ↦ measurableSet_le measurable_const hi
  refine Tendsto.congr' (hs.mono fun _ hi ↦ (Measure.prod_apply hi).symm) ?_
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ ν (Prod.mk x ⁻¹' s n)) l (𝓝 0) :=
    h.mono fun x hx ↦ hx ε hε
  simpa only [lintegral_zero] using tendsto_lintegral_filter_of_dominated_convergence
    (fun _ ↦ ν Set.univ) (hs.mono fun _ hi ↦ measurable_measure_prodMk_left hi)
    (Eventually.of_forall fun _ ↦ ae_of_all _ fun _ ↦ measure_mono (Set.subset_univ _))
    (by rw [lintegral_const]; finiteness) hlim

/-- Convergence in measure transfers to an absolutely continuous finite measure. No
measurability of the functions, finiteness of the original measure, or countability of the
index filter is required. In particular, convergence in probability survives an absolutely
continuous change of probability measure. -/
theorem TendstoInMeasure.mono_ac {α E ι : Type*} {_ : MeasurableSpace α}
    {μ ν : Measure α} [IsFiniteMeasure ν] [EDist E] {l : Filter ι}
    {f : ι → α → E} {g : α → E} (hf : TendstoInMeasure μ f l g) (hνμ : ν ≪ μ) :
    TendstoInMeasure ν f l g :=
  fun ε hε ↦ hνμ.tendsto_measure_zero (hf ε hε)

/-- Equivalent finite measures have the same convergent-in-measure families. This does not
assert preservation of any Lᵖ moment. -/
theorem tendstoInMeasure_iff_of_mutuallyAbsolutelyContinuous {α E ι : Type*}
    {_ : MeasurableSpace α} {μ ν : Measure α} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    [EDist E] {l : Filter ι} {f : ι → α → E} {g : α → E}
    (hμν : μ ≪ ν) (hνμ : ν ≪ μ) :
    TendstoInMeasure μ f l g ↔ TendstoInMeasure ν f l g :=
  ⟨fun h ↦ h.mono_ac hνμ, fun h ↦ h.mono_ac hμν⟩

/-- A family that converges in measure to `g` under `μ` and to `h` under `ν`, along a countably
generated filter, separates the two measures when `g` and `h` differ `μ`-almost everywhere: `μ`
and `ν` are mutually singular. No measurability of the functions and no finiteness of the
measures is required. The proof adapts the subsequence-extraction argument of Mathlib's
`MeasureTheory.tendstoInMeasure_ae_unique` to two measures. -/
theorem TendstoInMeasure.mutuallySingular {α ι E : Type*} {_ : MeasurableSpace α}
    {μ ν : Measure α} [EMetricSpace E] {u : Filter ι} [NeBot u] [IsCountablyGenerated u]
    {f : ι → α → E} {g h : α → E} (hμ : TendstoInMeasure μ f u g)
    (hν : TendstoInMeasure ν f u h) (hgh : ∀ᵐ x ∂μ, g x ≠ h x) : μ ⟂ₘ ν := by
  obtain ⟨ns, hns, hg⟩ := hμ.exists_seq_tendsto_ae'
  obtain ⟨ms, hms, hh⟩ := (hν.comp hns).exists_seq_tendsto_ae'
  -- Off a `μ`-null set the subsequence `f ∘ ns` tends to `g ≠ h`, and off a `ν`-null set its
  -- further subsequence tends to `h`; no point lies outside both null sets.
  refine .mk (ae_iff.1 (hgh.and hg)) (ae_iff.1 hh) fun x _ ↦ ?_
  simp only [Set.mem_union, Set.mem_ofPred_eq]
  exact not_and_or.1 fun ⟨⟨hne, hxg⟩, hxh⟩ ↦ hne (tendsto_nhds_unique (hxg.comp hms) hxh)

/-- **Markov's inequality in the limit.** If the integrals of extended nonnegative functions tend to
zero, every positive tail has vanishing measure, even on varying measure spaces. Measurability of
the functions is only needed eventually. -/
theorem tendsto_measure_ge_of_tendsto_lintegral {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)} {l : Filter ι} {X : ∀ i, Ω i → ℝ≥0∞}
    (hX : ∀ᶠ i in l, AEMeasurable (X i) (μ i))
    (hlim : Tendsto (fun i ↦ ∫⁻ ω, X i ω ∂μ i) l (𝓝 0)) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i {ω | ε ≤ X i ω}) l (𝓝 0) := by
  -- Markov's inequality at the finite level `min ε 1`
  have hδ : min ε 1 ≠ 0 := (lt_min hε one_pos).ne'
  have hδ' : min ε 1 ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_right _ _)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.Tendsto.div_const hlim (.inr hδ)) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hX] with i hi
  exact (measure_mono fun ω hω ↦ (min_le_left ε 1).trans hω).trans
    (meas_ge_le_lintegral_div hi hδ hδ')

/-- If the mean norms tend to zero, every positive norm tail has vanishing measure, even
on varying measure spaces. Integrability of the norms is only needed eventually. -/
theorem tendsto_measure_norm_ge_of_tendsto_integral_norm {ι E : Type*}
    [SeminormedAddCommGroup E]
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {μ : ∀ i, Measure (Ω i)}
    {l : Filter ι} {f : ∀ i, Ω i → E}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ ‖f i ω‖) (μ i))
    (hlim : Tendsto (fun i ↦ ∫ ω, ‖f i ω‖ ∂μ i) l (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ i {ω | ε ≤ ‖f i ω‖}) l (𝓝 0) := by
  have hlim' := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at hlim'
  have h := tendsto_measure_ge_of_tendsto_lintegral (X := fun i ω ↦ ENNReal.ofReal ‖f i ω‖)
    (hint.mono fun i hi ↦ hi.aemeasurable.ennreal_ofReal)
    (hlim'.congr' (hint.mono fun i hi ↦
      ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω ↦ norm_nonneg (f i ω))))
    (ENNReal.ofReal_pos.2 hε)
  simpa only [ENNReal.ofReal_le_ofReal_iff (norm_nonneg _)] using h

/-- Convergence in mean square, stated with the lower integral `∫⁻ ‖f k - g‖ₑ²`, implies
convergence in measure, for any measure and filter. Measurability of the deviations is needed only
eventually; no finiteness is assumed. -/
theorem tendstoInMeasure_of_tendsto_lintegral_enorm_sq {Ω E ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SeminormedAddCommGroup E]
    {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (hm : ∀ᶠ k in l, AEMeasurable (fun ω ↦ ‖f k ω - g ω‖ₑ) μ)
    (hlim : Tendsto (fun k ↦ ∫⁻ ω, ‖f k ω - g ω‖ₑ ^ 2 ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  refine tendstoInMeasure_iff_eNorm.2 fun ε hε _ ↦ ?_
  simpa only [ENNReal.pow_le_pow_left_iff two_ne_zero] using
    tendsto_measure_ge_of_tendsto_lintegral (hm.mono fun _ hk ↦ hk.pow_const 2) hlim
      (ENNReal.pow_pos hε 2)

/-- Convergence in mean square implies convergence in measure, for any measure and filter.
Integrability of the squared deviations is needed only eventually. -/
theorem tendstoInMeasure_of_tendsto_integral_norm_sq {Ω E ι : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [SeminormedAddCommGroup E]
    {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (hint : ∀ᶠ k in l, Integrable (fun ω ↦ ‖f k ω - g ω‖ ^ 2) μ)
    (hlim : Tendsto (fun k ↦ ∫ ω, ‖f k ω - g ω‖ ^ 2 ∂μ) l (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  refine tendstoInMeasure_of_tendsto_lintegral_enorm_sq (hint.mono fun k hk ↦ ?_) ?_
  · simpa only [Real.sqrt_sq (norm_nonneg _), ofReal_norm] using
      hk.aemeasurable.sqrt.ennreal_ofReal
  · have h := ENNReal.tendsto_ofReal hlim
    rw [ENNReal.ofReal_zero] at h
    refine h.congr' (hint.mono fun k hk ↦ ?_)
    rw [ofReal_integral_eq_lintegral_ofReal hk (.of_forall fun _ ↦ by positivity)]
    simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- If the second moment of `X i` is eventually at most `u i` and `u i / c i ^ 2` tends to `0`, then
`X i / c i` tends to `0` in measure. -/
theorem tendstoInMeasure_div_of_integral_sq_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {l : Filter ι} {X : ι → Ω → ℝ} {c u : ι → ℝ}
    (hint : ∀ᶠ i in l, Integrable (fun ω ↦ X i ω ^ 2) μ)
    (hle : ∀ᶠ i in l, ∫ ω, X i ω ^ 2 ∂μ ≤ u i) (hu : Tendsto (fun i ↦ u i / c i ^ 2) l (𝓝 0)) :
    TendstoInMeasure μ (fun i ω ↦ X i ω / c i) l fun _ ↦ 0 := by
  refine tendstoInMeasure_of_tendsto_integral_norm_sq
    (hint.mono fun i hi ↦ by simpa [div_pow] using hi.div_const _) ?_
  simp only [sub_zero, Real.norm_eq_abs, sq_abs, div_pow, integral_div]
  exact squeeze_zero' (.of_forall fun i ↦ by positivity)
    (hle.mono fun i hi ↦ div_le_div_of_nonneg_right hi (sq_nonneg _)) hu

/-- **Convergence in mean square gives an almost everywhere convergent subsequence.** If
`‖f n - g‖²` is eventually integrable and `∫ ‖f n - g‖² → 0`, then a subsequence of `f n`
converges to `g` almost everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto_integral_norm_sub_sq {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [SeminormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hint : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖f n x - g x‖ ^ 2) μ)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_integral_norm_sq hint h).exists_seq_tendsto_ae

/-- **Convergence in `L¹` gives an almost everywhere convergent subsequence.** If the `f n` and
`g` are almost everywhere strongly measurable and `∫⁻ ‖f n - g‖ₑ → 0`, then a subsequence of
`f n` converges to `g` almost everywhere. -/
theorem exists_subseq_ae_tendsto_of_tendsto_lintegral_enorm_sub {α E : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E] {f : ℕ → α → E} {g : α → E}
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (hg : AEStronglyMeasurable g μ)
    (h : Tendsto (fun n ↦ ∫⁻ x, ‖f n x - g x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∃ ns : ℕ → ℕ, StrictMono ns ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ f (ns k) x) atTop (𝓝 (g x)) :=
  (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero (h.congr fun n ↦
    (eLpNorm_one_eq_lintegral_eNorm ((hf n).sub hg)).symm)).exists_seq_tendsto_ae

/-- **Convergence in `Lᵖ` of extended nonnegative functions gives an almost everywhere convergent
sequence.** If `e i : α → ℝ≥0∞` satisfy `‖e i‖_p → 0` along a countably generated filter `l`, for
some `p ≠ 0`, then there is a sequence `ns k` tending to `l` along which `e (ns k) → 0` almost
everywhere. No measurability is assumed: the seminorms are eventually finite, which forces it. -/
theorem exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : p ≠ 0) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {e : ι → α → ℝ≥0∞} (he : Tendsto (fun i ↦ eLpNorm (e i) p μ) l (𝓝 0)) :
    ∃ ns : ℕ → ι, Tendsto ns atTop l ∧ ∀ᵐ x ∂μ, Tendsto (fun k ↦ e (ns k) x) atTop (𝓝 0) := by
  -- The real parts `(e i x).toReal` tend to `0` in measure.
  have hle (i : ι) : eLpNorm (fun x ↦ (e i x).toReal) p μ ≤ eLpNorm (e i) p μ := by
    by_cases hm : AEStronglyMeasurable (e i) μ
    · exact eLpNorm_mono_eNorm hm.aemeasurable.ennreal_toReal.aestronglyMeasurable fun x ↦ by
        rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, eNorm_eq_self]
        exact ENNReal.ofReal_toReal_le
    · simp [eLpNorm_of_not_aestronglyMeasurable hm]
  have hmeas : TendstoInMeasure μ (fun i x ↦ (e i x).toReal) l 0 :=
    tendstoInMeasure_of_tendsto_eLpNorm hp (tendsto_of_tendsto_of_tendsto_of_le_of_le
      tendsto_const_nhds he (fun _ ↦ zero_le) fun i ↦ by simpa using hle i)
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae'
  -- From some `K` on, the functions `e (ns k)` are finite almost everywhere.
  obtain ⟨K, hK⟩ :=
    eventually_atTop.1 (hns.eventually (he.eventually_lt_const ENNReal.zero_lt_top))
  have hfin : ∀ᵐ x ∂μ, ∀ k, e (ns (k + K)) x < ∞ :=
    ae_all_iff.2 fun k ↦ TauCeti.ae_lt_top_of_eLpNorm_ne_top hp (hK _ (Nat.le_add_left K k)).ne
  refine ⟨ns, hns, ?_⟩
  filter_upwards [hae, hfin] with x hx hxf
  rw [← tendsto_add_atTop_iff_nat K]
  have h := (ENNReal.continuous_ofReal.tendsto 0).comp ((tendsto_add_atTop_iff_nat K).2 hx)
  simp only [Function.comp_def, ENNReal.ofReal_zero] at h
  exact h.congr fun k ↦ ENNReal.ofReal_toReal (hxf k).ne

/-- **Domination by a finite sum gives an almost everywhere convergent sequence.** If
`e i ≤ ∑ k ∈ s, f k i` almost everywhere, simultaneously for all `i`, and `‖f k i‖_p → 0` along a
countably generated filter `l` for every `k ∈ s`, for some `p ≠ 0`, then there is a sequence `ns m`
tending to `l` along which `e (ns m) → 0` almost everywhere. No measurability is assumed. -/
theorem exists_seq_tendsto_ae_zero_of_le_sum {α ι κ : Type*} [MeasurableSpace α]
    {μ : Measure α} {p : ℝ≥0∞} (hp : p ≠ 0) {l : Filter ι} [l.NeBot] [l.IsCountablyGenerated]
    {s : Finset κ} {e : ι → α → ℝ≥0∞} {f : κ → ι → α → ℝ≥0∞}
    (hle : ∀ᵐ x ∂μ, ∀ i, e i x ≤ ∑ k ∈ s, f k i x)
    (hf : ∀ k ∈ s, Tendsto (fun i ↦ eLpNorm (f k i) p μ) l (𝓝 0)) :
    ∃ ns : ℕ → ι, Tendsto ns atTop l ∧ ∀ᵐ x ∂μ, Tendsto (fun m ↦ e (ns m) x) atTop (𝓝 0) := by
  classical
  -- Extract the almost everywhere convergent sequences of the summands one after the other.
  have key : ∃ ns : ℕ → ι, Tendsto ns atTop l ∧
      ∀ k ∈ s, ∀ᵐ x ∂μ, Tendsto (fun m ↦ f k (ns m) x) atTop (𝓝 0) := by
    clear hle
    induction s using Finset.induction_on with
    | empty => exact l.exists_seq_tendsto.imp fun _ h ↦ ⟨h, by simp⟩
    | insert a s ha ih =>
      obtain ⟨ns, hns, hae⟩ := ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)
      obtain ⟨n₂, hn₂, hae₂⟩ :=
        exists_seq_tendsto_ae_zero_of_tendsto_eLpNorm hp ((hf a (s.mem_insert_self a)).comp hns)
      refine ⟨ns ∘ n₂, hns.comp hn₂, fun k hk ↦ ?_⟩
      rcases Finset.mem_insert.1 hk with rfl | hk
      · exact hae₂
      · filter_upwards [hae k hk] with x hx using hx.comp hn₂
  obtain ⟨ns, hns, hae⟩ := key
  refine ⟨ns, hns, ?_⟩
  filter_upwards [(eventually_all_finset s).2 hae, hle] with x hx hxle
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum s hx) (fun _ ↦ zero_le) fun m ↦ hxle (ns m)

/-- **Domination by a finite sum preserves convergence to `0` in `Lᵖ`.** If the `e i` are almost
everywhere measurable, `e i ≤ ∑ k ∈ s, f k i` almost everywhere for every `i`, and
`‖f k i‖_p → 0` along `l` for every `k ∈ s`, for some `1 ≤ p`, then `‖e i‖_p → 0`. -/
theorem tendsto_eLpNorm_of_le_sum {α ι κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ≥0∞} (hp : 1 ≤ p) {l : Filter ι} {s : Finset κ} {e : ι → α → ℝ≥0∞}
    {f : κ → ι → α → ℝ≥0∞} (he : ∀ i, AEMeasurable (e i) μ)
    (hle : ∀ i, ∀ᵐ x ∂μ, e i x ≤ ∑ k ∈ s, f k i x)
    (hf : ∀ k ∈ s, Tendsto (fun i ↦ eLpNorm (f k i) p μ) l (𝓝 0)) :
    Tendsto (fun i ↦ eLpNorm (e i) p μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using tendsto_finsetSum s hf) (fun _ ↦ zero_le) fun i ↦ ?_
  calc eLpNorm (e i) p μ ≤ eLpNorm (∑ k ∈ s, f k i) p μ :=
        eLpNorm_mono_eNorm_ae (he i).aestronglyMeasurable (by
          filter_upwards [hle i] with x hx
          simpa using hx)
    _ ≤ ∑ k ∈ s, eLpNorm (f k i) p μ := eLpNorm_sum_le hp

/-- **An `L¹` limit of constants is almost everywhere constant.** If the constants `c n`
converge in `L¹(μ)` to `v`, for a nonzero measure `μ`, then `v` agrees almost everywhere with a
constant. -/
theorem exists_ae_eq_const_of_tendsto_lintegral_enorm_sub {α E : Type*} [MeasurableSpace α]
    {μ : Measure α} [NormedAddCommGroup E] (hμ : μ ≠ 0) {v : α → E}
    (hv : AEStronglyMeasurable v μ) {c : ℕ → E}
    (hc : Tendsto (fun n ↦ ∫⁻ x, ‖c n - v x‖ₑ ∂μ) atTop (𝓝 0)) :
    ∃ c₀ : E, ∀ᵐ x ∂μ, v x = c₀ := by
  obtain ⟨ns, -, hae⟩ := exists_subseq_ae_tendsto_of_tendsto_lintegral_enorm_sub
    (f := fun n _ ↦ c n) (fun _ ↦ aestronglyMeasurable_const) hv hc
  have : (ae μ).NeBot := ae_neBot.2 hμ
  obtain ⟨x₀, hx₀⟩ := hae.exists
  exact ⟨v x₀, hae.mono fun x hx ↦ tendsto_nhds_unique hx hx₀⟩

/-- **Pointwise bounds pass to limits in mean square.** If `‖f n - g‖²` is eventually integrable
and `∫ ‖f n - g‖² → 0`, each `φ x` is continuous and `φ x (f n x) ≤ c n` almost everywhere with
`c n → M`, then `φ x (g x) ≤ M` almost everywhere. -/
theorem ae_le_of_tendsto_integral_norm_sub_sq {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [SeminormedAddCommGroup E] {f : ℕ → α → E} {g : α → E} {φ : α → E → ℝ} {c : ℕ → ℝ} {M : ℝ}
    (hint : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖f n x - g x‖ ^ 2) μ)
    (h : Tendsto (fun n ↦ ∫ x, ‖f n x - g x‖ ^ 2 ∂μ) atTop (𝓝 0)) (hφ : ∀ x, Continuous (φ x))
    (hc : Tendsto c atTop (𝓝 M)) (hle : ∀ n, ∀ᵐ x ∂μ, φ x (f n x) ≤ c n) :
    ∀ᵐ x ∂μ, φ x (g x) ≤ M := by
  obtain ⟨ns, hns, hlim⟩ := exists_subseq_ae_tendsto_of_tendsto_integral_norm_sub_sq hint h
  exact TauCeti.ae_le_of_tendsto_of_tendsto_of_frequently (F₂ := fun k _ ↦ c (ns k))
    (G₂ := fun _ ↦ M) (hlim.mono fun x hx ↦ ((hφ x).tendsto (g x)).comp hx)
    (Eventually.of_forall fun _ ↦ hc.comp hns.tendsto_atTop)
    (Eventually.of_forall fun k ↦ hle (ns k)).frequently

section Algebra

variable {α ι 𝕜 E E₁ E₂ F R : Type*} {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι}

/-- A constant family of functions converges in measure to itself along any filter. -/
theorem tendstoInMeasure_const [PseudoEMetricSpace E] (g : α → E) :
    TendstoInMeasure μ (fun _ : ι ↦ g) l g := by
  intro ε hε
  simpa [edist_self, hε.ne'] using (tendsto_const_nhds : Tendsto (fun _ : ι ↦ (0 : ℝ≥0∞)) l (𝓝 0))

/-- A deterministic family `c : ι → E` converging to `c₀` in `E` converges to the constant
function `fun _ ↦ c₀` in measure on any measure space. -/
theorem _root_.Filter.Tendsto.tendstoInMeasure_const [PseudoEMetricSpace E]
    {c : ι → E} {c₀ : E} (hc : Tendsto c l (𝓝 c₀)) :
    TendstoInMeasure μ (fun i _ ↦ c i) l (fun _ ↦ c₀) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds tendsto_const_nhds
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [EMetric.tendsto_nhds.mp hc ε hε] with i hi
  simp [hi.not_ge]

/-- Post-composing with a uniformly continuous map preserves convergence in measure on any
measure space, without measurability hypotheses. -/
theorem TendstoInMeasure.uniformContinuous_comp [PseudoEMetricSpace E] [PseudoEMetricSpace F]
    {Φ : E → F} (hΦ : UniformContinuous Φ) {f : ι → α → E} {g : α → E}
    (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ Φ (f i x)) l (fun x ↦ Φ (g x)) := by
  intro ε hε
  obtain ⟨δ, hδ, hΦδ⟩ := EMetric.uniformContinuous_iff.mp hΦ ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hf δ hδ)
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq] at hx ⊢
  by_contra! hlt
  exact hx.not_gt (hΦδ hlt)

/-- Combining two families that converge in measure via a uniformly continuous binary operation
preserves convergence in measure on any measure space, without measurability hypotheses. -/
theorem TendstoInMeasure.uniformContinuous₂_comp [PseudoEMetricSpace E₁] [PseudoEMetricSpace E₂]
    [PseudoEMetricSpace F] {Ψ : E₁ → E₂ → F} (hΨ : UniformContinuous₂ Ψ)
    {f₁ : ι → α → E₁} {g₁ : α → E₁} {f₂ : ι → α → E₂} {g₂ : α → E₂}
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ Ψ (f₁ i x) (f₂ i x)) l (fun x ↦ Ψ (g₁ x) (g₂ x)) :=
  (hf₁.prodMk hf₂).uniformContinuous_comp hΨ

/-- Pointwise addition preserves convergence in measure in any uniform additive group and on
any measure space. -/
theorem TendstoInMeasure.add [AddGroup E] [PseudoEMetricSpace E] [IsUniformAddGroup E]
    {f₁ f₂ : ι → α → E} {g₁ g₂ : α → E}
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ f₁ i x + f₂ i x) l (fun x ↦ g₁ x + g₂ x) :=
  hf₁.uniformContinuous₂_comp uniformContinuous_add hf₂

/-- Pointwise negation preserves convergence in measure in any uniform additive group and on
any measure space. -/
theorem TendstoInMeasure.neg [AddGroup E] [PseudoEMetricSpace E] [IsUniformAddGroup E]
    {f : ι → α → E} {g : α → E} (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ -f i x) l (fun x ↦ -g x) :=
  hf.uniformContinuous_comp uniformContinuous_neg

/-- Pointwise subtraction preserves convergence in measure in any uniform additive group and on
any measure space. -/
theorem TendstoInMeasure.sub [AddGroup E] [PseudoEMetricSpace E] [IsUniformAddGroup E]
    {f₁ f₂ : ι → α → E} {g₁ g₂ : α → E}
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ f₁ i x - f₂ i x) l (fun x ↦ g₁ x - g₂ x) :=
  hf₁.uniformContinuous₂_comp uniformContinuous_sub hf₂

/-- **`Lᵖ` bounds pass to limits in measure.** If `f i → g` in measure along a countably generated
filter and eventually `f i` is a.e. strongly measurable with `Lᵖ` seminorm at most `C`, then the
`Lᵖ` seminorm of `g` is at most `C`. Mathlib's `eLpNorm_le_of_tendstoInMeasure` asks for the
measurability of every `f i`. -/
theorem TendstoInMeasure.eLpNorm_le [SeminormedAddGroup E] [l.NeBot] [l.IsCountablyGenerated]
    {f : ι → α → E} {g : α → E} {p C : ℝ≥0∞} (hf : TendstoInMeasure μ f l g)
    (hfm : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ) (hbound : ∀ᶠ i in l, eLpNorm (f i) p μ ≤ C) :
    eLpNorm g p μ ≤ C := by
  obtain ⟨n, hn, hP⟩ := exists_seq_forall_of_frequently (hbound.and hfm).frequently
  exact eLpNorm_le_of_tendstoInMeasure (.of_forall fun k ↦ (hP k).1) (hf.comp hn) fun k ↦ (hP k).2

/-- **Convergent `Lᵖ` bounds pass to limits in measure.** If `f i → g` in measure along a countably
generated filter, eventually `f i` is a.e. strongly measurable with `Lᵖ` seminorm at most `b i`,
and `b i → C`, then the `Lᵖ` seminorm of `g` is at most `C`. -/
theorem TendstoInMeasure.eLpNorm_le_of_tendsto [SeminormedAddGroup E] [l.NeBot]
    [l.IsCountablyGenerated] {f : ι → α → E} {g : α → E} {p C : ℝ≥0∞} {b : ι → ℝ≥0∞}
    (hf : TendstoInMeasure μ f l g) (hfm : ∀ᶠ i in l, AEStronglyMeasurable (f i) μ)
    (hbound : ∀ᶠ i in l, eLpNorm (f i) p μ ≤ b i) (hb : Tendsto b l (𝓝 C)) :
    eLpNorm g p μ ≤ C :=
  le_of_forall_gt_imp_ge_of_dense fun _ hc ↦
    hf.eLpNorm_le hfm (hbound.mp ((hb.eventually_le_const hc).mono fun _ hi h ↦ h.trans hi))

/-- Pointwise multiplication by a fixed scalar preserves convergence in measure whenever
constant scalar multiplication is uniformly continuous, on any measure space. -/
theorem TendstoInMeasure.const_smul [SMul 𝕜 E] [PseudoEMetricSpace E]
    [UniformContinuousConstSMul 𝕜 E] {f : ι → α → E} {g : α → E}
    (hf : TendstoInMeasure μ f l g) (c : 𝕜) :
    TendstoInMeasure μ (fun i x ↦ c • f i x) l (fun x ↦ c • g x) :=
  hf.uniformContinuous_comp (uniformContinuous_const_smul c)

/-- Pointwise scalar multiplication by a uniformly bounded function preserves convergence in
measure, with no measurability or finite-measure assumptions. -/
theorem TendstoInMeasure.bdd_smul [SeminormedAddCommGroup 𝕜] [PseudoMetricSpace E] [Zero E]
    [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] {c : α → 𝕜} {C : ℝ} {f : ι → α → E} {g : α → E}
    (hc : ∀ x, ‖c x‖ ≤ C) (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ c x • f i x) l (fun x ↦ c x • g x) :=
  tendstoInMeasure_iff_dist.2 fun ε hε ↦ by
    have hM : 0 < max C 1 := zero_lt_one.trans_le (le_max_right C 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendstoInMeasure_iff_dist.1 hf (ε / max C 1) (div_pos hε hM))
      (fun _ ↦ zero_le) fun i ↦ measure_mono fun x hx ↦ (div_le_iff₀' hM).2 <|
        hx.trans ((dist_smul_pair (c x) (f i x) (g x)).trans <| by
          rw [dist_zero_right]
          exact mul_le_mul_of_nonneg_right ((hc x).trans (le_max_left C 1)) dist_nonneg)

/-- A family dominated, eventually in the filter and almost everywhere, by a constant multiple of
a real family tending to `0` in measure tends to `0` in measure, with no measurability or
finite-measure assumptions. -/
theorem TendstoInMeasure.of_norm_le_mul [SeminormedAddCommGroup E] {f : ι → α → E}
    {g : ι → α → ℝ} {K : ℝ} (hg : TendstoInMeasure μ g l 0)
    (hle : ∀ᶠ i in l, ∀ᵐ x ∂μ, ‖f i x‖ ≤ K * g i x) :
    TendstoInMeasure μ f l 0 := by
  rw [tendstoInMeasure_iff_norm] at hg ⊢
  intro ε hε
  have hK : 0 < |K| + 1 := by positivity
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hg (ε / (|K| + 1)) (div_pos hε hK)) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hle] with i hi
  refine measure_mono_ae (hi.mono fun x hx hεx ↦ ?_)
  simp only [Set.mem_ofPred_eq, Pi.zero_apply, sub_zero] at hεx ⊢
  rw [div_le_iff₀ hK]
  calc ε ≤ ‖f i x‖ := hεx
    _ ≤ K * g i x := hx
    _ ≤ |K| * ‖g i x‖ := by rw [Real.norm_eq_abs, ← abs_mul]; exact le_abs_self _
    _ ≤ ‖g i x‖ * (|K| + 1) := by nlinarith [norm_nonneg (g i x)]

/-- Finite sums preserve convergence in measure in any uniform additive commutative group and on
any measure space. -/
theorem TendstoInMeasure.finset_sum {κ : Type*} [AddCommGroup E] [PseudoEMetricSpace E]
    [IsUniformAddGroup E] (s : Finset κ) {f : κ → ι → α → E} {g : κ → α → E}
    (hf : ∀ j ∈ s, TendstoInMeasure μ (f j) l (g j)) :
    TendstoInMeasure μ (fun i x ↦ ∑ j ∈ s, f j i x) l (fun x ↦ ∑ j ∈ s, g j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendstoInMeasure_const (μ := μ) (l := l) fun _ : α ↦ (0 : E)
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

/-- On a finite measure space, the measure of `{x | r ≤ dist (g x) y₀}` tends to `0` as
`r → ∞` for every almost-everywhere strongly measurable function `g`. Both finiteness of `μ`
and measurability of `g` are essential. -/
theorem tendsto_measure_dist_ge_atTop [PseudoMetricSpace E] [IsFiniteMeasure μ]
    {g : α → E} (hg : AEStronglyMeasurable g μ) (y₀ : E) :
    Tendsto (fun r : ℝ ↦ μ {x | r ≤ dist (g x) y₀}) atTop (𝓝 0) := by
  let g' : α → E := hg.mk g
  have hmeas : ∀ r : ℝ, MeasurableSet {x | r ≤ dist (g' x) y₀} := fun r ↦
    measurableSet_le measurable_const
      (hg.stronglyMeasurable_mk.dist stronglyMeasurable_const).measurable
  have hanti : Antitone (fun r : ℝ ↦ {x | r ≤ dist (g' x) y₀}) := fun r s hrs x hx ↦ by
    rw [Set.mem_ofPred_eq] at hx ⊢
    exact hrs.trans hx
  have hinter : (⋂ r : ℝ, {x | r ≤ dist (g' x) y₀}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    exact exists_gt (dist (g' x) y₀)
  have hlim := tendsto_measure_iInter_atTop (fun r ↦ (hmeas r).nullMeasurableSet) hanti
    ⟨0, measure_ne_top μ _⟩
  rw [hinter, measure_empty] at hlim
  refine hlim.congr fun r ↦ measure_congr ?_
  filter_upwards [hg.ae_eq_mk] with x hx
  simp [g', hx]

/-- On a finite measure space, the real measure of the upper tail `{x | r ≤ ‖g x‖}` tends to `0`
as `r → ∞` for every almost-everywhere strongly measurable function `g`. -/
theorem tendsto_measureReal_norm_ge_atTop [SeminormedAddGroup E] [IsFiniteMeasure μ]
    {g : α → E} (hg : AEStronglyMeasurable g μ) :
    Tendsto (fun r : ℝ ↦ μ.real {x | r ≤ ‖g x‖}) atTop (𝓝 0) := by
  simpa [measureReal_def, Function.comp_def, dist_zero_right] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (tendsto_measure_dist_ge_atTop hg 0)

/-- On a finite measure space, let extended nonnegative functions `f i` tend to zero in measure,
in the sense that their upper tails `{x | ε ≤ f i x}` have measure tending to zero. Then so do
their products with the extended norm of a fixed almost-everywhere strongly measurable function.
The values `f i x = ∞` are allowed, as for lower Lebesgue integrals. -/
theorem tendsto_measure_le_enorm_mul [SeminormedAddGroup E] [IsFiniteMeasure μ] {g : α → E}
    (hg : AEStronglyMeasurable g μ) {f : ι → α → ℝ≥0∞}
    (hf : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ μ {x | ε ≤ f i x}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ μ {x | ε ≤ ‖g x‖ₑ * f i x}) l (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  -- Outside a set of measure at most `η / 2`, the factor is bounded by some `R`.
  obtain ⟨R, hR⟩ := ((ENNReal.tendsto_nhds_zero.mp (tendsto_measure_dist_ge_atTop hg 0))
    (η / 2) hη2).exists
  have hRε : 0 < ε / ENNReal.ofReal R := ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (hf _ hRε) (η / 2) hη2] with i hi
  have hsub : {x | ε ≤ ‖g x‖ₑ * f i x} ⊆
      {x | R ≤ dist (g x) 0} ∪ {x | ε / ENNReal.ofReal R ≤ f i x} := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    by_cases hgx : R ≤ dist (g x) 0
    · exact Or.inl hgx
    · right
      have hle : ‖g x‖ₑ ≤ ENNReal.ofReal R := by
        rw [← ofReal_norm, ← dist_zero_right]
        exact ENNReal.ofReal_le_ofReal (not_le.mp hgx).le
      exact ENNReal.div_le_of_le_mul' (hx.trans (mul_le_mul_left hle _))
  calc μ {x | ε ≤ ‖g x‖ₑ * f i x}
      ≤ μ {x | R ≤ dist (g x) 0} + μ {x | ε / ENNReal.ofReal R ≤ f i x} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ η / 2 + η / 2 := add_le_add hR hi
    _ = η := ENNReal.add_halves η

/-- Deterministic four-tail deviation estimate for a binary map uniformly continuous on a ball:
outside the two cutoff tails for the limit pair `(g₁, g₂)` and the two proximity tails for
`(f₁, g₁)` and `(f₂, g₂)`, both pairs lie in `Metric.ball (y₁, y₂) (M + r)` at distance `< δ₀`,
so the output deviation is `< ε`. -/
private theorem measure_dist_ge_le_of_ball_bound [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    [PseudoMetricSpace F] {Ψ : E₁ × E₂ → F} {y₁ : E₁} {y₂ : E₂} {M r ε δ₀ δ : ℝ}
    (hδ₀ : δ ≤ δ₀) (hδr : δ ≤ r)
    (huc : ∀ p ∈ Metric.ball (y₁, y₂) (M + r), ∀ q ∈ Metric.ball (y₁, y₂) (M + r),
      dist p q < δ₀ → dist (Ψ p) (Ψ q) < ε)
    (f₁ g₁ : α → E₁) (f₂ g₂ : α → E₂) :
    μ {x | ε ≤ dist (Ψ (f₁ x, f₂ x)) (Ψ (g₁ x, g₂ x))} ≤
      (μ {x | M ≤ dist (g₁ x) y₁} + μ {x | M ≤ dist (g₂ x) y₂}) +
        (μ {x | δ ≤ dist (f₁ x) (g₁ x)} + μ {x | δ ≤ dist (f₂ x) (g₂ x)}) := by
  have hsub : {x | ε ≤ dist (Ψ (f₁ x, f₂ x)) (Ψ (g₁ x, g₂ x))} ⊆
      ({x | M ≤ dist (g₁ x) y₁} ∪ {x | M ≤ dist (g₂ x) y₂}) ∪
      ({x | δ ≤ dist (f₁ x) (g₁ x)} ∪ {x | δ ≤ dist (f₂ x) (g₂ x)}) := by
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    rcases hnot with ⟨⟨hg₁, hg₂⟩, ⟨hf₁, hf₂⟩⟩
    have hr : 0 < r := (dist_nonneg.trans_lt hf₁).trans_le hδr
    have hp₁ : (f₁ x, f₂ x) ∈ Metric.ball (y₁, y₂) (M + r) := by
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨(dist_triangle (f₁ x) (g₁ x) y₁).trans_lt (by linarith),
        (dist_triangle (f₂ x) (g₂ x) y₂).trans_lt (by linarith)⟩
    have hp₀ : (g₁ x, g₂ x) ∈ Metric.ball (y₁, y₂) (M + r) := by
      simp only [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by linarith, by linarith⟩
    have hp_dist : dist (f₁ x, f₂ x) (g₁ x, g₂ x) < δ₀ :=
      (max_lt hf₁ hf₂).trans_le hδ₀
    exact hx.not_gt (huc (f₁ x, f₂ x) hp₁ (g₁ x, g₂ x) hp₀ hp_dist)
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (measure_union_le _ _)))

/-- On a finite measure space, bounded scalar multiplication preserves convergence in measure
jointly in the scalar and vector families along any filter, provided both limit functions are
almost-everywhere strongly measurable. -/
theorem TendstoInMeasure.smul [Zero 𝕜] [Zero E] [PseudoMetricSpace 𝕜] [PseudoMetricSpace E]
    [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] [IsFiniteMeasure μ]
    {c : ι → α → 𝕜} {c₀ : α → 𝕜} {f : ι → α → E} {g : α → E}
    (hc₀ : AEStronglyMeasurable c₀ μ) (hg : AEStronglyMeasurable g μ)
    (hc : TendstoInMeasure μ c l c₀) (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ c i x • f i x) l (fun x ↦ c₀ x • g x) := by
  rw [tendstoInMeasure_iff_dist] at hc hf ⊢
  intro ε hε
  rw [ENNReal.tendsto_nhds_zero]
  intro η hη
  have hη2 : 0 < η / 2 := ENNReal.div_pos hη.ne' ENNReal.ofNat_ne_top
  have hη4 : 0 < η / 2 / 2 := ENNReal.div_pos hη2.ne' ENNReal.ofNat_ne_top
  -- Use tightness of the limit functions to confine `(c₀, g)` to a bounded ball up to `η / 2`.
  obtain ⟨N₁, hN₁⟩ := ENNReal.tendsto_atTop_zero.mp
    (tendsto_measure_dist_ge_atTop hc₀ 0) (η / 2 / 2) hη4
  obtain ⟨N₂, hN₂⟩ := ENNReal.tendsto_atTop_zero.mp
    (tendsto_measure_dist_ge_atTop hg 0) (η / 2 / 2) hη4
  let M : ℝ := max N₁ N₂
  have hMc₀ : μ {x | M ≤ dist (c₀ x) 0} ≤ η / 2 / 2 := hN₁ M (le_max_left _ _)
  have hMg : μ {x | M ≤ dist (g x) 0} ≤ η / 2 / 2 := hN₂ M (le_max_right _ _)
  -- Bounded scalar multiplication is uniformly continuous on the enlarged ball of radius `M + 1`.
  obtain ⟨δ₀, hδ₀, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (Metric.isBounded_ball (x := (0 : 𝕜 × E)) (r := M + 1)).uniformContinuousOn_smul ε hε
  let δ : ℝ := min δ₀ 1
  have hδ : 0 < δ := lt_min hδ₀ zero_lt_one
  -- Apply the four-tail measure bound once `c i` and `f i` are within `δ` of their limits.
  filter_upwards [(ENNReal.tendsto_nhds_zero.mp (hc δ hδ)) (η / 2 / 2) hη4,
    (ENNReal.tendsto_nhds_zero.mp (hf δ hδ)) (η / 2 / 2) hη4] with i hic hif
  calc μ {x | ε ≤ dist (c i x • f i x) (c₀ x • g x)}
      ≤ (μ {x | M ≤ dist (c₀ x) 0} + μ {x | M ≤ dist (g x) 0}) +
          (μ {x | δ ≤ dist (c i x) (c₀ x)} + μ {x | δ ≤ dist (f i x) (g x)}) :=
        measure_dist_ge_le_of_ball_bound (Ψ := fun p : 𝕜 × E ↦ p.1 • p.2)
          (min_le_left δ₀ 1) (min_le_right δ₀ 1) huc (c i) c₀ (f i) g
    _ ≤ (η / 2 / 2 + η / 2 / 2) + (η / 2 / 2 + η / 2 / 2) :=
        add_le_add (add_le_add hMc₀ hMg) (add_le_add hic hif)
    _ = η := by simp only [ENNReal.add_halves]

/-- On a finite measure space, multiplying by a deterministic scalar family `c i → c₀`
preserves convergence in measure when the limit function is almost-everywhere strongly
measurable. -/
theorem _root_.Filter.Tendsto.smul_tendstoInMeasure [Zero 𝕜] [Zero E] [PseudoMetricSpace 𝕜]
    [PseudoMetricSpace E] [SMul 𝕜 E] [IsBoundedSMul 𝕜 E] [IsFiniteMeasure μ]
    {c : ι → 𝕜} {c₀ : 𝕜} {f : ι → α → E} {g : α → E}
    (hc : Tendsto c l (𝓝 c₀)) (hg : AEStronglyMeasurable g μ)
    (hf : TendstoInMeasure μ f l g) :
    TendstoInMeasure μ (fun i x ↦ c i • f i x) l (fun x ↦ c₀ • g x) :=
  hc.tendstoInMeasure_const.smul aestronglyMeasurable_const hg hf

/-- On a finite measure space, bounded pointwise multiplication preserves convergence in measure
along any filter when both limit functions are almost-everywhere strongly measurable. -/
theorem TendstoInMeasure.mul [Zero R] [Mul R] [PseudoMetricSpace R] [IsBoundedSMul R R]
    [IsFiniteMeasure μ] {f₁ f₂ : ι → α → R} {g₁ g₂ : α → R}
    (hg₁ : AEStronglyMeasurable g₁ μ) (hg₂ : AEStronglyMeasurable g₂ μ)
    (hf₁ : TendstoInMeasure μ f₁ l g₁) (hf₂ : TendstoInMeasure μ f₂ l g₂) :
    TendstoInMeasure μ (fun i x ↦ f₁ i x * f₂ i x) l (fun x ↦ g₁ x * g₂ x) :=
  hf₁.smul hg₁ hg₂ hf₂

end Algebra

section CountablyGenerated

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {X : ι → Ω → E} {l : Filter ι}
  [l.IsCountablyGenerated]

/-- On a finite measure space, if almost every path of `X` converges to `g` along a countably
generated filter `l`, then `X` converges to `g` in measure along `l`. For sequences this is
`MeasureTheory.tendstoInMeasure_of_tendsto_ae`. -/
theorem tendstoInMeasure_of_tendsto_ae_of_isCountablyGenerated [PseudoEMetricSpace E]
    [IsFiniteMeasure μ] {g : Ω → E} (hX : ∀ᶠ i in l, AEStronglyMeasurable (X i) μ)
    (h : ∀ᵐ ω ∂μ, Tendsto (X · ω) l (𝓝 (g ω))) : TendstoInMeasure μ X l g := by
  refine fun ε hε ↦ tendsto_of_seq_tendsto fun v hv ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hv.eventually hX)
  rw [← tendsto_add_atTop_iff_nat N]
  exact tendstoInMeasure_of_tendsto_ae (fun n ↦ hN (n + N) (Nat.le_add_left N n))
    (h.mono fun ω hω ↦ (hω.comp hv).comp (tendsto_add_atTop_nat N)) ε hε

/-- If `X` converges to `g` in measure along `l` and almost every path of `X` has some limit
along `l`, then almost every path of `X` converges to `g` along `l`. -/
theorem TendstoInMeasure.ae_tendsto_of_ae_exists_tendsto [PseudoEMetricSpace E] {g : Ω → E}
    (hg : TendstoInMeasure μ X l g) (h : ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) l (𝓝 y)) :
    ∀ᵐ ω ∂μ, Tendsto (X · ω) l (𝓝 (g ω)) := by
  obtain rfl | hl := l.eq_or_neBot
  · simp
  obtain ⟨u, hu, hug⟩ := hg.exists_seq_tendsto_ae'
  filter_upwards [h, hug] with ω ⟨y, hy⟩ hω
  rwa [← (tendsto_nhds_unique_inseparable (hy.comp hu) hω).nhds_eq]

/-- On a finite measure space, if along every countable set of indices almost every path of `X` has
a limit along `l`, then `X` converges in measure along `l`. The exceptional event and the limit may
depend on the countable set. -/
theorem exists_tendstoInMeasure_of_forall_countable [PseudoEMetricSpace E] [IsFiniteMeasure μ]
    [l.NeBot] (hX : ∀ i, AEStronglyMeasurable (X i) μ)
    (h : ∀ T : Set ι, T.Countable → ∀ᵐ ω ∂μ, ∃ y, Tendsto (X · ω) (l ⊓ 𝓟 T) (𝓝 y)) :
    ∃ g, TendstoInMeasure μ X l g := by
  -- the candidate is the limit along one sequence `u`
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have hseq {T : Set ι} {v : ℕ → ι} (hv : Tendsto v atTop l) (hvT : Set.range v ⊆ T) :
      Tendsto v atTop (l ⊓ 𝓟 T) :=
    tendsto_inf.2 ⟨hv, tendsto_principal.2 (.of_forall fun n ↦ hvT (Set.mem_range_self n))⟩
  have hlim : ∀ᵐ ω ∂μ, ∃ y, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 y) :=
    (h _ (Set.countable_range u)).mono fun ω ⟨y, hy⟩ ↦ ⟨y, hy.comp (hseq hu Set.Subset.rfl)⟩
  classical
  let g : Ω → E := fun ω ↦
    if hω : ∃ y, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 y) then hω.choose else X (u 0) ω
  have hg : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X (u n) ω) atTop (𝓝 (g ω)) := by
    filter_upwards [hlim] with ω hω
    simpa only [g, dite_eq_left hω] using hω.choose_spec
  refine ⟨g, fun ε hε ↦ tendsto_of_seq_tendsto fun v hv ↦ ?_⟩
  -- along another sequence `v` the limit is the same: there is one along `u` and `v` jointly
  refine tendstoInMeasure_of_tendsto_ae (fun n ↦ hX (v n)) ?_ ε hε
  filter_upwards [hg, h _ ((Set.countable_range u).union (Set.countable_range v))] with ω hω ⟨y, hy⟩
  rw [(tendsto_nhds_unique_inseparable hω (hy.comp (hseq hu Set.subset_union_left))).nhds_eq]
  exact hy.comp (hseq hv Set.subset_union_right)

end CountablyGenerated

/-- On a finite measure space, the complements of events that are eventually null-measurable and
contain almost every point eventually along a countably generated filter have measure tending to
`0`. -/
theorem tendsto_measure_compl_of_ae_eventually_mem {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {G : ι → Set α} (hG : ∀ᶠ i in l, NullMeasurableSet (G i) μ)
    (hmem : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ G i) :
    Tendsto (fun i ↦ μ (G i)ᶜ) l (𝓝 0) := by
  have hlim := ENNReal.Tendsto.sub tendsto_const_nhds
    (TauCeti.tendsto_measure_of_ae_eventually_mem hmem) (.inl (measure_ne_top μ Set.univ))
  rw [tsub_self] at hlim
  exact hlim.congr' <| hG.mono fun i hi ↦ (measure_compl₀ hi (measure_ne_top μ _)).symm

/-- **Almost everywhere convergence implies convergence in measure**, for `ℝ≥0∞`-valued
functions on a finite measure space tending to `0` along any countably generated filter, such as
`atTop` on `ℕ × ℕ`. They need only be almost everywhere measurable eventually along the filter. -/
theorem tendsto_measure_ge_of_ae_tendsto_zero {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {f : ι → α → ℝ≥0∞} (hf : ∀ᶠ i in l, AEMeasurable (f i) μ)
    (h : ∀ᵐ x ∂μ, Tendsto (fun i ↦ f i x) l (𝓝 0)) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    Tendsto (fun i ↦ μ {x | ε ≤ f i x}) l (𝓝 0) := by
  simpa only [Set.compl_ofPred, not_lt] using
    tendsto_measure_compl_of_ae_eventually_mem (G := fun i ↦ {x | f i x < ε})
      (hf.mono fun i hi ↦ nullMeasurableSet_lt hi aemeasurable_const)
      (h.mono fun x hx ↦ hx.eventually_lt_const (pos_iff_ne_zero.2 hε))

/-- On a finite measure space, fixed-threshold tail convergence to `0` of measurable `ℝ≥0∞`-valued
errors transfers along any countably generated filter to another measurable error family that is
dominated by it eventually in the filter for almost every sample point. -/
theorem tendsto_measure_ge_of_ae_eventually_le {α ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [IsFiniteMeasure μ] {l : Filter ι} [l.IsCountablyGenerated]
    {E F : ι → α → ℝ≥0∞} (hE : ∀ i, Measurable (E i)) (hF : ∀ i, Measurable (F i))
    {ε : ℝ≥0∞} (hlim : Tendsto (fun i ↦ μ {x | ε ≤ F i x}) l (𝓝 0))
    (hle : ∀ᵐ x ∂μ, ∀ᶠ i in l, E i x ≤ F i x) :
    Tendsto (fun i ↦ μ {x | ε ≤ E i x}) l (𝓝 0) := by
  let B (i : ι) : Set α := {x | ε ≤ E i x} \ {x | ε ≤ F i x}
  have hB : Tendsto (fun i ↦ μ (B i)) l (𝓝 0) := by
    simpa using tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (As := B) l
      MeasurableSet.empty
      (fun i ↦ (measurableSet_le measurable_const (hE i)).diff
        (measurableSet_le measurable_const (hF i)))
      (hle.mono fun x hx ↦ hx.mono fun i hi ↦ by
        simp only [B, Set.mem_sdiff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
          not_and, not_not]
        exact fun hεE ↦ hεE.trans hi)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa only [add_zero] using hlim.add hB) (fun _ ↦ zero_le) fun i ↦
    (measure_mono fun x hx ↦ by simp only [B, Set.mem_union, Set.mem_sdiff]; tauto).trans
      (measure_union_le _ _)

/-- Monotonicity in the inner measure transfers convergence to `0` in `ν`-measure of lower
integrals `y ↦ ∫⁻ x, f i x y ∂μ₂` to any dominated inner measure `μ₁ ≤ μ₂`, with no
measurability or finiteness assumptions. -/
theorem tendsto_measure_lintegral_mono {α β ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {μ₁ μ₂ : Measure α} {ν : Measure β}
    (hμ : μ₁ ≤ μ₂) {l : Filter ι} {f : ι → α → β → ℝ≥0∞}
    (he : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, f i x y ∂μ₂}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, f i x y ∂μ₁}) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (he ε hε)
    (fun _ ↦ zero_le) fun _ ↦ measure_mono fun _ hω ↦ hω.trans (lintegral_mono' hμ le_rfl)

/-- If `‖f i x y‖ₑ ≤ ‖ξ y‖ₑ * ‖g i x y‖ₑ` with `ξ` uniformly norm-bounded and the slice square
lower integrals `y ↦ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ` converge to `0` in `ν`-measure along `l`, then so
do the slice square lower integrals of `f i`. Neither measurability nor finiteness of `μ` or `ν`
is needed. -/
theorem tendsto_measure_lintegral_enorm_sq_bdd_mul {α β ι E F G : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}
    [ENorm E] [ENorm F] [SeminormedAddCommGroup G] {l : Filter ι}
    {f : ι → α → β → E} {g : ι → α → β → F} {ξ : β → G} {C : ℝ}
    (hC : ∀ y, ‖ξ y‖ ≤ C)
    (he : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0))
    (hle : ∀ i x y, ‖f i x y‖ₑ ≤ ‖ξ y‖ₑ * ‖g i x y‖ₑ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0) := by
  let M : NNReal := ⟨max C 1, by positivity⟩
  have hM0 : (M : ℝ≥0∞) ≠ 0 :=
    ENNReal.coe_ne_zero.mpr (NNReal.coe_pos.mp (lt_of_lt_of_le zero_lt_one (le_max_right _ _))).ne'
  have hξM (y : β) : ‖ξ y‖ₑ ≤ M := by
    rw [eNorm_le_coe, ← NNReal.coe_le_coe, coe_nnNorm]; exact (hC y).trans (le_max_left _ _)
  have hM2_pos : (0 : ℝ≥0∞) < (M : ℝ≥0∞) ^ 2 := sq (M : ℝ≥0∞) ▸ ENNReal.mul_pos hM0 hM0
  have hM2_top : (M : ℝ≥0∞) ^ 2 ≠ ∞ := ENNReal.pow_ne_top ENNReal.coe_ne_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (he (ε / (M : ℝ≥0∞) ^ 2) (ENNReal.div_pos hε.ne' hM2_top))
    (fun _ ↦ zero_le) fun i ↦ measure_mono fun y hy ↦ ?_
  rw [Set.mem_ofPred_eq, ENNReal.div_le_iff_le_mul (Or.inl hM2_pos.ne') (Or.inl hM2_top), mul_comm]
  exact hy.trans <| (lintegral_mono fun x ↦ ((pow_le_pow_left (hle i x y) 2).trans_eq
    (mul_pow _ _ 2)).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left (hξM y) 2)
      zero_le)).trans_eq (lintegral_const_mul' _ _ hM2_top)

/-- If eventually in `l`, for every `y`, the squared norm `x ↦ ‖f i x y‖ₑ ^ 2` of the first
slice is `μ`-almost-everywhere measurable, and the slice square lower integrals
`y ↦ ∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ` and `y ↦ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ` both converge to `0` in
`ν`-measure along `l`, then so does the slice square lower integral of `f i + g i`. -/
theorem tendsto_measure_lintegral_enorm_add_sq {α β ι E : Type*}
    {mα : MeasurableSpace α} {mβ : MeasurableSpace β} {μ : Measure α} {ν : Measure β}
    [SeminormedAddCommGroup E] {l : Filter ι} {f g : ι → α → β → E}
    (hf : ∀ᶠ i in l, ∀ y, AEMeasurable (fun x ↦ ‖f i x y‖ₑ ^ 2) μ)
    (he₁ : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0))
    (he₂ : ∀ ε : ℝ≥0∞, 0 < ε → Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    Tendsto (fun i ↦ ν {y | ε ≤ ∫⁻ x, ‖f i x y + g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0) := by
  have hδ : 0 < ε / 4 := ENNReal.div_pos hε.ne' (by norm_num)
  have hsum : Tendsto (fun i ↦ ν {y | ε / 4 ≤ ∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ} +
      ν {y | ε / 4 ≤ ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ}) l (𝓝 0) := by
    simpa using (he₁ _ hδ).add (he₂ _ hδ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
    (.of_forall fun _ ↦ zero_le) (hf.mono fun i hi ↦ (measure_mono fun y hy ↦ ?_).trans
      (measure_union_le _ _))
  have hbd : (∫⁻ x, ‖f i x y + g i x y‖ₑ ^ 2 ∂μ) ≤
      2 * ((∫⁻ x, ‖f i x y‖ₑ ^ 2 ∂μ) + ∫⁻ x, ‖g i x y‖ₑ ^ 2 ∂μ) := by
    simpa only [Pi.zero_apply, sub_zero, sub_neg_eq_add, eNorm_neg] using
      TauCeti.lintegral_enorm_sub_sq_le_two_mul (f := (f i · y)) (g := fun x ↦ -g i x y)
        (h := 0) (by simpa only [Pi.zero_apply, sub_zero] using hi y)
  by_contra hnot
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
  have h4 : (2 : ℝ≥0∞) * (ε / 4 + ε / 4) ≤ ε := by
    calc (2 : ℝ≥0∞) * (ε / 4 + ε / 4) = 4 * (ε / 4) := by ring
      _ ≤ ε := ENNReal.mul_div_le
  exact (hy.trans hbd).not_gt <|
    (ENNReal.mul_lt_mul_right (by norm_num) (by norm_num)
      (ENNReal.add_lt_add hnot.1 hnot.2)).trans_le h4

/-- **A finite union bound along a filter.** If each of finitely many events `A j i` has measure
tending to zero along `l` and `B i` is eventually covered a.e., then `P i (B i)` tends to zero.
The sample spaces and measures may vary with the index, and no measurability is needed because
the statement uses outer measures. -/
theorem tendsto_measure_of_ae_subset_biUnion_finset {ι J : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} {l : Filter ι} (s : Finset J)
    {A : J → (i : ι) → Set (Ω i)} {B : (i : ι) → Set (Ω i)}
    (hA : ∀ j ∈ s, Tendsto (fun i ↦ P i (A j i)) l (𝓝 0))
    (hB : ∀ᶠ i in l, B i ≤ᵐ[P i] ⋃ j ∈ s, A j i) :
    Tendsto (fun i ↦ P i (B i)) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using tendsto_finsetSum s hA) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hB] with i hi
  exact (measure_mono_ae hi).trans (measure_biUnion_finset_le s _)

/-- **A finite union bound along a filter.** If each of finitely many events `A j i` has measure
tending to zero along `l` and `B i` is eventually covered by them, then `P i (B i)` tends to zero.
The sample spaces and measures may vary with the index, and no measurability is needed because
the statement uses outer measures. -/
theorem tendsto_measure_of_subset_biUnion_finset {ι J : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} {l : Filter ι} (s : Finset J)
    {A : J → (i : ι) → Set (Ω i)} {B : (i : ι) → Set (Ω i)}
    (hA : ∀ j ∈ s, Tendsto (fun i ↦ P i (A j i)) l (𝓝 0))
    (hB : ∀ᶠ i in l, B i ⊆ ⋃ j ∈ s, A j i) :
    Tendsto (fun i ↦ P i (B i)) l (𝓝 0) :=
  tendsto_measure_of_ae_subset_biUnion_finset s hA (hB.mono fun _ hi ↦ ae_of_all _ hi)

/-- An event eventually covered almost surely by two events of vanishing measure
has vanishing measure. -/
theorem tendsto_measure_of_ae_subset_union {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} {l : Filter ι}
    {A B C : (i : ι) → Set (Ω i)}
    (hA : Tendsto (fun i ↦ P i (A i)) l (𝓝 0)) (hB : Tendsto (fun i ↦ P i (B i)) l (𝓝 0))
    (hC : ∀ᶠ i in l, C i ≤ᵐ[P i] A i ∪ B i) : Tendsto (fun i ↦ P i (C i)) l (𝓝 0) := by
  refine tendsto_measure_of_ae_subset_biUnion_finset (Finset.univ : Finset Bool)
    (A := fun b i ↦ if b then B i else A i) (fun b _ ↦ Bool.rec hA hB b) ?_
  refine hC.mono fun i hi ↦ hi.mono fun x hx h ↦ ?_
  exact (hx h).elim (fun ha ↦ Set.mem_biUnion (Finset.mem_univ false) ha)
    (fun hb ↦ Set.mem_biUnion (Finset.mem_univ true) hb)

/-- Finite families converge in measure as soon as each component does, without measurability or
finiteness assumptions on the measure, and along an arbitrary filter. -/
theorem TendstoInMeasure.pi {α ι κ : Type*} [Fintype κ] {E : κ → Type*} [MeasurableSpace α]
    {μ : Measure α} [∀ k, PseudoEMetricSpace (E k)] {l : Filter ι} {f : ι → ∀ k, α → E k}
    {g : ∀ k, α → E k} (h : ∀ k, TendstoInMeasure μ (fun i ↦ f i k) l (g k)) :
    TendstoInMeasure μ (fun i x k ↦ f i k x) l (fun x k ↦ g k x) := fun ε hε ↦
  tendsto_measure_of_subset_biUnion_finset Finset.univ (fun k _ ↦ h k ε hε) <|
    .of_forall fun i x hx ↦ by simpa [edist_pi_def, Finset.le_sup_iff hε] using hx

/-- Moving-threshold tail-measure transfer along an arbitrary filter: if `E k x ≤ F k x`
eventually outside exceptional sets `B k` of vanishing measure, `rate k ≤ δ k` eventually, and
`μ {x | rate k ≤ F k x} → 0`, then `μ {x | δ k ≤ E k x} → 0`. No measurability of the functions
or exceptional sets, nor finiteness of `μ`, is required. -/
theorem tendsto_measure_ge_of_eventually_le {α β ι : Type*} {mα : MeasurableSpace α}
    {μ : Measure α} [Preorder β] {l : Filter ι}
    {E F : ι → α → β} {rate δ : ι → β} {B : ι → Set α}
    (hδ : ∀ᶠ k in l, rate k ≤ δ k)
    (hB : Tendsto (fun k ↦ μ (B k)) l (𝓝 0))
    (hF : Tendsto (fun k ↦ μ {x | rate k ≤ F k x}) l (𝓝 0))
    (hdom : ∀ᶠ k in l, ∀ x, x ∉ B k → E k x ≤ F k x) :
    Tendsto (fun k ↦ μ {x | δ k ≤ E k x}) l (𝓝 0) := by
  refine tendsto_measure_of_subset_biUnion_finset (Finset.univ : Finset Bool)
    (A := fun b k ↦ if b then B k else {x | rate k ≤ F k x})
    (fun b _ ↦ Bool.rec hF hB b) ((hδ.and hdom).mono fun k ⟨hk, hdomk⟩ x hx ↦ ?_)
  by_cases hxB : x ∈ B k
  · exact Set.mem_biUnion (Finset.mem_univ true) hxB
  · exact Set.mem_biUnion (Finset.mem_univ false) (hk.trans (hx.trans (hdomk x hxB)))

/-- Convergence in measure transfers to a family `f'` that differs from the convergent family `f`
only on events whose measures tend to `0`. No measurability is needed, since only the
monotonicity and subadditivity of the outer measure are used. -/
theorem TendstoInMeasure.congr_of_tendsto_measure_ne {α ι E : Type*} [MeasurableSpace α]
    {μ : Measure α} [EDist E] {l : Filter ι} {f f' : ι → α → E} {g : α → E}
    (h_tendsto : TendstoInMeasure μ f l g)
    (h : Tendsto (fun i ↦ μ {x | f i x ≠ f' i x}) l (𝓝 0)) : TendstoInMeasure μ f' l g :=
  fun ε hε ↦ tendsto_measure_ge_of_eventually_le (rate := fun _ ↦ ε) (δ := fun _ ↦ ε)
    (.of_forall fun _ ↦ le_rfl) h (h_tendsto ε hε)
    (.of_forall fun i x hx ↦ by rw [not_not.1 hx])

open scoped NNReal in
/-- **Continuity in measure from a linear bound on changes.** A process `X` indexed by `ℝ≥0` is
continuous in measure at every time if, for a constant `C ≠ ∞`, its values at times `a ≤ b`
differ on a set of measure at most `(b - a) C`. No measurability is needed. -/
theorem tendstoInMeasure_of_measure_ne_le_mul {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [PseudoEMetricSpace E] {X : ℝ≥0 → α → E} {C : ℝ≥0∞} (hC : C ≠ ∞)
    (h : ∀ a b, a ≤ b → μ {x | X b x ≠ X a x} ≤ ((b - a : ℝ≥0) : ℝ≥0∞) * C) (t : ℝ≥0) :
    TendstoInMeasure μ X (𝓝 t) (X t) := by
  refine (tendstoInMeasure_const (X t)).congr_of_tendsto_measure_ne ?_
  have hle (u : ℝ≥0) : μ {x | X t x ≠ X u x} ≤ edist u t * C := by
    rw [eDist_nnDist, NNReal.nnDist_eq]
    rcases le_total u t with hut | htu
    · refine (h u t hut).trans ?_
      gcongr
      exact le_max_right _ _
    · simp_rw [ne_comm (a := X t _)]
      refine (h t u htu).trans ?_
      gcongr
      exact le_max_left _ _
  have hlim : Tendsto (fun u : ℝ≥0 ↦ edist u t * C) (𝓝 t) (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const
      (tendsto_id.edist (tendsto_const_nhds : Tendsto (fun _ : ℝ≥0 ↦ t) (𝓝 t) (𝓝 t)))
      (Or.inr hC)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hle

/-- Convergence to `0` in outer measure of the upper tails is stable under deterministic
perturbations that tend to `0`: if `d i x ≤ e i x + c i` with `c i → 0`, and
`μ {x | ε < e i x} → 0` for every `ε > 0`, then `μ {x | ε < d i x} → 0` for every `ε > 0`. No
measurability of the functions, nor finiteness of `μ`, is required. -/
theorem tendsto_measure_lt_of_le_add {α ι : Type*} {mα : MeasurableSpace α} (μ : Measure α)
    {l : Filter ι} {d e : ι → α → ℝ} {c : ι → ℝ} (hc : Tendsto c l (𝓝 0))
    (hle : ∀ i x, d i x ≤ e i x + c i)
    (he : ∀ ε > 0, Tendsto (fun i ↦ μ {x | ε < e i x}) l (𝓝 0)) :
    ∀ ε > 0, Tendsto (fun i ↦ μ {x | ε < d i x}) l (𝓝 0) := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (he (ε / 2) (half_pos hε))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hc.eventually (gt_mem_nhds (half_pos hε))] with i hi
  refine measure_mono fun x (hx : ε < d i x) ↦ (?_ : ε / 2 < e i x)
  linarith [hle i x]

/-- Almost everywhere vanishing above a moving real threshold passes to an `Lᵖ` limit. -/
theorem Lp.ae_eq_zero_of_lt_of_tendsto {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {p : ENNReal} [Fact (1 ≤ p)]
    {u : ℕ → Lp E p μ} {v : Lp E p μ} {a : ℕ → ℝ} {t : ℝ} {w : α → ℝ}
    (hu : Tendsto u atTop (𝓝 v)) (ha : Tendsto a atTop (𝓝 t))
    (hs : ∀ n, ∀ᵐ ξ ∂μ, a n < w ξ → u n ξ = 0) :
    ∀ᵐ ξ ∂μ, t < w ξ → v ξ = 0 := by
  obtain ⟨ns, hns, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  have hall : ∀ᵐ ξ ∂μ, ∀ n, a (ns n) < w ξ → u (ns n) ξ = 0 :=
    ae_all_iff.mpr fun n ↦ hs (ns n)
  filter_upwards [hae, hall] with ξ hξ hξn hx
  have he : (fun n ↦ u (ns n) ξ) =ᶠ[atTop] fun _ ↦ 0 :=
    ((ha.comp hns.tendsto_atTop).eventually (gt_mem_nhds hx)).mono fun n hn ↦ hξn n hn
  exact tendsto_nhds_unique hξ (tendsto_const_nhds.congr' he.symm)

/-- **Localization of convergence in measure.** Suppose that for each level `R` the family
`f` and its limit `g` agree on a set `A R` with families `F R` converging in measure to `G R`,
and that the complements of the sets `A R` have measure tending to zero along a nontrivial
filter. Then `f` converges in measure to `g`. Neither the sets `A R` nor the functions need be
measurable. -/
theorem tendstoInMeasure_of_eqOn_of_tendsto_measure_compl {α ι κ E : Type*} [EDist E]
    {m : MeasurableSpace α} {μ : Measure α} {l : Filter ι} {L : Filter κ} [L.NeBot]
    {f : ι → α → E} {g : α → E} {F : κ → ι → α → E} {G : κ → α → E} {A : κ → Set α}
    (hF : ∀ R, TendstoInMeasure μ (F R) l (G R))
    (hf : ∀ R i, Set.EqOn (f i) (F R i) (A R)) (hg : ∀ R, Set.EqOn g (G R) (A R))
    (hA : Tendsto (fun R ↦ μ (A R)ᶜ) L (𝓝 0)) :
    TendstoInMeasure μ f l g := by
  intro ε hε
  refine ENNReal.tendsto_nhds_zero.2 fun η hη ↦ ?_
  have hη₂ : 0 < η / 2 := ENNReal.half_pos hη.ne'
  obtain ⟨R, hR⟩ := (ENNReal.tendsto_nhds_zero.1 hA (η / 2) hη₂).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.1 (hF R ε hε) (η / 2) hη₂] with i hi
  calc
    _ ≤ μ ({x | ε ≤ edist (F R i x) (G R x)} ∪ (A R)ᶜ) := measure_mono fun x hx ↦ by
        by_cases hxA : x ∈ A R
        · left
          simpa only [Set.mem_ofPred_eq, hf R i hxA, hg R hxA] using hx
        · exact Or.inr hxA
    _ ≤ μ {x | ε ≤ edist (F R i x) (G R x)} + μ (A R)ᶜ := measure_union_le _ _
    _ ≤ η / 2 + η / 2 := add_le_add hi hR
    _ = η := ENNReal.add_halves η

end MeasureTheory

namespace Topology.IsInducing

open Filter MeasureTheory Set
open scoped Topology

/-- For a family of tests inducing the topology, convergence in measure to a constant is
equivalent to convergence of each test. The sample spaces and measures may vary, and the
filter is arbitrary. No measurability is needed because the statement uses outer measures. -/
theorem tendsto_measure_notMem_nhds_iff {X J E ι : Type*} [TopologicalSpace X]
    [PseudoMetricSpace E] {T : X → J → E} (hT : IsInducing T)
    {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] (P : (i : ι) → Measure (Ω i))
    (Y : (i : ι) → Ω i → X) (l : Filter ι) (x : X) :
    (∀ U ∈ 𝓝 x, Tendsto (fun i ↦ P i {ω | Y i ω ∉ U}) l (𝓝 0)) ↔
      ∀ j ε, 0 < ε →
        Tendsto (fun i ↦ P i {ω | ε ≤ dist (T (Y i ω) j) (T x j)}) l (𝓝 0) := by
  classical
  constructor
  · intro h j ε hε
    have hU : {y | dist (T y j) (T x j) < ε} ∈ 𝓝 x :=
      ((continuous_apply j).comp hT.continuous).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ hε)
    simpa only [mem_ofPred_eq, not_lt] using h _ hU
  · intro h U hU
    rw [hT.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := mem_comap.1 hU
    rw [nhds_pi, Filter.mem_pi'] at hV
    obtain ⟨s, W, hW, hWV⟩ := hV
    choose δ hδ hδW using fun j ↦ Metric.mem_nhds_iff.1 (hW j)
    refine tendsto_measure_of_subset_biUnion_finset s (fun j _ ↦ h j (δ j) (hδ j))
      (Eventually.of_forall fun i ω hω ↦ ?_)
    simp only [mem_iUnion, mem_ofPred_eq]
    by_contra! hgood
    exact hω (hVU (hWV fun j hj ↦ hδW j (hgood j hj)))

end Topology.IsInducing

namespace IsCompact

open Filter MeasureTheory Set
open scoped ENNReal Topology Uniformity

/-- **Continuity in measure is uniform on compact sets.** If `X s` tends to `X t` in measure as
`s → t`, for every time `t` in the compact set `K`, then for all `ε, η > 0` there is an entourage
`V` of the space of times such that `X s` and `X t` are at distance at least `ε` with measure at
most `η` whenever `s ∈ K` and `(t, s) ∈ V`. The time `t` need not lie in `K`, and no measurability
is assumed. -/
theorem exists_mem_uniformity_forall_measure_le_edist_le {T Ω E : Type*}
    [UniformSpace T] {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [PseudoEMetricSpace E]
    {X : T → Ω → E} {K : Set T} (hK : IsCompact K)
    (hX : ∀ t ∈ K, TendstoInMeasure μ X (𝓝 t) (X t)) {ε η : ℝ≥0∞} (hε : 0 < ε) (hη : 0 < η) :
    ∃ V ∈ 𝓤 T, ∀ s ∈ K, ∀ t, (t, s) ∈ V → μ {ω | ε ≤ edist (X s ω) (X t ω)} ≤ η := by
  have hU (r) (hr : r ∈ K) : {t | μ {ω | ε / 2 ≤ edist (X t ω) (X r ω)} ≤ η / 2} ∈ 𝓝 r :=
    (hX r hr _ (ENNReal.half_pos hε.ne')).eventually_le_const (ENNReal.half_pos hη.ne')
  obtain ⟨V, hV, hball⟩ := lebesgue_number_lemma_nhds hK hU
  refine ⟨V, hV, fun s hs t hst ↦ ?_⟩
  obtain ⟨r, hr⟩ := hball s hs
  calc μ {ω | ε ≤ edist (X s ω) (X t ω)}
      ≤ μ ({ω | ε / 2 ≤ edist (X s ω) (X r ω)} ∪ {ω | ε / 2 ≤ edist (X t ω) (X r ω)}) := by
        refine measure_mono fun ω hω ↦ ?_
        by_contra hnot
        simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hnot hω
        refine (hω.trans (edist_triangle_right _ _ (X r ω))).not_gt ?_
        simpa using ENNReal.add_lt_add hnot.1 hnot.2
    _ ≤ η / 2 + η / 2 :=
        (measure_union_le _ _).trans (add_le_add (hr (refl_mem_uniformity hV)) (hr hst))
    _ = η := ENNReal.add_halves η

end IsCompact

namespace TauCeti

open Filter MeasureTheory
open scoped ENNReal Topology

section WeakTypeConvergence

variable {X Y E F ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] {μ : Measure X} {ν : Measure Y}
  {T : (X → E) → Y → F}

/-- An operator that is additive almost everywhere on integrable functions and satisfies a
weak-type `(1, 1)` bound with finite constant sends a family converging in `L¹` to an integrable
function `f` to a family converging to `T f` in measure. The members of the family are not assumed
integrable: convergence makes `g i - f` integrable eventually along `l`. -/
theorem tendstoInMeasure_of_weakType_of_tendsto_eLpNorm
    {C₁ : ℝ≥0∞} (hC₁ : C₁ ≠ ∞)
    (hadd : ∀ f g, Integrable f μ → Integrable g μ → T (f + g) =ᵐ[ν] T f + T g)
    (hweak : ∀ f, Integrable f μ → ∀ t : ℝ≥0∞,
      t * ν {y | t < ‖T f y‖ₑ} ≤ C₁ * ∫⁻ x, ‖f x‖ₑ ∂μ)
    {l : Filter ι} {g : ι → X → E} {f : X → E} (hf : Integrable f μ)
    (hL1 : Tendsto (fun i ↦ eLpNorm (g i - f) 1 μ) l (𝓝 0)) :
    TendstoInMeasure ν (fun i ↦ T (g i)) l (T f) := by
  have hint : ∀ᶠ i in l, Integrable (g i - f) μ :=
    (hL1.eventually_lt_const ENNReal.zero_lt_top).mono fun i hi ↦
      memLp_one_iff_integrable.1 ((memLp_iff_eLpNorm_of_pos zero_lt_one).2 hi)
  rw [tendstoInMeasure_iff_eNorm]
  intro ε hε hεtop
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
  have hbound : ∀ᶠ i in l, ν {y | ε ≤ ‖T (g i) y - T f y‖ₑ} ≤
      ((ε / 2)⁻¹ * C₁) * eLpNorm (g i - f) 1 μ := by
    filter_upwards [hint] with i hi
    have hdiff : T (g i) - T f =ᵐ[ν] T (g i - f) := by
      have h := (hadd (g i - f) f hi hf).sub (ae_eq_refl (T f))
      rwa [sub_add_cancel, add_sub_cancel_right] at h
    have h1 : ν {y | ε ≤ ‖T (g i) y - T f y‖ₑ} ≤ ν {y | ε / 2 < ‖T (g i - f) y‖ₑ} := by
      refine measure_mono_ae ?_
      filter_upwards [hdiff] with y hy hle
      rw [← hy, Pi.sub_apply]
      exact (ENNReal.half_lt_self hε.ne' hεtop).trans_le hle
    refine h1.trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable, mul_assoc,
      ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (Or.inl hε2.ne')
        (Or.inl (ENNReal.div_ne_top hεtop (by norm_num))), mul_comm]
    exact hweak (g i - f) hi (ε / 2)
  have hmul : Tendsto (fun i ↦ ((ε / 2)⁻¹ * C₁) * eLpNorm (g i - f) 1 μ) l (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul hL1
      (Or.inr (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hε2.ne') hC₁))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul
    (.of_forall fun _ ↦ zero_le) hbound

end WeakTypeConvergence

end TauCeti
