/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Regular
import TauCeti.MeasureTheory.Measure.AbsolutelyContinuous
import TauCeti.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Convergence estimates for Bochner integrals

## `L¹` convergence

`L¹` convergence is often produced in the Bochner form `∫ ω, ‖f i ω - g ω‖ ∂μ → 0` but consumed
in the seminorm form `eLpNorm (f i - g) 1 μ → 0` (for instance by
`MeasureTheory.tendstoInMeasure_of_tendsto_eLpNorm`).

* `tendsto_eLpNorm_one_of_tendsto_integral_norm_sub` converts the former into the latter.
* `tendsto_lintegral_enorm_of_tendsto_integral_norm` converts the vanishing of the
  integrals of `‖f j‖` over sets `B j`, for `f j` eventually integrable on `B j`, into that
  of the lower Lebesgue integrals of `‖f j‖ₑ`.

The conversion is `MeasureTheory.ofReal_integral_norm_eq_lintegral_eNorm`, whose home is
`Mathlib.MeasureTheory.Integral.Bochner.Basic`, plus continuity of `ENNReal.ofReal` at `0`.

* `tendsto_integral_smul_of_tendsto_lintegral_enorm_sub` turns `L¹(s)` convergence into
  convergence of integrals against an almost everywhere bounded scalar multiplier vanishing
  almost everywhere outside `s`.
* `TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub`: uniform convergence on a set of finite
  measure sends the lower integrals `∫⁻_s ‖f i - g‖ₑ` to `0`, which is `L¹` convergence on that set
  when the differences are almost everywhere strongly measurable.
* `TendstoUniformlyOn.tendsto_setIntegral_norm_sub_of_ae_eq_of_notMem`: if moreover `s` is
  measurable and eventually `f i = g` almost everywhere on `t i` off `s`, then
  `∫_{t i} ‖f i - g‖ → 0`, for sets `t i` which may vary with `i`, as when the domain of
  integration is rescaled with the index.
* `TendstoUniformly.tendsto_integral_smul_of_integrable`: integrals against a fixed integrable
  weight `w` converge along any filter when scalar multipliers, in a space acting boundedly on the
  codomain of `w`, converge uniformly to `f`, with `f • w` integrable and the products `fs i • w`
  eventually almost everywhere strongly measurable.
* `tendsto_integral_smul_of_tendstoUniformlyOn`: integrals against a compactly supported weight,
  continuous on its support, pass to limits of maps, eventually continuous on the support of the
  weight, that converge uniformly on that support.
* `TauCeti.MeasureTheory.tendsto_integral_smul_of_tendsto_of_norm_le`: integrals against an
  integrable weight, with no support condition, pass to limits in the compact-open topology of
  continuous functions bounded by a common constant, for a measure inner regular for compact sets
  on sets of finite measure: most of the weight is carried by a compact set, on which the
  convergence is uniform, and the bound controls the rest.
* `TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn`: integrals over a compact measurable
  set pass to uniform limits of maps eventually continuous on that set.
* `norm_integral_smul_sub_integral_smul_le` and `norm_integral_smul_sub_le` bound the change of
  such an integral when the weight is perturbed uniformly on a finite-measure or compact set.

## Termwise integration

* `hasSum_integral_smul_of_tsum_norm_le`: a series of functions whose sum of norms is bounded can
  be integrated term by term against an integrable function.
* `MeasureTheory.Integrable.hasSum_integral_pow_smul`: for an integrable `g` and an almost
  everywhere strongly measurable `q`, with values in a normed division ring that acts boundedly on
  the values of `g`, such that `‖q‖ ≤ r < 1` almost everywhere, `∫ (1 - q)⁻¹ • g` is the sum over
  `k` of `∫ q ^ k • g`.

## Integrals against measures of small mass

* `tendsto_integral_of_tendsto_measureReal_univ`: integrals of functions eventually bounded by a
  common constant on a set `s` against finite measures carried by `s`, with total mass tending
  to zero, tend to zero.
* `tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn`: the same for functions
  converging uniformly on a compact set `K` to a function continuous on `K`, against measures
  carried by `K`.

## Integrals against varying probability measures

* `tendsto_integral_of_tendsto_measureReal_lt`: for nonnegative integrable functions `f i` with
  integral at most `c` against probability measures `P i`, on spaces which may vary with `i`, the
  integrals tend to `c` as soon as `P i {f i < c - ε}` tends to zero for every `ε > 0`.

## Bounded convergence on a set of finite measure

A function bounded by a constant `c` and vanishing outside a set `S` of finite measure is
dominated by the integrable function equal to `c` on `S`, so dominated convergence applies with the
constant bound alone.

* `tendsto_integral_of_norm_le_of_support_subset`: bounded convergence for functions that are
  uniformly bounded and vanish outside a fixed set of finite measure.

## Sets of small `|h|`-mass

* `MeasureTheory.Integrable.tendsto_setIntegral_of_tendsto_setIntegral_abs`: if measurable sets
  `B i` lie where an integrable real function `h` does not vanish and `∫_{B i} |h| → 0` along a
  filter, then `∫_{B i} g → 0` for every integrable `g`. On `{h ≠ 0}` the finite measure with
  density `‖g‖` is absolutely continuous with respect to the measure with density `|h|`, so this
  is `MeasureTheory.Measure.AbsolutelyContinuous.tendsto_measure_zero`.
-/

public section

open MeasureTheory Filter
open scoped ENNReal NNReal Function Topology

namespace TauCeti.MeasureTheory

/-- **`L¹` convergence in Bochner form is `eLpNorm _ 1` convergence.** If `∫ ‖f i - g‖ → 0` along
`l` and the differences `f i - g` are eventually integrable, then `eLpNorm (f i - g) 1 μ → 0`. -/
theorem tendsto_eLpNorm_one_of_tendsto_integral_norm_sub {Ω E ι : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] {μ : Measure Ω} {l : Filter ι} {f : ι → Ω → E} {g : Ω → E}
    (hf : ∀ᶠ i in l, Integrable (f i - g) μ)
    (h : Tendsto (fun i => ∫ ω, ‖f i ω - g ω‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i - g) 1 μ) l (𝓝 0) := by
  refine Tendsto.congr' ?_ (by
    simpa only [ENNReal.ofReal_zero] using (ENNReal.continuous_ofReal.tendsto 0).comp h)
  filter_upwards [hf] with i hi
  rw [eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hi]
  simp only [Function.comp_apply, Pi.sub_apply]

/-- If the integrals of `‖f j‖` over the sets `B j` tend to zero, and `f j` is eventually
integrable on `B j`, then the lower Lebesgue integrals of `‖f j‖ₑ` over `B j` tend to zero. -/
theorem tendsto_lintegral_enorm_of_tendsto_integral_norm {α E ι : Type*} {m : MeasurableSpace α}
    [NormedAddCommGroup E] {μ : Measure α} {l : Filter ι} {f : ι → α → E} {B : ι → Set α}
    (hf : ∀ᶠ j in l, IntegrableOn (f j) (B j) μ)
    (h : Tendsto (fun j ↦ ∫ x in B j, ‖f j x‖ ∂μ) l (𝓝 0)) :
    Tendsto (fun j ↦ ∫⁻ x in B j, ‖f j x‖ₑ ∂μ) l (𝓝 0) := by
  refine (ENNReal.tendsto_ofReal h).congr' ?_ |>.trans ?_
  · filter_upwards [hf] with j hj
    exact ofReal_integral_norm_eq_lintegral_eNorm hj
  · rw [ENNReal.ofReal_zero]

/-- **Termwise integration of a bounded series against an integrable function.** Let `f` be
integrable, and let `W i` be countably many almost everywhere strongly measurable functions with
`∑ i, ‖W i x‖` convergent and at most `C` for almost all `x`. Then `∑ i, ∫ f • W i` converges to
`∫ f • ∑ i, W i`. -/
theorem hasSum_integral_smul_of_tsum_norm_le {α 𝕜 F J : Type*} [MeasurableSpace α] [NormedRing 𝕜]
    [NormedAddCommGroup F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] [NormedSpace ℝ F] [Countable J]
    {μ : Measure α} {f : α → 𝕜} (hf : Integrable f μ) {W : J → α → F} {C : ℝ}
    (hW : ∀ i, AEStronglyMeasurable (W i) μ) (hs : ∀ᵐ x ∂μ, Summable fun i ↦ ‖W i x‖)
    (hC : ∀ᵐ x ∂μ, ∑' i, ‖W i x‖ ≤ C) :
    HasSum (fun i ↦ ∫ x, f x • W i x ∂μ) (∫ x, f x • ∑' i, W i x ∂μ) := by
  by_cases hF : CompleteSpace F; swap
  · simp [integral_of_not_completeSpace hF, hasSum_zero]
  have hi i : Integrable (fun x ↦ f x • W i x) μ := hf.smul_bdd C (hW i) <| by
    filter_upwards [hs, hC] with x hsx hCx
    exact (hsx.le_tsum i fun _ _ ↦ norm_nonneg _).trans hCx
  rw [integral_congr_ae (g := fun x ↦ ∑' i, f x • W i x) <| by
    filter_upwards [hs] with x hsx
    exact (hsx.of_norm.tsum_const_smul (f x)).symm]
  refine hasSum_integral_of_summable_integral_norm hi
    (summable_of_sum_le (c := ∫ x, ‖f x‖ * C ∂μ) (fun _ ↦ by positivity) fun t ↦ ?_)
  rw [← integral_finsetSum _ fun i _ ↦ (hi i).norm]
  refine integral_mono_ae (integrable_finsetSum _ fun i _ ↦ (hi i).norm) (hf.norm.mul_const C) ?_
  filter_upwards [hs, hC] with x hsx hCx
  refine (Finset.sum_le_sum fun i _ ↦ norm_smul_le (f x) (W i x)).trans ?_
  rw [← Finset.mul_sum]
  gcongr
  exact (hsx.sum_le_tsum t fun _ _ ↦ norm_nonneg _).trans hCx

/-- **Termwise integration of a geometric series.** Let `g` be integrable, and let `q` be almost
everywhere strongly measurable with values in a normed division ring that acts boundedly on the
values of `g`. If `‖q‖ ≤ r < 1` almost everywhere, then `∫ (1 - q)⁻¹ • g` is the sum over `k` of
`∫ q ^ k • g`. -/
theorem _root_.MeasureTheory.Integrable.hasSum_integral_pow_smul {α 𝕜 E : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E] {g : α → E} (hg : Integrable g μ)
    {q : α → 𝕜} (hq : AEStronglyMeasurable q μ) {r : ℝ} (hr : r < 1) (hqr : ∀ᵐ a ∂μ, ‖q a‖ ≤ r) :
    HasSum (fun k : ℕ ↦ ∫ a, q a ^ k • g a ∂μ) (∫ a, (1 - q a)⁻¹ • g a ∂μ) := by
  -- The ratio of the dominating series is `max r 0`, since `r` may be negative if `μ = 0`.
  refine hasSum_integral_of_dominated_convergence (fun k a ↦ max r 0 ^ k * ‖g a‖)
    (fun k ↦ (hq.pow k).smul hg.aestronglyMeasurable) (fun k ↦ ?_)
    (.of_forall fun a ↦ (summable_geometric_of_lt_one (le_max_right r 0)
      (max_lt hr zero_lt_one)).mul_right _) ?_ ?_
  · filter_upwards [hqr] with a ha
    refine (norm_smul_le _ _).trans ?_
    rw [norm_pow]
    gcongr
    exact ha.trans (le_max_left r 0)
  · simp only [tsum_mul_right]
    exact hg.norm.const_mul _
  · filter_upwards [hqr] with a ha
    exact (hasSum_geometric_of_norm_lt_one (ha.trans_lt hr)).smul_const (g a)

/-- Integrals against measures `ν i` carried by a set `s`, whose masses tend to zero, of functions
eventually bounded on `s` by a common constant tend to zero. -/
theorem tendsto_integral_of_tendsto_measureReal_univ {α G ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {L : Filter ι} {s : Set α} {ν : ι → Measure α}
    [∀ i, IsFiniteMeasure (ν i)] (hνs : ∀ i, ν i sᶜ = 0)
    (hν : Tendsto (fun i => (ν i).real Set.univ) L (𝓝 0)) {f : ι → α → G} {C : ℝ}
    (hf : ∀ᶠ i in L, ∀ w ∈ s, ‖f i w‖ ≤ C) :
    Tendsto (fun i => ∫ w, f i w ∂ν i) L (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by simpa using hν.const_mul C)
  filter_upwards [hf] with i hi
  have hνae : ∀ᵐ w ∂ν i, w ∈ s := mem_ae_iff.2 (hνs i)
  exact norm_integral_le_of_norm_le_const (hνae.mono hi)

/-- Integrals of functions converging uniformly on a compact set `K` to a function continuous on
`K`, against measures carried by `K` with total mass tending to zero, tend to zero. -/
theorem tendsto_integral_of_tendsto_measureReal_univ_of_tendstoUniformlyOn {E G ι : Type*}
    [TopologicalSpace E] [MeasurableSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {L : Filter ι} {K : Set E} (hK : IsCompact K)
    {ν : ι → Measure E} [∀ i, IsFiniteMeasure (ν i)]
    (hνK : ∀ i, ν i Kᶜ = 0) (hν : Tendsto (fun i => (ν i).real Set.univ) L (𝓝 0))
    {f : ι → E → G} {g : E → G} (hg : ContinuousOn g K) (hfg : TendstoUniformlyOn f g L K) :
    Tendsto (fun i => ∫ w, f i w ∂ν i) L (𝓝 0) := by
  obtain ⟨Cg, hCg⟩ := hK.exists_bound_of_continuousOn hg
  refine tendsto_integral_of_tendsto_measureReal_univ (s := K) hνK hν (C := Cg + 1) ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hfg 1 one_pos] with i hi w hw
  have h1 := hi w hw
  rw [dist_comm, dist_eq_norm] at h1
  linarith [norm_le_norm_add_norm_sub' (f i w) (g w), hCg w hw]

/-- For each `i`, let `P i` be a probability measure on a space `Ω i` which may vary with `i`, and
let `f i` be a real function on `Ω i` which, eventually along `l`, is almost everywhere nonnegative
and integrable with integral at most `c`. If `f i` is asymptotically at least `c` in probability,
that is, if the `P i`-mass of `{ω | f i ω < c - ε}` tends to `0` for every `ε > 0`, then the
integrals of the `f i` tend to `c`. -/
theorem tendsto_integral_of_tendsto_measureReal_lt {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] {P : ∀ i, Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {f : ∀ i, Ω i → ℝ} {c : ℝ} (hf_nonneg : ∀ᶠ i in l, 0 ≤ᵐ[P i] f i)
    (hf_int : ∀ᶠ i in l, Integrable (f i) (P i)) (hf_le : ∀ᶠ i in l, ∫ ω, f i ω ∂P i ≤ c)
    (h : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real {ω | f i ω < c - ε}) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ ω, f i ω ∂P i) l (𝓝 c) := by
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ hf_le.mono fun i hi ↦ hi.trans_lt ha⟩
  rcases lt_or_ge a 0 with ha0 | ha0
  · filter_upwards [hf_nonneg] with i hi using ha0.trans_le (integral_nonneg_of_ae hi)
  -- Markov's inequality at a level `b` strictly between `a` and `c` bounds the integral below by
  -- `b * (1 - P i {f i < b})`, which tends to `b`.
  obtain ⟨b, hab, hbc⟩ := exists_between ha
  have hlim : Tendsto (fun i ↦ b * (1 - (P i).real {ω | f i ω < b})) l (𝓝 b) := by
    simpa using ((h (c - b) (sub_pos.2 hbc)).const_sub 1).const_mul b
  filter_upwards [hf_nonneg, hf_int, hlim.eventually_const_lt hab] with i hnonneg hint hi
  have hcompl := Measure.one_sub_measureReal_compl_le (P i) {ω | b ≤ f i ω}
  simp only [Set.compl_ofPred, not_le] at hcompl
  exact hi.trans_le ((mul_le_mul_of_nonneg_left (by linarith) (ha0.trans hab.le)).trans
    (mul_meas_ge_le_integral_of_nonneg hnonneg hint b))

/-- If `a i → b` in `L¹(s)`, then the integrals `∫ x, c x • a i x ∂μ` converge to
`∫ x, c x • b x ∂μ` for an almost everywhere bounded scalar multiplier `c` vanishing
almost everywhere outside `s`.
The approximating pairings need only be eventually integrable, and the limiting pairing
needs only to be almost everywhere strongly measurable. -/
theorem tendsto_integral_smul_of_tendsto_lintegral_enorm_sub {α 𝕜 F ι : Type*}
    [MeasurableSpace α] [SeminormedRing 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F] {μ : Measure α} {s : Set α} {l : Filter ι}
    {c : α → 𝕜} {K : ℝ}
    (hK : ∀ᵐ x ∂μ, ‖c x‖ ≤ K) (hcsupp : ∀ᵐ x ∂μ, x ∉ s → c x = 0)
    {a : ι → α → F} {b : α → F} (ha : ∀ᶠ i in l, Integrable (fun x => c x • a i x) μ)
    (hb : AEStronglyMeasurable (fun x => c x • b x) μ)
    (hab : Tendsto (fun i => ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l (𝓝 0)) :
    Tendsto (fun i => ∫ x, c x • a i x ∂μ) l (𝓝 (∫ x, c x • b x ∂μ)) := by
  refine tendsto_integral_of_L1 (fun x => c x • b x) hb ha ?_
  have hlim : Tendsto (fun i => ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ) l
      (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hab
      (Or.inr ENNReal.ofReal_ne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) fun i => ?_
  calc ∫⁻ x, ‖c x • a i x - c x • b x‖ₑ ∂μ
      ≤ ∫⁻ x, s.indicator (fun x => ENNReal.ofReal K * ‖a i x - b x‖ₑ) x ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [hK, hcsupp] with x hxK hxsupp
        rw [← smul_sub]
        by_cases hxs : x ∈ s
        · rw [Set.indicator_of_mem hxs]
          refine eNorm_smul_le.trans ?_
          gcongr
          simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal hxK
        · simp [Set.indicator_of_notMem hxs, hxsupp hxs]
    _ ≤ ∫⁻ x in s, ENNReal.ofReal K * ‖a i x - b x‖ₑ ∂μ :=
        lintegral_indicator_le _ _
    _ = ENNReal.ofReal K * ∫⁻ x in s, ‖a i x - b x‖ₑ ∂μ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- **Uniform convergence on a set of finite measure sends the lower integrals of the differences
to `0`.** If `f i → g` uniformly on a set `s` with `μ s ≠ ∞`, then
`∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ → 0`. This is `L¹` convergence on `s` when the differences
`f i - g` are almost everywhere strongly measurable; neither the set nor the functions need be
measurable. -/
theorem _root_.TendstoUniformlyOn.tendsto_setLIntegral_enorm_sub {α E ι : Type*}
    [MeasurableSpace α] [SeminormedAddCommGroup E] {μ : Measure α} {s : Set α} {l : Filter ι}
    {f : ι → α → E} {g : α → E} (h : TendstoUniformlyOn f g l s) (hμs : μ s ≠ ∞) :
    Tendsto (fun i => ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ) l (𝓝 0) := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨η, hη, hηε⟩ := ENNReal.exists_nnreal_pos_mul_lt hμs hε.ne'
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 h η (by exact_mod_cast hη)] with i hi
  calc ∫⁻ x in s, ‖f i x - g x‖ₑ ∂μ ≤ ∫⁻ _ in s, (η : ℝ≥0∞) ∂μ := by
        refine setLIntegral_mono measurable_const fun x hx => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (by simpa [dist_eq_norm'] using (hi x hx).le)
    _ = η * μ s := setLIntegral_const _ _
    _ ≤ ε := hηε.le

/-- **`L¹` convergence from uniform convergence on a set carrying the differences.** If `f i → g`
uniformly on a measurable set `K` of finite measure and eventually `f i = g` almost everywhere on
`s i` off `K`, then `∫_{s i} ‖f i - g‖ → 0`, for sets `s i` which may vary with `i`, as when the
domain of integration is rescaled with the index. -/
theorem _root_.TendstoUniformlyOn.tendsto_setIntegral_norm_sub_of_ae_eq_of_notMem {X F ι : Type*}
    [MeasurableSpace X] [NormedAddCommGroup F] {μ : Measure X} {l : Filter ι} {f : ι → X → F}
    {g : X → F} {K : Set X} (h : TendstoUniformlyOn f g l K) (hK : MeasurableSet K)
    (hμK : μ K ≠ ∞) {s : ι → Set X}
    (hf : ∀ᶠ i in l, ∀ᵐ x ∂μ.restrict (s i), x ∉ K → f i x = g x) :
    Tendsto (fun i ↦ ∫ x in s i, ‖f i x - g x‖ ∂μ) l (𝓝 0) := by
  have hlim := h.tendsto_setLIntegral_enorm_sub hμK
  refine squeeze_zero' (.of_forall fun i ↦ integral_nonneg fun _ ↦ norm_nonneg _) ?_
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim)
  filter_upwards [hf, hlim.eventually_ne ENNReal.zero_ne_top] with i hi hfin
  -- The integrand vanishes on `s i` off `K`, so its integral over `s i` is at most its integral
  -- over `K`.
  have hind : ∀ᵐ x ∂μ.restrict (s i),
      ‖f i x - g x‖ₑ ≤ K.indicator (fun x ↦ ‖f i x - g x‖ₑ) x := hi.mono fun x hx ↦ by
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK]
    · rw [hx hxK, sub_self, eNorm_zero]
      exact zero_le
  calc ∫ x in s i, ‖f i x - g x‖ ∂μ ≤ (∫⁻ x in s i, ‖f i x - g x‖ₑ ∂μ).toReal := by
        simpa only [norm_norm, ofReal_norm] using (Real.le_norm_self _).trans
          (norm_integral_le_lintegral_norm (μ := μ.restrict (s i)) fun x ↦ ‖f i x - g x‖)
    _ ≤ (∫⁻ x in K, ‖f i x - g x‖ₑ ∂μ).toReal := by
        refine ENNReal.toReal_mono hfin ((lintegral_mono_ae hind).trans ?_)
        rw [← lintegral_indicator hK]
        exact setLIntegral_le_lintegral _ _

/-- **Integrals against a compactly supported weight pass to uniform limits.** Let `a` be a
weight, with values in a normed ring acting boundedly on `F`, with compact support that is
continuous on its support (it may jump at the boundary of the support). If maps `f i`, eventually
continuous on the support of `a`, converge to a map `g` uniformly on the support of `a`, then
`∫ x, a x • f i x ∂μ → ∫ x, a x • g x ∂μ`. -/
theorem tendsto_integral_smul_of_tendstoUniformlyOn {X 𝕜 F ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [NormedRing 𝕜] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {l : Filter ι}
    {f : ι → X → F} {g : X → F} {a : X → 𝕜} (ha : ContinuousOn a (tsupport a))
    (hac : HasCompactSupport a)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) (tsupport a))
    (hlim : TendstoUniformlyOn f g l (tsupport a)) :
    Tendsto (fun i ↦ ∫ x, a x • f i x ∂μ) l (𝓝 (∫ x, a x • g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hint : ∀ {h : X → F}, ContinuousOn h (tsupport a) → Integrable (fun x ↦ a x • h x) μ := by
    intro h hh
    exact (hh.integrableOn_compact' hac (isClosed_tsupport a).measurableSet
      ).locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport ha hac subset_rfl
  -- `a` is bounded on its compact support and vanishes off it.
  obtain ⟨B, hB⟩ := hac.isCompact.exists_bound_of_continuousOn ha
  have hB' (x : X) : ‖a x‖ ≤ max B 0 := by
    by_cases hx : x ∈ tsupport a
    · exact (hB x hx).trans (le_max_left _ _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  exact tendsto_integral_smul_of_tendsto_lintegral_enorm_sub
    (Eventually.of_forall hB') (Eventually.of_forall fun x hx ↦ image_eq_zero_of_notMem_tsupport hx)
    (hf.mono fun i hi ↦ hint hi) (hint (hlim.continuousOn hf.frequently)).aestronglyMeasurable
    (hlim.tendsto_setLIntegral_enorm_sub hac.measure_lt_top.ne)

/-- Integrals against an integrable weight `a` pass to limits, in the compact-open topology, of
continuous functions eventually bounded by a common constant: if `F i → f` in `C(X, E)` and
eventually `‖F i x‖ ≤ C` for all `x`, then `∫ a • F i → ∫ a • f`. Here `X` is an R₁ space whose
measure is inner regular for compact sets on sets of finite measure, as regular and inner regular
measures are, and `X` or `E` is second countable. -/
theorem tendsto_integral_smul_of_tendsto_of_norm_le {X ι 𝕜 E : Type*} [TopologicalSpace X]
    [R1Space X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X} [μ.InnerRegularCompactLTTop]
    [NormedRing 𝕜] [NormedAddCommGroup E] [NormedSpace ℝ E] [Module 𝕜 E] [IsBoundedSMul 𝕜 E]
    [SecondCountableTopologyEither X E] {l : Filter ι} {F : ι → C(X, E)} {f : C(X, E)}
    (hF : Tendsto F l (𝓝 f)) {C : ℝ} (hC : ∀ᶠ i in l, ∀ x, ‖F i x‖ ≤ C) {a : X → 𝕜}
    (ha : Integrable a μ) :
    Tendsto (fun i ↦ ∫ x, a x • F i x ∂μ) l (𝓝 (∫ x, a x • f x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  have hf (x : X) : ‖f x‖ ≤ C :=
    le_of_tendsto ((continuous_norm.comp (continuous_eval_const x)).tendsto f |>.comp hF)
      (hC.mono fun i hi ↦ hi x)
  have hi {g : C(X, E)} (hg : ∀ x, ‖g x‖ ≤ C) : Integrable (fun x ↦ a x • g x) μ :=
    ha.smul_bdd C g.continuous.aestronglyMeasurable (.of_forall hg)
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Off a compact `K` carrying most of `a` use the uniform bound, on `K` uniform convergence.
  obtain ⟨K, hK, hKc, hKa⟩ := ha.exists_isCompact_isClosed_setIntegral_compl_norm_lt
    (ε := ε / (2 * (2 * |C| + 1))) (by positivity)
  set A := ∫ x in K, ‖a x‖ ∂μ
  have : 0 ≤ A := integral_nonneg fun _ ↦ norm_nonneg _
  filter_upwards [hC, Metric.tendstoUniformlyOn_iff.mp
    (ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn.mp hF K hK)
    (ε / (2 * (A + 1))) (by positivity)] with i hiC hiK
  have h₁ : ‖∫ x in K, a x • (F i x - f x) ∂μ‖ ≤ A * (ε / (2 * (A + 1))) :=
    norm_integral_smul_le ha.restrict <| ae_restrict_of_forall_mem hKc.measurableSet fun x hx ↦ by
      simpa [dist_eq_norm, norm_sub_rev] using (hiK x hx).le
  have h₂ : ‖∫ x in Kᶜ, a x • (F i x - f x) ∂μ‖ ≤ (∫ x in Kᶜ, ‖a x‖ ∂μ) * (2 * |C|) :=
    norm_integral_smul_le ha.restrict <| .of_forall fun x ↦
      (norm_sub_le _ _).trans (by linarith [hiC x, hf x, le_abs_self C])
  have h₃ : A * (ε / (2 * (A + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) two_pos]
    nlinarith
  have h₄ : (∫ x in Kᶜ, ‖a x‖ ∂μ) * (2 * |C|) ≤ ε / 2 :=
    calc _ ≤ ε / (2 * (2 * |C| + 1)) * (2 * |C| + 1) := by gcongr; linarith
      _ = ε / 2 := by field_simp
  have hsub : Integrable (fun x ↦ a x • (F i x - f x)) μ := by
    simpa only [smul_sub, Pi.sub_def] using (hi hiC).sub (hi hf)
  rw [dist_eq_norm, ← integral_sub (hi hiC) (hi hf)]
  simp_rw [← smul_sub]
  rw [← integral_add_compl hKc.measurableSet hsub]
  linarith [norm_add_le (∫ x in K, a x • (F i x - f x) ∂μ) (∫ x in Kᶜ, a x • (F i x - f x) ∂μ)]

/-- **Set integrals of uniformly convergent continuous functions converge.** If maps `f i`,
eventually continuous on a compact measurable set `s`, converge uniformly on `s` to `g`, then their
integrals over `s` converge to the integral of `g` over `s`, for any measure finite on compact
sets. This is the set-integral analogue of Mathlib's
`TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn`. -/
theorem _root_.TendstoUniformlyOn.tendsto_setIntegral_of_continuousOn {X F ι : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {μ : Measure X} [IsFiniteMeasureOnCompacts μ] {l : Filter ι}
    {f : ι → X → F} {g : X → F} {s : Set X} (hs : IsCompact s) (hs' : MeasurableSet s)
    (hf : ∀ᶠ i in l, ContinuousOn (f i) s) (hlim : TendstoUniformlyOn f g l s) :
    Tendsto (fun i ↦ ∫ x in s, f i x ∂μ) l (𝓝 (∫ x in s, g x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendsto_bot
  exact tendsto_integral_of_L1 (μ := μ.restrict s) g
    ((hlim.continuousOn hf.frequently).integrableOn_compact' hs hs').aestronglyMeasurable
    (hf.mono fun i hi ↦ hi.integrableOn_compact' hs hs')
    (hlim.tendsto_setLIntegral_enorm_sub hs.measure_lt_top.ne)

/-- If functions `fᵢ` with values in a space `𝕜` acting boundedly on the codomain `G` of `w`
converge uniformly to `f` along any filter, then `∫ fᵢ w → ∫ f w` for every integrable `w` such
that `f w` is integrable and `fun x => fᵢ x • w x` is eventually almost everywhere strongly
measurable along the filter. -/
theorem _root_.TendstoUniformly.tendsto_integral_smul_of_integrable {α ι 𝕜 G : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [PseudoMetricSpace 𝕜] [Zero 𝕜] [SMul 𝕜 G] [IsBoundedSMul 𝕜 G] {l : Filter ι}
    {fs : ι → α → 𝕜} {f : α → 𝕜} {w : α → G} (hu : TendstoUniformly fs f l)
    (hmeas : ∀ᶠ i in l, AEStronglyMeasurable (fun x => fs i x • w x) μ) (hw : Integrable w μ)
    (hfw : Integrable (fun x => f x • w x) μ) :
    Tendsto (fun i => ∫ x, fs i x • w x ∂μ) l (𝓝 (∫ x, f x • w x ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set I : ℝ := ∫ x, ‖w x‖ ∂μ
  have hδ0 : 0 < ε / (I + 1) := by positivity
  filter_upwards [Metric.tendstoUniformly_iff.1 hu (ε / (I + 1)) hδ0, hmeas] with i hi hmi
  have hbound : ∀ x, ‖f x • w x - fs i x • w x‖ ≤ ε / (I + 1) * ‖w x‖ := fun x => by
    rw [← dist_eq_norm]
    have h := dist_pair_smul (f x) (fs i x) (w x)
    rw [dist_zero_right] at h
    exact h.trans (mul_le_mul_of_nonneg_right (hi x).le (norm_nonneg _))
  have hint : Integrable (fun x => fs i x • w x) μ :=
    integrable_of_norm_sub_le hmi hfw (hw.norm.const_mul _) (Eventually.of_forall hbound)
  rw [dist_eq_norm, ← integral_sub hint hfw]
  calc ‖∫ x, (fs i x • w x - f x • w x) ∂μ‖
      ≤ ∫ x, ε / (I + 1) * ‖w x‖ ∂μ :=
        norm_integral_le_of_norm_le (hw.norm.const_mul _) (Eventually.of_forall fun x => by
          rw [norm_sub_rev]
          exact hbound x)
    _ = ε / (I + 1) * I := integral_const_mul _ _
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith

/-- **Perturbing the weight of an integral.** Replacing the weight `a` by `b`, with values in a
normed ring acting boundedly on `F`, where the two agree off a set `K` of finite measure,
`‖b - a‖ ≤ η` on `K`, and `h` is bounded by `B` on `K`, changes the integral against `h` by at
most `η B μ(K)`. All pointwise hypotheses hold almost everywhere. -/
theorem norm_integral_smul_sub_integral_smul_le {X 𝕜 F : Type*} [MeasurableSpace X]
    [SeminormedRing 𝕜] [NormedAddCommGroup F] [NormedSpace ℝ F] [Module 𝕜 F] [IsBoundedSMul 𝕜 F]
    {μ : Measure X} {K : Set X} (hK : μ K < ∞)
    {a b : X → 𝕜} {h : X → F} {η B : ℝ} (ha : Integrable (fun x ↦ a x • h x) μ)
    (hb : Integrable (fun x ↦ b x • h x) μ) (habK : ∀ᵐ x ∂μ, x ∉ K → a x = b x)
    (hab : ∀ᵐ x ∂μ, x ∈ K → ‖b x - a x‖ ≤ η) (hB : ∀ᵐ x ∂μ, x ∈ K → ‖h x‖ ≤ B) :
    ‖∫ x, a x • h x ∂μ - ∫ x, b x • h x ∂μ‖ ≤ η * B * μ.real K := by
  rw [← integral_sub ha hb, ← setIntegral_eq_integral_of_ae_compl_eq_zero
    (habK.mono fun x hx hxK ↦ by simp [hx hxK])]
  refine norm_setIntegral_le_of_norm_le_const_ae' hK ?_
  filter_upwards [hab, hB] with x hx hxB hxK
  rw [← sub_smul]
  exact (norm_smul_le _ _).trans (mul_le_mul ((norm_sub_rev _ _).trans_le (hx hxK)) (hxB hxK)
    (norm_nonneg _) ((norm_nonneg _).trans (hx hxK)))

/-- Uniformly close multipliers continuous on their topological supports inside a compact set `K`
have close Bochner integrals against a map integrable on `K`. -/
theorem norm_integral_smul_sub_le {X 𝕜 F : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [NormedRing 𝕜] [NormedAddCommGroup F] [Module 𝕜 F]
    [IsBoundedSMul 𝕜 F] [NormedSpace ℝ F] {μ : Measure X} {w : X → F} {K : Set X}
    (hK : IsCompact K) (hw : IntegrableOn w K μ) {f g : X → 𝕜}
    (hf : ContinuousOn f (tsupport f)) (hg : ContinuousOn g (tsupport g))
    (hfK : tsupport f ⊆ K) (hgK : tsupport g ⊆ K) {ε : ℝ} (hfg : ∀ x ∈ K, dist (f x) (g x) ≤ ε) :
    ‖(∫ x, f x • w x ∂μ) - ∫ x, g x • w x ∂μ‖ ≤ ε * ∫ x in K, ‖w x‖ ∂μ := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · have hf0 : ∀ x, f x = 0 := fun x => image_eq_zero_of_notMem_tsupport (hfK ·)
    have hg0 : ∀ x, g x = 0 := fun x => image_eq_zero_of_notMem_tsupport (hgK ·)
    simp [hf0, hg0]
  have hε : 0 ≤ ε := dist_nonneg.trans (hfg x₀ hx₀)
  have hint : ∀ {a : X → 𝕜}, ContinuousOn a (tsupport a) → tsupport a ⊆ K →
      Integrable (fun x => a x • w x) μ := fun ha haK =>
    hw.locallyIntegrableOn.integrable_smul_left_of_hasCompactSupport ha
      (hK.of_isClosed_subset (isClosed_tsupport _) haK) haK
  have hvan : ∀ x ∉ K, (f x - g x) • w x = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport (hx <| hfK ·),
      image_eq_zero_of_notMem_tsupport (hx <| hgK ·)]
  rw [← integral_sub (hint hf hfK) (hint hg hgK), funext fun x => (sub_smul (f x) (g x) (w x)).symm,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hvan, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hw.norm.const_mul ε) (ae_of_all _ fun x => ?_)
  by_cases hxK : x ∈ K
  · exact (norm_smul_le (f x - g x) (w x)).trans
      (mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hfg x hxK) (norm_nonneg _))
  · rw [hvan x hxK, norm_zero]; positivity

section BoundedSupport

open Function

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X} {c : ℝ}

/-- **Bounded convergence on a set of finite measure.** If functions `F i`, uniformly bounded by
`c` and vanishing outside a set `S` of finite measure, converge almost everywhere to `f`, then
their integrals converge to that of `f`. -/
theorem tendsto_integral_of_norm_le_of_support_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {F : ι → X → E}
    {f : X → E} (hF : ∀ i, AEStronglyMeasurable (F i) μ) (hμS : μ S < ∞)
    (hFc : ∀ i x, ‖F i x‖ ≤ c) (hFS : ∀ i, support (F i) ⊆ S)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun i ↦ F i x) l (𝓝 (f x))) :
    Tendsto (fun i ↦ ∫ x, F i x ∂μ) l (𝓝 (∫ x, f x ∂μ)) := by
  rcases l.eq_or_neBot with rfl | _
  · exact tendsto_bot
  have := isFiniteMeasure_restrict.mpr hμS.ne
  have hF0 (i : ι) {x : X} (hx : x ∉ S) : F i x = 0 := notMem_support.mp fun h ↦ hx (hFS i h)
  have hf : ∀ᵐ x ∂μ, x ∉ S → f x = 0 := by
    filter_upwards [hlim] with x hx hxS
    exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun i ↦ (hF0 i hxS).symm)
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hf]
  exact (tendsto_integral_filter_of_dominated_convergence (fun _ ↦ c)
    (.of_forall fun i ↦ (hF i).restrict) (.of_forall fun i ↦ .of_forall (hFc i))
    (integrable_const c) (ae_restrict_of_ae hlim)).congr
    fun i ↦ setIntegral_eq_integral_of_forall_compl_eq_zero fun _ ↦ hF0 i

end BoundedSupport

/-- If the measurable sets `B i` lie where an integrable real function `h` does not vanish and the
integrals of `|h|` over them tend to `0` along a filter `l`, then so do the integrals over them of
every integrable `g`. -/
theorem _root_.MeasureTheory.Integrable.tendsto_setIntegral_of_tendsto_setIntegral_abs
    {Ω F ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : Ω → F} {h : Ω → ℝ} (hg : Integrable g P) (hh : Integrable h P)
    {l : Filter ι} {B : ι → Set Ω} (hBm : ∀ i, MeasurableSet (B i))
    (hBh : ∀ i, B i ⊆ {ω | h ω ≠ 0}) (hlim : Tendsto (fun i ↦ ∫ ω in B i, |h ω| ∂P) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫ ω in B i, g ω ∂P) l (𝓝 0) := by
  -- On `S = {h ≠ 0}`, the finite measure with density `‖g‖` is absolutely continuous with
  -- respect to the measure with density `|h|`, which gives `B i` vanishing mass.
  set S : Set Ω := {ω | h ω ≠ 0}
  have hS : NullMeasurableSet S P :=
    hh.aemeasurable.nullMeasurableSet_preimage (measurableSet_singleton 0).compl
  have hres (n) : (P.restrict S).restrict (B n) = P.restrict (B n) := by
    rw [Measure.restrict_restrict (hBm n), Set.inter_eq_left.2 (hBh n)]
  set ρ := (P.restrict S).withDensity (‖h ·‖ₑ)
  set ν := (P.restrict S).withDensity (‖g ·‖ₑ)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hg.restrict.2.ne
  have hνρ : ν ≪ ρ := (withDensity_absolutelyContinuous _ _).trans
    (withDensity_absolutelyContinuous' hh.aemeasurable.eNorm.restrict
      ((ae_restrict_mem₀ hS).mono fun _ hω ↦ eNorm_ne_zero.2 hω))
  have hρ : Tendsto (fun n ↦ ρ (B n)) l (𝓝 0) := by
    refine (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal hlim).congr fun n ↦ ?_
    rw [withDensity_apply _ (hBm n), hres, ← ofReal_integral_norm_eq_lintegral_eNorm
      hh.integrableOn]
    simp only [Real.norm_eq_abs]
  refine tendsto_zero_iff_norm_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (ENNReal.toReal_zero ▸ (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (hνρ.tendsto_measure_zero hρ)))
  rw [Function.comp_apply, withDensity_apply _ (hBm n), hres]
  simpa only [ofReal_norm] using
    norm_integral_le_lintegral_norm (μ := P.restrict (B n)) g

end TauCeti.MeasureTheory
