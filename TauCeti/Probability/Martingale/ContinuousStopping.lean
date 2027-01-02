/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.CountableStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.ConditionalExpectation
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.LpSeminorm.AddMeasure
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Trim
import TauCeti.Probability.Martingale.ContinuousStopping.Submartingale
import TauCeti.Probability.Process.StoppedValue.Basic
import TauCeti.Probability.Process.Stopping
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Optional sampling for right-continuous martingales

Let `M` be a martingale with values in a real Banach space, indexed by a second-countable linear
order `ι` and with almost surely right-continuous paths. The filtration is raw (neither complete nor
right-continuous), and the measure is finite unless otherwise specified. The index may be `ℕ`,
`ℝ≥0`, a compact interval or a finite chain: points isolated from the right cause no difficulty.

A stopping time `τ ≤ t` is the decreasing limit of stopping times `ρ n ≤ t` with finitely many
values. The values `M_{ρ n} = E[M_t | ℱ_{ρ n}]` are uniformly integrable and converge almost surely
to `M_τ`, hence also in `Lᵖ` when `M_t ∈ Lᵖ`, for `1 ≤ p < ∞`
(`MeasureTheory.Martingale.tendsto_eLpNorm_stoppedValue_of_countable_range`). Passing to the limit
gives the following, with no progressivity assumption:

* `MeasureTheory.Martingale.eLpNorm_stoppedValue_le` and
  `MeasureTheory.Martingale.eLpNorm_stoppedProcess_le`: `‖M_τ‖_p ≤ ‖M_t‖_p` and
  `‖M^τ_s‖_p ≤ ‖M_s‖_p`, for `1 ≤ p ≤ ∞`;
* `MeasureTheory.Martingale.memLp_stoppedValue`: `M_τ ∈ Lᵖ` when `M_t ∈ Lᵖ`, for `1 ≤ p ≤ ∞`;
* `MeasureTheory.Martingale.integrable_stoppedProcess`: `M^τ_s` is integrable at every time `s`;
* `MeasureTheory.Martingale.memLp_stoppedProcess`: `M^τ_s ∈ Lᵖ` when `M_s ∈ Lᵖ`, for every
  exponent `p`;
* `MeasureTheory.Martingale.setIntegral_stoppedValue_eq`: `∫_A M_τ = ∫_A M_t` for every event `A` of
  the past of `τ`, and `MeasureTheory.Martingale.setIntegral_indicator_stoppedValue_eq` is the same
  statement on the event `{τ ≤ t}` for an unbounded `τ`;
* `MeasureTheory.Martingale.integral_sq_norm_sub_norm_stoppedValue_le`:
  `E (‖M_τ‖ - ‖M_σ‖)² ≤ E[‖M_τ‖² - ‖M_σ‖²]` for `σ ≤ τ ≤ t` when `M_t ∈ L²`;
* `MeasureTheory.Martingale.integral_stoppedValue_sub_eq`: if `X - A` is such a martingale, then
  `E[X_τ - X_σ] = E[A_τ - A_σ]` for `σ, τ ≤ t`, where `X` need not be a martingale;
* `MeasureTheory.Martingale.integral_bilin_stoppedValue_sub_min_eq_zero`: for `σ` almost surely
  bounded, the integral of the pairing of the increment `M_σ - M_{min τ σ}` with a variable known at
  time `τ` is zero. So the pairing has mean zero if it is integrable, with values in a complete
  space; otherwise the integral is zero by convention;
* `MeasureTheory.Martingale.condExp_stoppedValue_ae_eq_stoppedProcess`: `E[M_τ | ℱ_s] = M^τ_s`
  almost surely, at each fixed time `s`;
* `MeasureTheory.Martingale.stoppedProcess_of_stronglyAdapted_stoppedProcess`: for every stopping
  time `τ`, the stopped process `M^τ` is a martingale if it is strongly adapted;
* `MeasureTheory.Martingale.integral_stoppedProcess_eq`: stopping a martingale preserves its
  expectation;
* `MeasureTheory.Martingale.integrable_stoppedProcess_and_integral_eq_of_norm_le`: for a
  σ-finite filtration, an integrable bound on the stopped process at one time suffices for its
  integrability and the preservation of the expectation at that time;
* `MeasureTheory.Martingale.setIntegral_stoppedValue_eq_of_norm_stoppedProcess_le`: under an
  integrable bound on the stopped process, the integral of `M_τ` over `{τ < ∞}` equals the initial
  expectation if `M` tends to zero almost surely on `{τ = ∞}`. This only requires a σ-finite
  filtration. The almost surely finite case is
  `MeasureTheory.Martingale.integral_stoppedValue_eq_of_norm_stoppedProcess_le`.

If moreover `M` is strongly progressive, then `M_τ` is known at time `τ` and the usual forms of the
optional sampling theorem hold, for stopping times of arbitrary range:

* `MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const'`: `M_τ = E[M_t | ℱ_τ]` for
  `τ ≤ t`;
* `MeasureTheory.Martingale.stoppedValue_min_ae_eq_condExp'`: `M_{min τ σ} = E[M_τ | ℱ_σ]` for `τ`
  bounded and `σ` arbitrary;
* `MeasureTheory.IsStronglyProgressive.stoppedValue_ae_eq_restrict_ne_top_of_ae_eq_condExp`: if `M`
  is closed by `ξ`, that is `M_t = E[ξ | ℱ_t]` for every `t`, then `M_τ = E[ξ | ℱ_τ]` on `{τ < ∞}`
  for every stopping time `τ`, bounded or not;
* `MeasureTheory.Martingale.stoppedProcess`: the stopped process `M^τ` is a martingale for every
  stopping time `τ`;
* `MeasureTheory.Martingale.stoppedProcess_of_sigmaFiniteFiltration` and
  `MeasureTheory.Martingale.stopIndicator`: if the index has a least element, `M^τ` and
  `1_{⊥ < τ} M^τ`, the form used in localization, are martingales more generally when the measure is
  σ-finite on the initial σ-algebra. The inequality `‖M^τ_s‖_p ≤ ‖M_s‖_p` also holds then
  (`MeasureTheory.Martingale.eLpNorm_stoppedProcess_le_of_sigmaFiniteFiltration`).

Strong progressivity cannot be omitted for these stopped processes to be martingales: on a raw
filtration, almost sure regularity of the paths does not make the stopped process adapted. It is
automatic for a strongly adapted process, in particular for a martingale, all of whose paths are
right-continuous
(`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`).

Without any regularity of the paths,
`MeasureTheory.StronglyAdapted.martingale_stopIndicator_iff_setIntegral_eq` characterizes the
processes `1_{⊥ < τ} X^τ` which are martingales by their integrals over the events `A ∩ {s < τ}`
with `A` in `ℱ_s`.

`TauCeti.Probability.Martingale.ContinuousStopping.Submartingale` contains the corresponding
inequalities for real submartingales.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §3.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter II.

## Provenance

`integrable_indicator_stoppedValue` and `setIntegral_indicator_stoppedValue_eq` are adapted from
brownian-motion (https://github.com/RemyDegenne/brownian-motion), commit
`3d15729500be9c7306cd6afa050b24e05d0d98f5`, Apache 2.0, Copyright (c) 2026 Rémy Degenne: file
`BrownianMotion/GeneralTheory/MartingalePredictable.lean` by Rémy Degenne, declaration
`Martingale.setIntegral_indicator_stoppedValue_eq`.
-/

public section

noncomputable section

open Filter Set TopologicalSpace
open scoped Topology ENNReal

namespace MeasureTheory.Martingale

variable {Ω ι E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [LinearOrder ι] [TopologicalSpace ι] [OrderTopology ι]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ι mΩ} {M : ι → Ω → E} {τ σ : Ω → WithTop ι} {t : ι} {p : ℝ≥0∞}

section Approximation

variable [Nonempty ι]

/-- Let `M` be a martingale with almost surely right-continuous paths, and let `ρ n ≤ t` be
countable-range stopping times which almost surely converge to `τ` and are eventually above it. If
`M t` belongs to `Lᵖ`, for finite `p ≥ 1`, then the values of `M` at the times `ρ n` converge in
`Lᵖ` to its value at `τ`. Neither progressivity of `M` nor measurability of `τ` is needed. -/
theorem tendsto_eLpNorm_stoppedValue_of_countable_range
    (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    {ρ : ℕ → Ω → WithTop ι} (hρ : ∀ n, IsStoppingTime ℱ (ρ n))
    (hc : ∀ n, (range (ρ n)).Countable) (hb : ∀ n ω, ρ n ω ≤ t)
    (hle : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, τ ω ≤ ρ n ω) (hlim : ∀ᵐ ω ∂μ, Tendsto (ρ · ω) atTop (𝓝 (τ ω)))
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (ht : MemLp (M t) p μ) :
    Tendsto (fun n ↦ eLpNorm (stoppedValue M (ρ n) - stoppedValue M τ) p μ) atTop (𝓝 0) := by
  have hui := hM.uniformIntegrable_stoppedValue_of_countable_range hρ hc hb hp hp_top
    (uniformIntegrable_const hp hp_top ht)
  have hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤ := hle.mono fun ω hω ↦
    have ⟨n, hn⟩ := hω.exists
    ne_top_of_le_ne_top WithTop.coe_ne_top (hn.trans (hb n ω))
  have hae := TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le hfin hlim hle hcont
  exact tendsto_Lp_finite_of_tendsto_ae hp hp_top (fun n ↦ hui.aestronglyMeasurable n)
    (hui.memLp_of_ae_tendsto hae (zero_lt_one.trans_le hp).ne') hui.unifIntegrable hae

variable [SecondCountableTopology ι]

/-- For `1 ≤ p ≤ ∞`, the `Lᵖ` seminorm of a martingale with almost surely right-continuous paths at
a stopping time bounded by `t` is at most its `Lᵖ` seminorm at `t`. Both may be infinite. -/
theorem eLpNorm_stoppedValue_le (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t)
    (hp : 1 ≤ p) : eLpNorm (stoppedValue M τ) p μ ≤ eLpNorm (M t) p μ := by
  obtain ⟨ρ, hρ, hfin, -, hle, hρt, hlim⟩ :=
    hτ.exists_seq_antitone_finite_range_tendsto_of_le_const hb
  have hsamp (n : ℕ) := hM.stoppedValue_ae_eq_condExp_of_countable_range (hρ n)
    (hfin n).countable (hρt n)
  have hmeas (n : ℕ) : AEStronglyMeasurable (stoppedValue M (ρ n)) μ :=
    (integrable_condExp.congr (hsamp n).symm).aestronglyMeasurable
  have hae := TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le (μ := μ)
    (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (hb ω)) (.of_forall hlim)
    (.of_forall fun ω ↦ .of_forall fun n ↦ hle n ω) hcont
  exact Lp.eLpNorm_le_of_ae_tendsto (.of_forall fun n ↦
    (eLpNorm_congr_ae (hsamp n)).trans_le (eLpNorm_condExp_le_eLpNorm _ hp)) hmeas
    (aestronglyMeasurable_of_tendsto_ae atTop hmeas hae) hae

/-- The value of a martingale with almost surely right-continuous paths at a stopping time bounded
by `t` belongs to `Lᵖ`, for `1 ≤ p ≤ ∞`, whenever the value at `t` does. -/
theorem memLp_stoppedValue (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) (hp : 1 ≤ p) (ht : MemLp (M t) p μ) :
    MemLp (stoppedValue M τ) p μ :=
  (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2
    ((hM.eLpNorm_stoppedValue_le hcont hτ hb hp).trans_lt ht.eLpNorm_lt_top)

/-- For `1 ≤ p ≤ ∞`, stopping a martingale with almost surely right-continuous paths does not
increase its `Lᵖ` seminorm at any time. No progressivity is needed. -/
theorem eLpNorm_stoppedProcess_le (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) (hp : 1 ≤ p) (t : ι) :
    eLpNorm (MeasureTheory.stoppedProcess M τ t) p μ ≤ eLpNorm (M t) p μ := by
  rw [stoppedProcess_eq_stoppedValue]
  exact hM.eLpNorm_stoppedValue_le hcont ((isStoppingTime_const ℱ t).min hτ)
    (fun _ ↦ min_le_left _ _) hp

/-- The value of a martingale with almost surely right-continuous paths at a bounded stopping time
is integrable. -/
theorem integrable_stoppedValue (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (hb : ∀ ω, τ ω ≤ t) : Integrable (stoppedValue M τ) μ :=
  memLp_one_iff_integrable.1 (hM.memLp_stoppedValue hcont hτ hb le_rfl
    (memLp_one_iff_integrable.2 (hM.integrable t)))

/-- A martingale with almost surely right-continuous paths, stopped at any stopping time, is
integrable at every time. No progressivity is needed. -/
theorem integrable_stoppedProcess (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) (t : ι) :
    Integrable (MeasureTheory.stoppedProcess M τ t) μ := by
  rw [stoppedProcess_eq_stoppedValue]
  exact hM.integrable_stoppedValue hcont ((isStoppingTime_const ℱ t).min hτ)
    fun _ ↦ min_le_left _ _

/-- A martingale with almost surely right-continuous paths, stopped at any stopping time, belongs to
`Lᵖ` at time `t` whenever the martingale does, for every exponent `p`. No progressivity is
needed. -/
theorem memLp_stoppedProcess (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (ht : MemLp (M t) p μ) :
    MemLp (MeasureTheory.stoppedProcess M τ t) p μ := by
  rcases le_total p 1 with hp | hp
  · exact (memLp_one_iff_integrable.2 (hM.integrable_stoppedProcess hcont hτ t)).mono_exponent hp
  · exact (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp)).2
      ((hM.eLpNorm_stoppedProcess_le hcont hτ hp t).trans_lt ht.eLpNorm_lt_top)

/-- For a martingale with almost surely right-continuous paths and a stopping time `τ ≤ t`, the
values at `τ` and at `t` have the same integral over every event of the past of `τ`. No
progressivity is needed. -/
theorem setIntegral_stoppedValue_eq (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (hb : ∀ ω, τ ω ≤ t) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A, stoppedValue M τ ω ∂μ = ∫ ω in A, M t ω ∂μ := by
  obtain ⟨ρ, hρ, hfin, -, hle, hρt, hlim⟩ :=
    hτ.exists_seq_antitone_finite_range_tendsto_of_le_const hb
  have hc (n : ℕ) := (hfin n).countable
  have hL1 := hM.tendsto_eLpNorm_stoppedValue_of_countable_range hcont hρ hc hρt
    (.of_forall fun ω ↦ .of_forall fun n ↦ hle n ω) (.of_forall hlim) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hM.integrable t))
  have hsamp (n : ℕ) : ∫ ω in A, stoppedValue M (ρ n) ω ∂μ = ∫ ω in A, M t ω ∂μ :=
    (setIntegral_congr_ae (hτ.measurableSpace_le A hA)
      ((hM.stoppedValue_ae_eq_condExp_of_countable_range (hρ n) (hc n) (hρt n)).mono
        fun _ h _ ↦ h)).trans
      (setIntegral_condExp (hρ n).measurableSpace_le (hM.integrable t)
        (hτ.measurableSpace_mono (hρ n) (hle n) A hA))
  refine tendsto_nhds_unique (tendsto_setIntegral_of_L1' (stoppedValue M τ)
    (.of_forall fun n ↦ hM.integrable_stoppedValue_of_countable_range (hρ n) (hc n) (hρt n))
    hL1 A) ?_
  simpa only [hsamp] using tendsto_const_nhds

/-- For a martingale with almost surely right-continuous paths, a stopping time `τ` and a time `t`,
the value at `τ` on the event `{τ ≤ t}` is integrable. The time `τ` may be unbounded. -/
theorem integrable_indicator_stoppedValue (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) (t : ι) :
    Integrable ({ω | τ ω ≤ t}.indicator (stoppedValue M τ)) μ := by
  have he : {ω | τ ω ≤ t}.indicator (stoppedValue M τ) =
      {ω | τ ω ≤ t}.indicator (stoppedValue M fun ω ↦ min (τ ω) t) :=
    indicator_congr fun ω hω ↦ by simp only [stoppedValue, min_eq_left (mem_ofPred_eq ▸ hω)]
  rw [he]
  exact (hM.integrable_stoppedValue hcont (hτ.min (isStoppingTime_const ℱ t))
    fun _ ↦ min_le_right _ _).indicator (ℱ.le t _ (hτ.measurableSet_le t))

/-- For a martingale with almost surely right-continuous paths, a stopping time `τ` and a time `t`,
the values at `τ` and at `t` have the same integral over `A ∩ {τ ≤ t}`, for every event `A` of the
past of `τ`. The time `τ` may be unbounded, and no progressivity is needed. -/
theorem setIntegral_indicator_stoppedValue_eq (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) (t : ι) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A, {ω | τ ω ≤ t}.indicator (stoppedValue M τ) ω ∂μ =
      ∫ ω in A, {ω | τ ω ≤ t}.indicator (M t) ω ∂μ := by
  have ht := isStoppingTime_const ℱ t
  have hle : MeasurableSet {ω | τ ω ≤ t} := ℱ.le t _ (hτ.measurableSet_le t)
  have hAt : MeasurableSet (A ∩ {ω | τ ω ≤ t}) := (hτ.measurableSpace_le _ hA).inter hle
  rw [setIntegral_indicator hle, setIntegral_indicator hle,
    ← hM.setIntegral_stoppedValue_eq hcont (hτ.min ht) (fun _ ↦ min_le_right _ _)
      (hτ.measurableSet_inter_le ht A hA)]
  refine setIntegral_congr_fun hAt fun ω hω ↦ ?_
  have hω' : τ ω ≤ t := hω.2
  simp only [stoppedValue, min_eq_left hω']

/-- **The norms of a martingale at two stopping times.** For a martingale with values in a Banach
space and almost surely right-continuous paths, which is square integrable at time `t`, and stopping
times `σ ≤ τ ≤ t`, `E (‖M_τ‖ - ‖M_σ‖)² ≤ E[‖M_τ‖² - ‖M_σ‖²]`. The martingale need not be
progressive. -/
theorem integral_sq_norm_sub_norm_stoppedValue_le (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hσ : IsStoppingTime ℱ σ)
    (hτ : IsStoppingTime ℱ τ) (hστ : σ ≤ τ) (hb : ∀ ω, τ ω ≤ t) (ht : MemLp (M t) 2 μ) :
    ∫ ω, (‖stoppedValue M τ ω‖ - ‖stoppedValue M σ ω‖) ^ 2 ∂μ ≤
      ∫ ω, (‖stoppedValue M τ ω‖ ^ 2 - ‖stoppedValue M σ ω‖ ^ 2) ∂μ := by
  have hbσ ω : σ ω ≤ t := (hστ ω).trans (hb ω)
  have hmem {ρ : Ω → WithTop ι} (hρ : IsStoppingTime ℱ ρ) (h : ∀ ω, ρ ω ≤ t) :
      MemLp (stoppedValue M ρ) 2 μ := hM.memLp_stoppedValue hcont hρ h one_le_two ht
  -- along times with finite range which approximate from the right, the norms converge in `L²`
  have hconv {ρ : Ω → WithTop ι} (hρ : IsStoppingTime ℱ ρ) (h : ∀ ω, ρ ω ≤ t)
      {κ : ℕ → Ω → WithTop ι} (hκ : ∀ n, IsStoppingTime ℱ (κ n)) (hf : ∀ n, (range (κ n)).Finite)
      (hκt : ∀ n ω, κ n ω ≤ t) (hle : ∀ n, ρ ≤ κ n) (hlim : ∀ ω, Tendsto (κ · ω) atTop (𝓝 (ρ ω))) :
      Tendsto (fun n ↦ Lp.normLp ((hmem (hκ n) (hκt n)).toLp _)) atTop
        (𝓝 (Lp.normLp ((hmem hρ h).toLp _))) :=
    (Lp.continuous_normLp.tendsto _).comp <|
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ hmem (hκ n) (hκt n)) _ (hmem hρ h)).2 <|
        hM.tendsto_eLpNorm_stoppedValue_of_countable_range hcont hκ (fun n ↦ (hf n).countable) hκt
          (.of_forall fun ω ↦ .of_forall fun n ↦ hle n ω) (.of_forall hlim) one_le_two
          ENNReal.ofNat_ne_top ht
  obtain ⟨ρ, hρ, hρf, -, hσρ, hρt, hρlim⟩ :=
    hσ.exists_seq_antitone_finite_range_tendsto_of_le_const hbσ
  obtain ⟨κ, hκ, hκf, -, hτκ, hκt, hκlim⟩ :=
    hτ.exists_seq_antitone_finite_range_tendsto_of_le_const hb
  -- approximate `τ` by `max (ρ n) (κ n)`, which is not before `ρ n`
  have hm n : IsStoppingTime ℱ fun ω ↦ max (ρ n ω) (κ n ω) := (hρ n).max (hκ n)
  have hmt n ω : max (ρ n ω) (κ n ω) ≤ t := max_le (hρt n ω) (hκt n ω)
  have hmf n : (range fun ω ↦ max (ρ n ω) (κ n ω)).Finite :=
    ((hρf n).image2 max (hκf n)).subset (range_subset_iff.2 fun ω ↦
      mem_image2_of_mem (mem_range_self ω) (mem_range_self ω))
  have h1 := hconv hσ hbσ hρ hρf hρt hσρ hρlim
  have h2 := hconv hτ hb hm hmf hmt (fun n ω ↦ (hτκ n ω).trans (le_max_right _ _))
    fun ω ↦ max_eq_right (hστ ω) ▸ (hρlim ω).max (hκlim ω)
  have hI {ρ : Ω → WithTop ι} (hρ : IsStoppingTime ℱ ρ) (h : ∀ ω, ρ ω ≤ t) :=
    (hmem hρ h).norm.integrable_sq
  have h := le_of_tendsto_of_tendsto' ((h2.sub h1).norm.pow 2)
    ((h2.norm.pow 2).sub (h1.norm.pow 2)) fun n ↦ by
      have := hM.integral_sq_norm_sub_norm_stoppedValue_le_of_countable_range (hρ n) (hm n)
        (fun ω ↦ le_max_left _ _) (hρf n).countable (hmf n).countable (hmt n) (hmem (hm n) (hmt n))
      rw [integral_sub (hI (hm n) (hmt n)) (hI (hρ n) (hρt n))] at this
      simpa only [Lp.normLp_toLp, ← MemLp.toLp_sub, MemLp.norm_toLp_sq, Pi.sub_apply, norm_norm,
        Real.norm_eq_abs, sq_abs] using this
  rw [integral_sub (hI hτ hb) (hI hσ hbσ)]
  simpa only [Lp.normLp_toLp, ← MemLp.toLp_sub, MemLp.norm_toLp_sq, Pi.sub_apply, norm_norm,
    Real.norm_eq_abs, sq_abs] using h

/-- Let `X - A` be a martingale with almost surely right-continuous paths, and let `σ` and `τ` be
stopping times bounded by `t`. Then `X_τ - X_σ` is integrable if and only if `A_τ - A_σ` is.
Neither `X` nor `A` has to be a martingale or adapted, and the two times need not be ordered. -/
theorem integrable_stoppedValue_sub_iff {X A : ι → Ω → E}
    (hN : Martingale (fun s ω ↦ X s ω - A s ω) ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous fun s ↦ X s ω - A s ω)
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) (hσt : ∀ ω, σ ω ≤ t)
    (hτt : ∀ ω, τ ω ≤ t) :
    Integrable (fun ω ↦ stoppedValue X τ ω - stoppedValue X σ ω) μ ↔
      Integrable (fun ω ↦ stoppedValue A τ ω - stoppedValue A σ ω) μ := by
  have h := (hN.integrable_stoppedValue hcont hτ hτt).sub (hN.integrable_stoppedValue hcont hσ hσt)
  refine (integrable_congr (.of_forall fun ω ↦ ?_)).trans (integrable_add_iff_integrable_left h)
  simp only [Pi.add_apply, Pi.sub_apply, stoppedValue]
  abel

/-- **A process and its compensator between two stopping times.** Let `X - A` be a martingale with
almost surely right-continuous paths. For stopping times `σ` and `τ` bounded by `t`,
`E[X_τ - X_σ] = E[A_τ - A_σ]`. Neither `X` nor `A` has to be a martingale or adapted, and the two
times need not be ordered. If one of the two differences is not integrable, then neither is the
other one, and both integrals are zero by convention. -/
theorem integral_stoppedValue_sub_eq {X A : ι → Ω → E}
    (hN : Martingale (fun s ω ↦ X s ω - A s ω) ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous fun s ↦ X s ω - A s ω)
    (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ) (hσt : ∀ ω, σ ω ≤ t)
    (hτt : ∀ ω, τ ω ≤ t) :
    ∫ ω, (stoppedValue X τ ω - stoppedValue X σ ω) ∂μ =
      ∫ ω, (stoppedValue A τ ω - stoppedValue A σ ω) ∂μ := by
  have hiσ := hN.integrable_stoppedValue hcont hσ hσt
  have hiτ := hN.integrable_stoppedValue hcont hτ hτt
  have h0 := (hN.setIntegral_stoppedValue_eq hcont hτ hτt .univ).trans
    (hN.setIntegral_stoppedValue_eq hcont hσ hσt .univ).symm
  rw [setIntegral_univ, setIntegral_univ] at h0
  -- the increment of `X` is that of `A` plus that of the martingale, which has integral zero
  refine (integral_congr_ae (.of_forall fun ω ↦ ?_)).trans
    (TauCeti.integral_add_of_integral_eq_zero (hiτ.sub hiσ)
      ((integral_sub hiτ hiσ).trans (sub_eq_zero.2 h0)))
  simp only [Pi.sub_apply, stoppedValue]
  abel

/-- Let `M` be a martingale with almost surely right-continuous paths. Pair its increment after a
stopping time `τ`, up to an almost surely bounded stopping time `σ`, by a continuous bilinear map
with a variable `ξ` known at time `τ`. The integral is zero: `∫ B ξ (M_σ - M_{τ ∧ σ}) = 0`. In the
nonintegrable case or for an incomplete codomain, this holds by convention. No progressivity is
needed. For stopping times with countable range no regularity is needed either
(`MeasureTheory.Martingale.integral_bilin_stoppedValue_sub_min_eq_zero_of_countable_range`). -/
theorem integral_bilin_stoppedValue_sub_min_eq_zero {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (B : F →L[ℝ] E →L[ℝ] G)
    (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hb : ∀ᵐ ω ∂μ, σ ω ≤ t) {ξ : Ω → F}
    (hξ : AEStronglyMeasurable[hτ.measurableSpace] ξ μ) :
    ∫ ω, B (ξ ω) (stoppedValue M σ ω - stoppedValue M (fun ω ↦ min (τ ω) (σ ω)) ω) ∂μ = 0 := by
  by_cases hG : CompleteSpace G
  swap
  · exact integral_of_not_completeSpace hG
  wlog hσt : ∀ ω, σ ω ≤ t generalizing σ
  · refine (integral_congr_ae ?_).trans (this (hσ.min_const t)
      (.of_forall fun _ ↦ min_le_right _ _) fun _ ↦ min_le_right _ _)
    filter_upwards [hb] with ω hω
    simp only [stoppedValue, min_eq_left hω]
  have hm := hτ.min hσ
  have hmt (ω : Ω) : min (τ ω) (σ ω) ≤ t := (min_le_right _ _).trans (hσt ω)
  have hiσ := hM.integrable_stoppedValue hcont hσ hσt
  have him := hM.integrable_stoppedValue hcont hm hmt
  -- the increment vanishes off `{τ ≤ σ}`, and an event of the past of `τ` contained in `{τ ≤ σ}` is
  -- in the past of `τ ∧ σ`, where `M_σ` and `M_{τ ∧ σ}` have the same integral as `M_t`
  have h0 : 0 =ᵐ[μ] μ[stoppedValue M σ - stoppedValue M (fun ω ↦ min (τ ω) (σ ω)) |
      hτ.measurableSpace] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hiσ.sub him)
      (fun _ _ _ ↦ integrableOn_zero) (fun A hA _ ↦ ?_) aestronglyMeasurable_zero
    have hA' := hτ.measurableSet_inter_le hσ A hA
    have hzero (ω : Ω) (hω : ω ∈ A \ (A ∩ {ω | τ ω ≤ σ ω})) :
        (stoppedValue M σ - stoppedValue M (fun ω ↦ min (τ ω) (σ ω))) ω = 0 := by
      have hω' : σ ω ≤ τ ω := (not_le.1 fun h ↦ hω.2 ⟨hω.1, h⟩).le
      simp only [Pi.sub_apply, stoppedValue, min_eq_right hω', sub_self]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (f := stoppedValue M σ - _)
        (hτ.measurableSpace_le A hA) inter_subset_left hzero,
      integral_sub' hiσ.integrableOn him.integrableOn,
      hM.setIntegral_stoppedValue_eq hcont hm hmt hA',
      hM.setIntegral_stoppedValue_eq hcont hσ hσt
        (hm.measurableSpace_mono hσ (fun _ ↦ min_le_right _ _) _ hA'), sub_self]
    simp only [Pi.zero_apply, integral_zero]
  rw [← TauCeti.MeasureTheory.integral_bilin_sub_condExp B hτ.measurableSpace_le hξ (hiσ.sub him)]
  refine integral_congr_ae ?_
  filter_upwards [h0] with ω h
  rw [← h, Pi.zero_apply, sub_zero, Pi.sub_apply]

/-- For a martingale `M` with almost surely right-continuous paths and a bounded stopping time `τ`,
the martingale `s ↦ E[M_τ | ℱ s]` agrees almost surely, at each fixed time `s`, with the stopped
process of `M`. No progressivity is needed. -/
theorem condExp_stoppedValue_ae_eq_stoppedProcess (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (hb : ∀ ω, τ ω ≤ t) (s : ι) :
    μ[stoppedValue M τ | ℱ s] =ᵐ[μ] MeasureTheory.stoppedProcess M τ s := by
  obtain ⟨ρ, hρ, hfin, -, hle, hρt, hlim⟩ :=
    hτ.exists_seq_antitone_finite_range_tendsto_of_le_const hb
  have hint (n : ℕ) : Integrable (stoppedValue M (ρ n)) μ :=
    hM.integrable_stoppedValue_of_countable_range (hρ n) (hfin n).countable (hρt n)
  -- Optional sampling for the approximating times, which have countable range.
  have hsamp (n : ℕ) : stoppedValue M (fun ω ↦ min (s : WithTop ι) (ρ n ω)) =ᵐ[μ]
      μ[stoppedValue M (ρ n) | ℱ s] := by
    simpa only [IsStoppingTime.measurableSpace_const] using
      hM.stoppedValue_min_ae_eq_condExp_of_countable_range (hρ n) (isStoppingTime_const ℱ s)
        (hfin n).countable ((countable_singleton _).mono range_const_subset) (hρt n)
  -- Its right-hand side converges in `L¹`, and its left-hand side almost surely.
  have hL1 : Tendsto (fun n ↦ eLpNorm (μ[stoppedValue M (ρ n) | ℱ s] - μ[stoppedValue M τ | ℱ s])
      1 μ) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hM.tendsto_eLpNorm_stoppedValue_of_countable_range hcont hρ (fun n ↦ (hfin n).countable) hρt
        (.of_forall fun ω ↦ .of_forall fun n ↦ hle n ω) (.of_forall hlim) le_rfl
        ENNReal.one_ne_top (memLp_one_iff_integrable.2 (hM.integrable t)))
      (fun _ ↦ zero_le) fun n ↦ ?_
    exact (eLpNorm_congr_ae (condExp_sub (hint n) (hM.integrable_stoppedValue hcont hτ hb)
      (ℱ s)).symm).trans_le (eLpNorm_condExp_le_eLpNorm _ le_rfl)
  have hae := TauCeti.ae_tendsto_stoppedValue_of_tendsto_of_le (μ := μ) (X := M)
    (σ := fun n ω ↦ min (s : WithTop ι) (ρ n ω)) (τ := fun ω ↦ min (s : WithTop ι) (τ ω))
    (.of_forall fun ω ↦ ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_left _ _))
    (.of_forall fun ω ↦ tendsto_const_nhds.min (hlim ω))
    (.of_forall fun ω ↦ .of_forall fun n ↦ min_le_min_left _ (hle n ω)) hcont
  rw [stoppedProcess_eq_stoppedValue]
  refine tendstoInMeasure_ae_unique (tendstoInMeasure_of_tendsto_eLpNorm one_ne_zero hL1)
    (tendstoInMeasure_of_tendsto_ae (fun n ↦ integrable_condExp.aestronglyMeasurable) ?_)
  filter_upwards [hae, ae_all_iff.2 hsamp] with ω hω hsampω
  simpa only [hsampω] using hω

/-- A martingale with almost surely right-continuous paths, stopped at any stopping time `τ`,
possibly unbounded or infinite, is a martingale for the same filtration if the stopped process is
strongly adapted. This holds if `M` is strongly progressive
(`MeasureTheory.Martingale.stoppedProcess`). -/
theorem stoppedProcess_of_stronglyAdapted_stoppedProcess (hM : Martingale M ℱ μ)
    (hadp : StronglyAdapted ℱ (MeasureTheory.stoppedProcess M τ))
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) :
    Martingale (MeasureTheory.stoppedProcess M τ) ℱ μ := by
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  have h := hM.condExp_stoppedValue_ae_eq_stoppedProcess hcont
    ((isStoppingTime_const ℱ t).min hτ) (fun _ ↦ min_le_left _ _) s
  rw [stoppedProcess_eq_stoppedValue] at h ⊢
  simpa only [← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hst)] using h

end Approximation

/-- Stopping a martingale with almost surely right-continuous paths preserves its expectation at
every time. No progressivity is needed. -/
theorem integral_stoppedProcess_eq [OrderBot ι] [SecondCountableTopology ι]
    (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (t : ι) :
    ∫ ω, MeasureTheory.stoppedProcess M τ t ω ∂μ = ∫ ω, M ⊥ ω ∂μ := by
  have hsamp := hM.setIntegral_stoppedValue_eq hcont ((isStoppingTime_const ℱ t).min hτ)
    (fun _ ↦ min_le_left _ _) MeasurableSet.univ
  have hbot := hM.setIntegral_eq (bot_le : ⊥ ≤ t) (@MeasurableSet.univ Ω (ℱ ⊥))
  simp only [Measure.restrict_univ] at hsamp hbot
  rw [stoppedProcess_eq_stoppedValue, hsamp, hbot]

omit [IsFiniteMeasure μ] in
/-- Let `M` be a martingale with almost surely right-continuous paths for a σ-finite filtration
with a least time, and let `τ` be a stopping time. If an integrable function `g` almost surely
bounds the norm of the stopped process at the fixed time `t`, then the stopped process at `t`
is integrable and its integral equals that of `M` at the initial time. -/
theorem integrable_stoppedProcess_and_integral_eq_of_norm_le [OrderBot ι]
    [SecondCountableTopology ι] [SigmaFiniteFiltration μ ℱ] (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) (t : ι)
    {g : Ω → ℝ} (hg : Integrable g μ)
    (hle : ∀ᵐ ω ∂μ, ‖MeasureTheory.stoppedProcess M τ t ω‖ ≤ g ω) :
    Integrable (MeasureTheory.stoppedProcess M τ t) μ ∧
      ∫ ω, MeasureTheory.stoppedProcess M τ t ω ∂μ = ∫ ω, M ⊥ ω ∂μ := by
  let S := spanningSets (μ.trim (ℱ.le ⊥))
  have hS (n : ℕ) : MeasurableSet[ℱ ⊥] (S n) := measurableSet_spanningSets _ n
  have hSm (n : ℕ) : MeasurableSet (S n) := ℱ.le ⊥ _ (hS n)
  have hUnion : ⋃ n, S n = univ := iUnion_spanningSets _
  have hM' (n : ℕ) : Martingale M ℱ (μ.restrict (S n)) :=
    hM.restrict fun i ↦ ℱ.mono bot_le _ (hS n)
  have hmeas : AEStronglyMeasurable (MeasureTheory.stoppedProcess M τ t) μ := by
    rw [← Measure.restrict_univ (μ := μ), ← hUnion, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦
      ((hM' n).integrable_stoppedProcess (ae_restrict_of_ae hcont) hτ t).aestronglyMeasurable
  have hint := hg.mono' hmeas hle
  have hlim {f : Ω → E} (hf : Integrable f μ) :
      Tendsto (fun n ↦ ∫ ω in S n, f ω ∂μ) atTop (𝓝 (∫ ω, f ω ∂μ)) := by
    simpa only [hUnion, Measure.restrict_univ] using
      tendsto_setIntegral_of_monotone hSm (monotone_spanningSets _) hf.integrableOn
  exact ⟨hint, tendsto_nhds_unique (hlim hint) ((hlim (hM.integrable ⊥)).congr fun n ↦
    ((hM' n).integral_stoppedProcess_eq (ae_restrict_of_ae hcont) hτ t).symm)⟩

omit [IsFiniteMeasure μ] [CompleteSpace E] in
/-- **Optional stopping under domination, at a possibly infinite time.** Let `τ` be a stopping time
and `M` a martingale for a σ-finite filtration, indexed by a second-countable linear order with a
least time and the order topology. Assume that the paths are almost surely right-continuous and that
`M` almost surely tends to `0` on `{τ = ⊤}`. If at each time the stopped process is almost surely
bounded in norm by one integrable function `g`, then the integral of `M_τ` over the event
`{τ ≠ ⊤}` is the expectation of `M` at the initial time. -/
theorem setIntegral_stoppedValue_eq_of_norm_stoppedProcess_le [OrderBot ι]
    [SecondCountableTopology ι] [SigmaFiniteFiltration μ ℱ] (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (htop : ∀ᵐ ω ∂μ, τ ω = ⊤ → Tendsto (M · ω) atTop (𝓝 0)) {g : Ω → ℝ} (hg : Integrable g μ)
    (hle : ∀ t, ∀ᵐ ω ∂μ, ‖MeasureTheory.stoppedProcess M τ t ω‖ ≤ g ω) :
    ∫ ω in {ω | τ ω ≠ ⊤}, stoppedValue M τ ω ∂μ = ∫ ω, M ⊥ ω ∂μ := by
  have hmeas : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSet_eq_top.compl
  by_cases hE : CompleteSpace E
  swap
  · simp [integral_of_not_completeSpace hE]
  have hlim : Tendsto (fun t ↦ ∫ ω, MeasureTheory.stoppedProcess M τ t ω ∂μ) atTop
      (𝓝 (∫ ω, {ω | τ ω ≠ ⊤}.indicator (stoppedValue M τ) ω ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence g (.of_forall fun t ↦ ?_)
      (.of_forall hle) hg ?_
    · exact (hM.integrable_stoppedProcess_and_integral_eq_of_norm_le hcont hτ t hg
        (hle t)).1.aestronglyMeasurable
    · filter_upwards [htop] with ω hω
      by_cases h : τ ω = ⊤
      · have hfun : (fun t : ι ↦ MeasureTheory.stoppedProcess M τ t ω) = fun t ↦ M t ω :=
          funext fun t ↦ stoppedProcess_eq_of_le (h ▸ le_top)
        rw [hfun]
        simpa [h] using hω h
      · obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.1 h
        have hmem : ω ∈ {ω | τ ω ≠ ⊤} := h
        rw [Set.indicator_of_mem hmem]
        refine tendsto_nhds_of_eventually_eq ((eventually_ge_atTop k).mono fun t ht ↦ ?_)
        rw [stoppedProcess_eq_of_ge (hk ▸ WithTop.coe_le_coe.2 ht), stoppedValue]
  have hconst : (fun t : ι ↦ ∫ ω, MeasureTheory.stoppedProcess M τ t ω ∂μ) =
      fun _ ↦ ∫ ω, M ⊥ ω ∂μ :=
    funext fun t ↦ (hM.integrable_stoppedProcess_and_integral_eq_of_norm_le hcont hτ t hg (hle t)).2
  rw [← integral_indicator hmeas]
  exact tendsto_nhds_unique hlim (by rw [hconst]; exact tendsto_const_nhds)

omit [IsFiniteMeasure μ] [CompleteSpace E] in
/-- **Optional stopping under domination.** Let `τ` be an almost surely finite stopping time and
`M` a martingale with almost surely right-continuous paths. If at each time the stopped process is
almost surely bounded in norm by one integrable function `g`, then `M` has the same expectation at
`τ` as at the initial time. The filtration is σ-finite. -/
theorem integral_stoppedValue_eq_of_norm_stoppedProcess_le [OrderBot ι]
    [SecondCountableTopology ι] [SigmaFiniteFiltration μ ℱ] (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (hfin : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {g : Ω → ℝ} (hg : Integrable g μ)
    (hle : ∀ t, ∀ᵐ ω ∂μ, ‖MeasureTheory.stoppedProcess M τ t ω‖ ≤ g ω) :
    ∫ ω, stoppedValue M τ ω ∂μ = ∫ ω, M ⊥ ω ∂μ := by
  have heq := hM.setIntegral_stoppedValue_eq_of_norm_stoppedProcess_le hcont hτ
    (hfin.mono fun _ h htop ↦ (h htop).elim) hg hle
  have hmem : ∀ᵐ ω ∂μ, ω ∈ {ω | τ ω ≠ ⊤} := hfin
  simpa only [Measure.restrict_eq_self_of_ae_mem hmem] using heq

section Progressive

variable [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

section Nonempty

variable [Nonempty ι]

/-- **Optional sampling** at a stopping time `τ ≤ t`: the value at `τ` of a strongly progressive
martingale with almost surely right-continuous paths is the conditional expectation of its value at
`t` given the past of `τ`. The range of `τ` is arbitrary; for a countable range no regularity is
needed (`MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_countable_range`). -/
theorem stoppedValue_ae_eq_condExp_of_le_const' (hM : Martingale M ℱ μ)
    (hprog : IsStronglyProgressive ℱ M) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) :
    stoppedValue M τ =ᵐ[μ] μ[M t | hτ.measurableSpace] :=
  ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hM.integrable t)
    (fun _ _ _ ↦ (hM.integrable_stoppedValue hcont hτ hb).integrableOn)
    (fun _ hA _ ↦ hM.setIntegral_stoppedValue_eq hcont hτ hb hA)
    (hprog.stronglyMeasurable_stoppedValue hτ).aestronglyMeasurable

/-- **Optional sampling** at two stopping times: for a strongly progressive martingale `M` with
almost surely right-continuous paths, a bounded stopping time `τ` and an arbitrary stopping time
`σ`, the conditional expectation of `M_τ` given the past of `σ` is the value of `M` at `min τ σ`. On
a locally finite index this is Mathlib's
`MeasureTheory.Martingale.stoppedValue_min_ae_eq_condExp`. -/
theorem stoppedValue_min_ae_eq_condExp' (hM : Martingale M ℱ μ)
    (hprog : IsStronglyProgressive ℱ M) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (hσ : IsStoppingTime ℱ σ) (hb : ∀ ω, τ ω ≤ t) :
    stoppedValue M (fun ω ↦ min (τ ω) (σ ω)) =ᵐ[μ] μ[stoppedValue M τ | hσ.measurableSpace] := by
  simp only [min_comm (τ _)]
  exact (hM.stoppedValue_ae_eq_condExp_of_le_const' hprog hcont (hσ.min hτ)
      fun ω ↦ (min_le_right _ _).trans (hb ω)).trans <|
    (condExp_condExp_stopping_time_ae_eq hσ hτ).symm.trans <|
      condExp_congr_ae (hM.stoppedValue_ae_eq_condExp_of_le_const' hprog hcont hτ hb).symm

/-- Stopping a strongly progressive martingale with almost surely right-continuous paths at any
stopping time, possibly unbounded or infinite, gives a martingale for the same filtration. -/
protected theorem stoppedProcess (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) :
    Martingale (MeasureTheory.stoppedProcess M τ) ℱ μ :=
  hM.stoppedProcess_of_stronglyAdapted_stoppedProcess (hprog.stoppedProcess hτ).stronglyAdapted
    hcont hτ

/-- **Optional sampling for a closed martingale**, at a stopping time `τ` of arbitrary range, not
necessarily bounded or finite. If `M` is strongly progressive with almost surely right-continuous
paths and `M_t = E[ξ | ℱ_t]` almost surely for every `t`, then `M_τ = E[ξ | ℱ_τ]` almost surely on
the event that `τ` is finite. -/
theorem
    _root_.MeasureTheory.IsStronglyProgressive.stoppedValue_ae_eq_restrict_ne_top_of_ae_eq_condExp
    (hprog : IsStronglyProgressive ℱ M) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) {ξ : Ω → E}
    (hM : ∀ t, M t =ᵐ[μ] μ[ξ | ℱ t]) (hτ : IsStoppingTime ℱ τ) :
    stoppedValue M τ =ᵐ[μ.restrict {ω | τ ω ≠ ⊤}] μ[ξ | hτ.measurableSpace] := by
  have hMm : Martingale M ℱ μ :=
    (martingale_condExp ξ ℱ μ).congr hprog.stronglyAdapted fun t ↦ (hM t).symm
  -- on `{τ ≤ t}`, sample at the bounded stopping time `min τ t`
  have key (t : ι) : ∀ᵐ ω ∂μ, τ ω ≤ t → stoppedValue M τ ω = (μ[ξ | hτ.measurableSpace]) ω := by
    have hle : (hτ.min_const t).measurableSpace ≤ ℱ t :=
      (hτ.min_const t).measurableSpace_le_of_le_const fun _ ↦ min_le_right _ _
    have h := hMm.stoppedValue_ae_eq_condExp_of_le_const' hprog hcont (hτ.min_const t)
      fun _ ↦ min_le_right _ _
    filter_upwards [h, condExp_congr_ae (m := (hτ.min_const t).measurableSpace) (hM t),
      condExp_condExp_of_le (f := ξ) (μ := μ) hle (ℱ.le t),
      (ae_restrict_iff' (ℱ.le t _ (hτ.measurableSet_le t))).1
        (condExp_min_stopping_time_ae_eq_restrict_le_const (f := ξ) (μ := μ) hτ t)]
      with ω h₁ h₂ h₃ h₄ hω
    rw [← h₄ hω, ← h₃, ← h₂, ← h₁]
    simp only [stoppedValue, min_eq_left hω]
  -- countably many times are enough to exhaust the event that `τ` is finite
  obtain ⟨S, hS, hcof⟩ := WithTop.exists_countable_forall_lt_exists_mem ι
  refine (ae_restrict_iff' hτ.measurableSet_eq_top.compl).2 ?_
  filter_upwards [(ae_ball_iff hS).2 fun t _ ↦ key t] with ω hω hτω
  obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.1 hτω
  obtain ⟨q, hq, hsq, -⟩ := hcof s ⊤ (WithTop.coe_lt_top s)
  exact hω q hq (hs ▸ WithTop.coe_le_coe.2 hsq)

end Nonempty

section OrderBot

variable [OrderBot ι]

omit [IsFiniteMeasure μ] in
/-- Stopping a strongly progressive martingale with almost surely right-continuous paths at any
stopping time gives a martingale, on an index with a least element and for a measure which is
σ-finite on the initial σ-algebra. For a finite measure, `MeasureTheory.Martingale.stoppedProcess`
does not need a least element. -/
theorem stoppedProcess_of_sigmaFiniteFiltration [SigmaFiniteFiltration μ ℱ]
    (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) :
    Martingale (MeasureTheory.stoppedProcess M τ) ℱ μ := by
  have hadp := (hprog.stoppedProcess hτ).stronglyAdapted
  have hint (t : ι) : Integrable (MeasureTheory.stoppedProcess M τ t) μ := by
    have hmeas := (hadp.stronglyMeasurable (i := t)).aestronglyMeasurable (μ := μ)
    rw [stoppedProcess_eq_stoppedValue] at hmeas ⊢
    refine (integrable_norm_iff hmeas).1 ?_
    simpa only [stoppedValue_norm] using
      hM.norm.integrable_stoppedValue_of_ae_isRightContinuous
        (hcont.mono fun _ h a ↦ (h a).norm) ((isStoppingTime_const ℱ t).min hτ)
        (.of_forall fun _ ↦ bot_le) (.of_forall fun _ ↦ min_le_left _ _)
  refine ⟨hadp, fun {s t} hst ↦ ?_⟩
  -- On an initial event of finite measure, the finite case applies.
  refine ae_of_forall_ae_restrict_of_sigmaFinite_trim (ℱ.le ⊥) fun S hS _ ↦ ?_
  have hS' (i : ι) : MeasurableSet[ℱ i] S := ℱ.mono bot_le _ hS
  exact (condExp_restrict_ae_eq_restrict (ℱ.le s) (hS' s) (hint t)).symm.trans
    (((hM.restrict hS').stoppedProcess hprog (ae_restrict_of_ae hcont) hτ).condExp_ae_eq hst)

omit [IsFiniteMeasure μ] [MeasurableSpace ι] [BorelSpace ι] in
/-- For `1 ≤ p ≤ ∞`, stopping a martingale with almost surely right-continuous paths does not
increase its `Lᵖ` seminorm at any time, on an index with a least element and for a measure which is
σ-finite on the initial σ-algebra. For a finite measure,
`MeasureTheory.Martingale.eLpNorm_stoppedProcess_le` does not need a least element. -/
theorem eLpNorm_stoppedProcess_le_of_sigmaFiniteFiltration [SigmaFiniteFiltration μ ℱ]
    (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) {p : ℝ≥0∞} (hp : 1 ≤ p) (t : ι) :
    eLpNorm (MeasureTheory.stoppedProcess M τ t) p μ ≤ eLpNorm (M t) p μ := by
  -- On an initial event of finite measure, the finite case applies.
  rw [← one_mul (eLpNorm (M t) p μ)]
  refine eLpNorm_le_mul_of_forall_restrict_le (ℱ.le ⊥) fun S hS hSfin ↦ ?_
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.2 hSfin
  rw [one_mul]
  exact (hM.restrict fun i ↦ ℱ.mono bot_le _ hS).eLpNorm_stoppedProcess_le
    (ae_restrict_of_ae hcont) hτ hp t

omit [IsFiniteMeasure μ] in
/-- The process obtained from a strongly progressive martingale with almost surely right-continuous
paths by stopping it at `τ` and replacing it by zero where `τ = ⊥` is a martingale. This is the form
of stopping used by `ProbabilityTheory.Locally`. The measure may be infinite, provided that it is
σ-finite on the initial σ-algebra. -/
protected theorem stopIndicator [SigmaFiniteFiltration μ ℱ] (hM : Martingale M ℱ μ)
    (hprog : IsStronglyProgressive ℱ M) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) : Martingale (MeasureTheory.stopIndicator τ M) ℱ μ := by
  rw [stopIndicator_eq_indicator']
  exact (hM.stoppedProcess_of_sigmaFiniteFiltration hprog hcont hτ).indicator
    fun t ↦ ℱ.mono bot_le _ (hτ.measurableSet_gt ⊥)

end OrderBot

end Progressive

end MeasureTheory.Martingale

namespace MeasureTheory

/-- Let `τ` be any function with values in `WithTop ι`, and let `X` be a process such that
`1_{⊥ < τ} X^τ` is adapted. This stopped process is a martingale if and only if it is integrable
and, for all `s ≤ t`, its values at `s` and at `t` have the same integral over `A ∩ {s < τ}` for
every event `A` of time `s`. -/
theorem StronglyAdapted.martingale_stopIndicator_iff_setIntegral_eq {Ω ι E : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [LinearOrder ι] [OrderBot ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {ℱ : Filtration ι mΩ} [SigmaFiniteFiltration μ ℱ]
    {X : ι → Ω → E} {τ : Ω → WithTop ι} (hX : StronglyAdapted ℱ (stopIndicator τ X)) :
    Martingale (stopIndicator τ X) ℱ μ ↔
      (∀ t, Integrable (stopIndicator τ X t) μ) ∧
        ∀ s t : ι, s ≤ t → ∀ A, MeasurableSet[ℱ s] A →
          ∫ ω in A ∩ {ω | (s : WithTop ι) < τ ω}, stopIndicator τ X s ω ∂μ =
            ∫ ω in A ∩ {ω | (s : WithTop ι) < τ ω}, stopIndicator τ X t ω ∂μ := by
  rw [← and_iff_right_of_imp fun h : Martingale (stopIndicator τ X) ℱ μ ↦ h.integrable]
  refine and_congr_right fun hi ↦ (hX.martingale_iff_setIntegral_eq hi).trans <|
    forall₂_congr fun s t ↦ forall_congr' fun hst ↦ forall₂_congr fun A hA ↦ ?_
  -- On the event `τ ≤ s` the two values are equal.
  have h0 (ω : Ω) (hω : ω ∈ A \ (A ∩ {ω | (s : WithTop ι) < τ ω})) :
      stopIndicator τ X s ω - stopIndicator τ X t ω = 0 :=
    sub_eq_zero.2 (stopIndicator_apply_eq_of_le (not_lt.1 fun h ↦ hω.2 ⟨hω.1, h⟩) hst).symm
  rw [← sub_eq_zero, ← integral_sub (hi s).integrableOn (hi t).integrableOn,
    setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (ℱ.le s A hA) inter_subset_left h0,
    integral_sub (hi s).integrableOn (hi t).integrableOn, sub_eq_zero]

end MeasureTheory
