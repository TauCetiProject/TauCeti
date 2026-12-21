/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Order.Cadlag
public import TauCeti.Probability.Martingale.CountableStopping
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.ConditionalExpectation.StoppingTime
import TauCeti.Probability.Process.StoppingApproximation

/-!
# Optional sampling for right-continuous martingales

Let `M` be a martingale with values in a real Banach space, indexed by a second-countable linear
order `ι` and with almost surely right-continuous paths, for a finite measure and a raw filtration
(neither complete nor right-continuous). The index may be `ℕ`, `ℝ≥0`, a compact interval or a
finite chain: points isolated from the right cause no difficulty.

A stopping time `τ ≤ t` is the decreasing limit of stopping times `ρ n ≤ t` with finitely many
values. The values `M_{ρ n} = E[M_t | ℱ_{ρ n}]` are uniformly integrable and converge almost surely
to `M_τ`, hence also in `Lᵖ` when `M_t ∈ Lᵖ`, for `1 ≤ p < ∞`
(`MeasureTheory.Martingale.tendsto_eLpNorm_stoppedValue_of_countable_range`). Passing to the limit
gives, with no progressivity assumption, `M_τ ∈ Lᵖ`
(`MeasureTheory.Martingale.memLp_stoppedValue`), `∫_A M_τ = ∫_A M_t` for every event `A` of the
past of `τ` (`MeasureTheory.Martingale.setIntegral_stoppedValue_eq`), and the constancy of the
expectation of a stopped martingale (`MeasureTheory.Martingale.integral_stoppedProcess_eq`).

If moreover `M` is strongly progressive, then `M_τ` is known at time `τ` and the usual forms of the
optional sampling theorem hold, for stopping times of arbitrary range:

* `MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const'`: `M_τ = E[M_t | ℱ_τ]` for
  `τ ≤ t`;
* `MeasureTheory.Martingale.stoppedValue_min_ae_eq_condExp'`: `M_{min τ σ} = E[M_τ | ℱ_σ]` for `τ`
  bounded and `σ` arbitrary;
* `MeasureTheory.Martingale.condExp_stoppedValue_ae_eq_stoppedProcess`: `E[M_τ | ℱ_s] = M^τ_s` for
  `τ` bounded;
* `MeasureTheory.Martingale.stoppedProcess`: the stopped process `M^τ` is a martingale for every
  stopping time `τ`, and so is `1_{⊥ < τ} M^τ`
  (`MeasureTheory.Martingale.stoppedProcess_indicator`), the form used in localization.

Strong progressivity cannot be omitted from these statements: on a raw filtration, almost sure
regularity of the paths does not make the stopped process adapted. It is automatic for an adapted
process all of whose paths are right-continuous
(`MeasureTheory.StronglyAdapted.isStronglyProgressive_of_isRightContinuous`).

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Chapter 1, §3.
* S. He, J. Wang and J. Yan, *Semimartingale Theory and Stochastic Calculus*, Science Press and CRC
  Press, 1992, Chapter II.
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

omit [IsFiniteMeasure μ] [NormedSpace ℝ E] [CompleteSpace E] in
/-- Values of an almost surely right-continuous process along random times which are above `τ` and
tend to it converge almost surely to its value at `τ`. -/
private theorem ae_tendsto_stoppedValue (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    {ρ : ℕ → Ω → WithTop ι} (hb : ∀ n ω, ρ n ω ≤ t) (hle : ∀ᵐ ω ∂μ, ∀ n, τ ω ≤ ρ n ω)
    (hlim : ∀ᵐ ω ∂μ, Tendsto (ρ · ω) atTop (𝓝 (τ ω))) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ stoppedValue M (ρ n) ω) atTop (𝓝 (stoppedValue M τ ω)) := by
  filter_upwards [hcont, hle, hlim] with ω hω hleω hlimω
  exact TauCeti.tendsto_stoppedValue_of_tendsto_of_le M
    (ne_top_of_le_ne_top WithTop.coe_ne_top ((hleω 0).trans (hb 0 ω))) hlimω
    (.of_forall hleω) (continuousWithinAt_Ioi_iff_Ici.1 (hω _))

/-- Let `M` be a martingale with almost surely right-continuous paths, and let `ρ n ≤ t` be
countable-range stopping times which are above `τ` and converge to it almost surely. If `M t`
belongs to `Lᵖ`, for finite `p ≥ 1`, then the values of `M` at the times `ρ n` converge in `Lᵖ` to
its value at `τ`. Neither progressivity of `M` nor measurability of `τ` is needed. -/
theorem tendsto_eLpNorm_stoppedValue_of_countable_range [FirstCountableTopology ι]
    (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    {ρ : ℕ → Ω → WithTop ι} (hρ : ∀ n, IsStoppingTime ℱ (ρ n))
    (hc : ∀ n, (range (ρ n)).Countable) (hb : ∀ n ω, ρ n ω ≤ t)
    (hle : ∀ᵐ ω ∂μ, ∀ n, τ ω ≤ ρ n ω) (hlim : ∀ᵐ ω ∂μ, Tendsto (ρ · ω) atTop (𝓝 (τ ω)))
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (ht : MemLp (M t) p μ) :
    Tendsto (fun n ↦ eLpNorm (stoppedValue M (ρ n) - stoppedValue M τ) p μ) atTop (𝓝 0) := by
  have hui := hM.uniformIntegrable_stoppedValue_of_countable_range hρ hc hb hp hp_top ht
  have hae := ae_tendsto_stoppedValue hcont hb hle hlim
  exact tendsto_Lp_finite_of_tendsto_ae hp hp_top (fun n ↦ hui.aestronglyMeasurable n)
    (hui.memLp_of_ae_tendsto hae (zero_lt_one.trans_le hp).ne') hui.unifIntegrable hae

variable [SecondCountableTopology ι]

omit [IsFiniteMeasure μ] in
/-- A stopping time bounded by `t` is the limit from above of finite-range stopping times bounded
by `t`. -/
private theorem exists_seq_le_const (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) :
    ∃ ρ : ℕ → Ω → WithTop ι, (∀ n, IsStoppingTime ℱ (ρ n)) ∧ (∀ n, (range (ρ n)).Countable) ∧
      (∀ n ω, ρ n ω ≤ t) ∧ (∀ n ω, τ ω ≤ ρ n ω) ∧ ∀ ω, Tendsto (ρ · ω) atTop (𝓝 (τ ω)) := by
  obtain ⟨σ, hσ, hfin, -, hle, hlim⟩ := hτ.exists_seq_antitone_finite_range_tendsto
  refine ⟨fun n ω ↦ min (σ n ω) t, fun n ↦ (hσ n).min_const t, fun n ↦ ?_,
    fun n ω ↦ min_le_right _ _, fun n ω ↦ le_min (hle n ω) (hb ω), fun ω ↦ ?_⟩
  · refine ((hfin n).image (min · (t : WithTop ι))).countable.mono ?_
    rintro _ ⟨ω, rfl⟩
    exact mem_image_of_mem _ (mem_range_self ω)
  · simpa only [min_eq_left (hb ω)] using
      (hlim ω).min (tendsto_const_nhds (x := (t : WithTop ι)))

/-- The value of a martingale with almost surely right-continuous paths at a stopping time bounded
by `t` belongs to `Lᵖ`, for finite `p ≥ 1`, whenever the value at `t` does. -/
theorem memLp_stoppedValue (hM : Martingale M ℱ μ) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) (hp : 1 ≤ p) (hp_top : p ≠ ∞)
    (ht : MemLp (M t) p μ) : MemLp (stoppedValue M τ) p μ := by
  obtain ⟨ρ, hρ, hc, hρt, hle, hlim⟩ := exists_seq_le_const hτ hb
  exact (hM.uniformIntegrable_stoppedValue_of_countable_range hρ hc hρt hp hp_top
    ht).memLp_of_ae_tendsto (ae_tendsto_stoppedValue hcont hρt
      (.of_forall fun ω n ↦ hle n ω) (.of_forall hlim)) (zero_lt_one.trans_le hp).ne'

/-- The value of a martingale with almost surely right-continuous paths at a bounded stopping time
is integrable. -/
theorem integrable_stoppedValue (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (hb : ∀ ω, τ ω ≤ t) : Integrable (stoppedValue M τ) μ :=
  memLp_one_iff_integrable.1 (hM.memLp_stoppedValue hcont hτ hb le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hM.integrable t)))

/-- For a martingale with almost surely right-continuous paths and a stopping time `τ ≤ t`, the
values at `τ` and at `t` have the same integral over every event of the past of `τ`. No
progressivity is needed. -/
theorem setIntegral_stoppedValue_eq (hM : Martingale M ℱ μ)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ)
    (hb : ∀ ω, τ ω ≤ t) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A, stoppedValue M τ ω ∂μ = ∫ ω in A, M t ω ∂μ := by
  obtain ⟨ρ, hρ, hc, hρt, hle, hlim⟩ := exists_seq_le_const hτ hb
  have hL1 := hM.tendsto_eLpNorm_stoppedValue_of_countable_range hcont hρ hc hρt
    (.of_forall fun ω n ↦ hle n ω) (.of_forall hlim) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.2 (hM.integrable t))
  have hsamp (n : ℕ) : ∫ ω in A, stoppedValue M (ρ n) ω ∂μ = ∫ ω in A, M t ω ∂μ :=
    (setIntegral_congr_ae (hτ.measurableSpace_le A hA)
      ((hM.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range (hρ n) (hρt n) (hc n)).mono
        fun _ h _ ↦ h)).trans
      (setIntegral_condExp (hρ n).measurableSpace_le (hM.integrable t)
        (hτ.measurableSpace_mono (hρ n) (hle n) A hA))
  refine tendsto_nhds_unique (tendsto_setIntegral_of_L1' (stoppedValue M τ)
    (.of_forall fun n ↦ hM.integrable_stoppedValue_of_countable_range (hρ n) (hc n) (hρt n))
    hL1 A) ?_
  simpa only [hsamp] using tendsto_const_nhds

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

section Progressive

variable [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]

section Nonempty

variable [Nonempty ι]

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem stronglyMeasurable_stoppedValue (hprog : IsStronglyProgressive ℱ M)
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) :
    StronglyMeasurable[hτ.measurableSpace] (stoppedValue M τ) := by
  borelize E
  exact stronglyMeasurable_iff_measurable_separable.2 ⟨measurable_stoppedValue hprog hτ,
    (stronglyMeasurable_stoppedValue_of_le hprog hτ hb).isSeparable_range⟩

/-- **Optional sampling** at a stopping time `τ ≤ t`: the value at `τ` of a strongly progressive
martingale with almost surely right-continuous paths is the conditional expectation of its value at
`t` given the past of `τ`. The range of `τ` is arbitrary; for a countable range no regularity is
needed (`MeasureTheory.Martingale.stoppedValue_ae_eq_condExp_of_le_const_of_countable_range`). -/
theorem stoppedValue_ae_eq_condExp_of_le_const' (hM : Martingale M ℱ μ)
    (hprog : IsStronglyProgressive ℱ M) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) :
    stoppedValue M τ =ᵐ[μ] μ[M t | hτ.measurableSpace] :=
  ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le (hM.integrable t)
    (fun _ _ _ ↦ (hM.integrable_stoppedValue hcont hτ hb).integrableOn)
    (fun _ hA _ ↦ hM.setIntegral_stoppedValue_eq hcont hτ hb hA)
    (stronglyMeasurable_stoppedValue hprog hτ hb).aestronglyMeasurable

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
  have hle : (hσ.min hτ).measurableSpace ≤ hτ.measurableSpace :=
    (hσ.min hτ).measurableSpace_mono hτ fun _ ↦ min_le_right _ _
  calc stoppedValue M (fun ω ↦ min (σ ω) (τ ω))
      =ᵐ[μ] μ[M t | (hσ.min hτ).measurableSpace] :=
        hM.stoppedValue_ae_eq_condExp_of_le_const' hprog hcont _
          fun ω ↦ (min_le_right _ _).trans (hb ω)
    _ =ᵐ[μ] μ[μ[M t | hτ.measurableSpace] | (hσ.min hτ).measurableSpace] :=
        (condExp_condExp_of_le hle hτ.measurableSpace_le).symm
    _ =ᵐ[μ] μ[stoppedValue M τ | (hσ.min hτ).measurableSpace] :=
        condExp_congr_ae (hM.stoppedValue_ae_eq_condExp_of_le_const' hprog hcont hτ hb).symm
    _ =ᵐ[μ] μ[stoppedValue M τ | hσ.measurableSpace] :=
        condExp_min_stopping_time_ae_eq_of_stronglyMeasurable hσ hτ
          (stronglyMeasurable_stoppedValue hprog hτ hb)

/-- For a strongly progressive martingale `M` with almost surely right-continuous paths and a
bounded stopping time `τ`, the martingale `s ↦ E[M_τ | ℱ s]` is the stopped process of `M`. -/
theorem condExp_stoppedValue_ae_eq_stoppedProcess (hM : Martingale M ℱ μ)
    (hprog : IsStronglyProgressive ℱ M) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) (hb : ∀ ω, τ ω ≤ t) (s : ι) :
    μ[stoppedValue M τ | ℱ s] =ᵐ[μ] MeasureTheory.stoppedProcess M τ s := by
  have h := hM.stoppedValue_min_ae_eq_condExp' hprog hcont hτ (isStoppingTime_const ℱ s) hb
  simp only [IsStoppingTime.measurableSpace_const, min_comm (τ _)] at h
  rw [stoppedProcess_eq_stoppedValue]
  exact h.symm

/-- Stopping a strongly progressive martingale with almost surely right-continuous paths at any
stopping time, possibly unbounded or infinite, gives a martingale for the same filtration. -/
protected theorem stoppedProcess (hM : Martingale M ℱ μ) (hprog : IsStronglyProgressive ℱ M)
    (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω)) (hτ : IsStoppingTime ℱ τ) :
    Martingale (MeasureTheory.stoppedProcess M τ) ℱ μ := by
  refine ⟨(hprog.stoppedProcess hτ).stronglyAdapted, fun {s t} hst ↦ ?_⟩
  have h := hM.condExp_stoppedValue_ae_eq_stoppedProcess hprog hcont
    ((isStoppingTime_const ℱ t).min hτ) (fun _ ↦ min_le_left _ _) s
  rw [stoppedProcess_eq_stoppedValue] at h ⊢
  simpa only [← min_assoc, min_eq_left (WithTop.coe_le_coe.2 hst)] using h

end Nonempty

/-- The process obtained from a strongly progressive martingale with almost surely right-continuous
paths by stopping it at `τ` and replacing it by zero where `τ = ⊥` is a martingale. This is the form
of stopping used by `ProbabilityTheory.Locally`. -/
theorem stoppedProcess_indicator [OrderBot ι] (hM : Martingale M ℱ μ)
    (hprog : IsStronglyProgressive ℱ M) (hcont : ∀ᵐ ω ∂μ, IsRightContinuous (M · ω))
    (hτ : IsStoppingTime ℱ τ) :
    Martingale (MeasureTheory.stoppedProcess (fun t ↦ {ω | ⊥ < τ ω}.indicator (M t)) τ) ℱ μ := by
  rw [stoppedProcess_indicator_comm']
  refine (hM.stoppedProcess hprog hcont hτ).indicator (fun t ↦ ℱ.mono bot_le _ ?_)
  simpa only [compl_ofPred, not_le, WithTop.coe_bot] using (hτ ⊥).compl

end Progressive

end MeasureTheory.Martingale
