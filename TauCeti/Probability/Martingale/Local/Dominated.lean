/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Probability.Process.LocalProperty
public import Mathlib.Topology.Order.Cadlag
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.MeasureTheory.Constructions.BorelSpace.RightContinuous
import TauCeti.Probability.Martingale.ContinuousStopping
import TauCeti.Probability.Process.LocalProperty

/-!
# Dominated local martingales

A strongly adapted native local martingale is a martingale if its paths on each finite
initial interval are dominated by an integrable random variable. In particular, deterministic
bounds on finite initial intervals give a martingale under a finite measure. If the paths are almost
surely right-continuous, it is enough that the running suprema `⨆ s ≤ t, ‖X s‖ₑ` have finite
integral.
For a local martingale with right-continuous paths which are dominated up to an almost surely finite
stopping time `τ`, optional sampling holds at `τ` and every earlier stopping time.
These criteria justify removing localization in bounded conditional-expectation arguments.

We retain Mathlib's native convention: the localized stages stop the process multiplied by
`1_{0 < τ_n}`. In the criteria for martingales, strong adaptation of the original process is a
separate hypothesis: native locality alone can hide nonmeasurable changes on null sets. These
criteria use path regularity only for the measurability of the running suprema. Optional sampling
needs right-continuous paths, but not adaptedness. No usual conditions on the filtration are needed.

## Main results

* `MeasureTheory.StronglyAdapted.martingale_of_locally_martingale_of_dominated`: a local martingale
  dominated on initial intervals is a martingale.
* `MeasureTheory.StronglyAdapted.martingale_of_locally_martingale_of_lintegral_biSup_eNorm_lt_top`:
  a right-continuous local martingale with integrable running suprema is a martingale.
* `ProbabilityTheory.Locally.setIntegral_stoppedValue_eq_of_dominated`: optional sampling for a
  local martingale dominated up to a stopping time.

## References

* Karatzas and Shreve, *Brownian Motion and Stochastic Calculus*, Chapter 1, §5.
-/

public section

open Filter ProbabilityTheory
open scoped ENNReal Topology

namespace MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι]
  [TopologicalSpace ι] [OrderTopology ι] {mΩ : MeasurableSpace Ω}
  {P : Measure Ω} {F : Filtration ι mΩ}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {X : ι → Ω → E}

/-- A strongly adapted local martingale whose paths on each initial interval admit an
integrable dominator is a true martingale. The dominator for horizon `t` bounds `‖X s ω‖`
almost surely for all `s ≤ t` simultaneously. -/
theorem StronglyAdapted.martingale_of_locally_martingale_of_dominated [SigmaFiniteFiltration P F]
    (hX : StronglyAdapted F X) (hlocal : Locally (fun Y ↦ Martingale Y F P) F X P)
    (hbound : ∀ t, ∃ b : Ω → ℝ, Integrable b P ∧
      ∀ᵐ ω ∂P, ∀ s ≤ t, ‖X s ω‖ ≤ b ω) : Martingale X F P := by
  classical
  obtain ⟨τ, hτ, hmart⟩ := locally_iff_stopIndicator.mp hlocal
  let Z := fun n ↦ stopIndicator (τ n) X
  have hlim (t : ι) : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Z n t ω) atTop (𝓝 (X t ω)) :=
    hτ.ae_tendsto_stopIndicator X t
  have hZbound (t : ι) (b : Ω → ℝ)
      (hb : ∀ᵐ ω ∂P, ∀ s ≤ t, ‖X s ω‖ ≤ b ω) (n : ℕ) :
      ∀ᵐ ω ∂P, ‖Z n t ω‖ ≤ b ω := by
    filter_upwards [hb] with ω hω
    dsimp only [Z]
    rw [stopIndicator_eq_indicator]
    refine (norm_indicator_le_norm_self _ _).trans ?_
    by_cases ht : (t : WithTop ι) ≤ τ n ω
    · simpa [stoppedProcess_eq_of_le ht] using hω t le_rfl
    · have hlt := lt_of_not_ge ht
      rw [stoppedProcess_eq_of_ge hlt.le]
      exact hω _ ((WithTop.untopA_le_iff hlt.ne_top).mpr hlt.le)
  have hint (t : ι) : Integrable (X t) P := by
    obtain ⟨b, hb, hdom⟩ := hbound t
    exact hb.mono' ((hX t).mono (F.le t)).aestronglyMeasurable
      (hdom.mono fun ω hω ↦ hω t le_rfl)
  refine ⟨hX, fun {s t} hst ↦ ?_⟩
  obtain ⟨bs, hbs, hdoms⟩ := hbound s
  obtain ⟨bt, hbt, hdomt⟩ := hbound t
  have hcond := tendsto_condExp_unique (m := F s) (fun n ↦ Z n t) (fun n ↦ Z n s)
    (X t) (X s) (fun n ↦ (hmart n).integrable t) (fun n ↦ (hmart n).integrable s)
    (hlim t) (hlim s) bt hbt bs hbs (hZbound t bt hdomt) (hZbound s bs hdoms)
    (fun n ↦ ((hmart n).condExp_ae_eq hst).trans
      (by rw [condExp_of_stronglyMeasurable (F.le s) ((hmart n).stronglyAdapted s)
        ((hmart n).integrable s)]))
  exact hcond.trans (by rw [condExp_of_stronglyMeasurable (F.le s) (hX s) (hint s)])

/-- A strongly adapted local martingale with a deterministic bound on each finite initial
interval is a martingale under any finite measure. The bound may depend on the horizon;
no continuity, complete filtration, or right-continuous filtration is required. -/
theorem StronglyAdapted.martingale_of_locally_martingale_of_bounded [IsFiniteMeasure P]
    (hX : StronglyAdapted F X) (hlocal : Locally (fun Y ↦ Martingale Y F P) F X P)
    (hbound : ∀ t, ∃ C : ℝ, ∀ᵐ ω ∂P, ∀ s ≤ t, ‖X s ω‖ ≤ C) : Martingale X F P := by
  apply hX.martingale_of_locally_martingale_of_dominated hlocal
  intro t
  obtain ⟨C, hC⟩ := hbound t
  exact ⟨fun _ ↦ C, integrable_const C, hC⟩

/-- **Removing localization.** A strongly adapted process with almost surely right-continuous
paths which is locally a martingale, and for which `⨆ s ≤ t, ‖X s‖ₑ` has finite integral for every
`t`, is a martingale. -/
theorem StronglyAdapted.martingale_of_locally_martingale_of_lintegral_biSup_eNorm_lt_top
    [SecondCountableTopology ι] [SigmaFiniteFiltration P F]
    (hX : StronglyAdapted F X) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hlocal : Locally (fun Y ↦ Martingale Y F P) F X P)
    (hsup : ∀ t, ∫⁻ ω, ⨆ s ≤ t, ‖X s ω‖ₑ ∂P < ∞) : Martingale X F P := by
  have hmeas (t : ι) : AEMeasurable (fun ω ↦ ⨆ s ≤ t, ‖X s ω‖ₑ) P :=
    aemeasurable_iSup_le_eNorm (fun s _ ↦ ((hX s).mono (F.le s)).aestronglyMeasurable.eNorm)
      (hc.mono fun ω hω s _ ↦ hω s)
  refine hX.martingale_of_locally_martingale_of_dominated hlocal fun t ↦
    ⟨fun ω ↦ (⨆ s ≤ t, ‖X s ω‖ₑ).toReal,
      integrable_toReal_of_lintegral_ne_top (hmeas t) (hsup t).ne, ?_⟩
  filter_upwards [ae_lt_top' (hmeas t) (hsup t).ne] with ω hω s hs
  rw [← toReal_eNorm]
  exact ENNReal.toReal_mono hω.ne (le_iSup₂_of_le s hs le_rfl)

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  [SecondCountableTopology ι] {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  {F : Filtration ι mΩ} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : ι → Ω → E}

/-- Let the local martingale `X` be dominated up to the almost surely finite time `τ`, let `θ`
localize it, and let the times `u n` tend to infinity. Suppose that almost surely, for all large
`n`, a sample point is in `B n` if and only if it is in `A`. For a stopping time `ρ ≤ τ`, the
integrals over `B n` of the stage `stopIndicator (θ n) X` at the time `ρ ∧ u n` tend to the
integral of `X ρ` over `A`. -/
private theorem tendsto_setIntegral_stoppedValue_stopIndicator [CompleteSpace E]
    {θ : ℕ → Ω → WithTop ι} (hθ : IsLocalizingSequence F θ P)
    (hmart : ∀ n, Martingale (stopIndicator (θ n) X) F P)
    (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω)) {u : ℕ → ι} (hu : Tendsto u atTop atTop)
    {ρ τ : Ω → WithTop ι} (hρ : IsStoppingTime F ρ) (hρτ : ρ ≤ᵐ[P] τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {g : Ω → ℝ} (hg : Integrable g P)
    (hle : ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → ‖X t ω‖ ≤ g ω) {A : Set Ω} {B : ℕ → Set Ω}
    (hA : MeasurableSet A) (hB : ∀ n, MeasurableSet (B n))
    (hBA : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ A) :
    Tendsto (fun n ↦ ∫ ω in B n,
      stoppedValue (stopIndicator (θ n) X) (fun ω ↦ min (ρ ω) (u n)) ω ∂P) atTop
      (𝓝 (∫ ω in A, stoppedValue X ρ ω ∂P)) := by
  simp only [← integral_indicator hA, ← integral_indicator (hB _)]
  refine tendsto_integral_of_dominated_convergence (fun ω ↦ ‖g ω‖) (fun n ↦ ?_) hg.norm
    (fun n ↦ ?_) ?_
  · exact ((hmart n).integrable_stoppedValue (hc.mono fun ω h ↦ h.stopIndicator)
      (hρ.min_const (u n)) fun _ ↦ min_le_right _ _).aestronglyMeasurable.indicator (hB n)
  · filter_upwards [hle, hρτ] with ω h h'
    refine (norm_indicator_le_norm_self _ _).trans ?_
    rw [stoppedValue, stopIndicator_eq_indicator]
    refine (norm_indicator_le_norm_self _ _).trans ((h _ ?_).trans (Real.le_norm_self _))
    calc _ ≤ min _ (θ n ω) := WithTop.coe_untopD_le _ _
      _ ≤ _ := min_le_left _ _
      _ ≤ min (ρ ω) (u n) := WithTop.coe_untopD_le _ _
      _ ≤ τ ω := (min_le_left _ _).trans h'
  · filter_upwards [hfin, hθ.tendsto_top, hBA, hρτ] with ω h1 h2 h3 h4
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 h1
    obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top h1 h4)
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [hu.eventually_ge_atTop v, h2.eventually_const_lt (WithTop.coe_lt_top v), h3]
      with n h5 h6 h7
    have hrv : (r : WithTop ι) ≤ v := hr ▸ hv ▸ h4
    by_cases hωA : ω ∈ A
    · rw [Set.indicator_of_mem (h7.2 hωA), Set.indicator_of_mem hωA,
        stoppedValue_of_eq (τ := fun ω ↦ min (ρ ω) (u n)) (i := r)
          (by rw [← hr, min_eq_left (hrv.trans (WithTop.coe_le_coe.2 h5))]),
        stopIndicator_apply_of_lt (hrv.trans_lt h6), stoppedValue_of_eq hr.symm]
    · rw [Set.indicator_of_notMem (mt h7.1 hωA), Set.indicator_of_notMem hωA]

/-- **Optional sampling for a dominated local martingale.** Let `X` be a local martingale with
almost surely right-continuous paths, and let `σ` and `τ` be stopping times, almost surely with
`σ ≤ τ < ⊤`. If an integrable random variable almost surely bounds `‖X t‖` for all times `t ≤ τ`
simultaneously, then `X σ` and `X τ` have the same integral over every event known at the time `σ`.
The process need not be adapted, and nothing is assumed about its size after `τ`. -/
theorem Locally.setIntegral_stoppedValue_eq_of_dominated {σ τ : Ω → WithTop ι}
    (hX : Locally (fun Y ↦ Martingale Y F P) F X P) (hc : ∀ᵐ ω ∂P, IsRightContinuous (X · ω))
    (hσ : IsStoppingTime F σ) (hτ : IsStoppingTime F τ) (hστ : σ ≤ᵐ[P] τ)
    (hfin : ∀ᵐ ω ∂P, τ ω ≠ ⊤) {g : Ω → ℝ} (hg : Integrable g P)
    (hle : ∀ᵐ ω ∂P, ∀ t : ι, t ≤ τ ω → ‖X t ω‖ ≤ g ω) {A : Set Ω}
    (hA : MeasurableSet[hσ.measurableSpace] A) :
    ∫ ω in A, stoppedValue X σ ω ∂P = ∫ ω in A, stoppedValue X τ ω ∂P := by
  by_cases hE : CompleteSpace E
  swap
  · simp only [integral_of_not_completeSpace hE]
  obtain ⟨θ, hθ, hmart⟩ := locally_iff_stopIndicator.mp hX
  obtain ⟨u, hu⟩ := (atTop : Filter ι).exists_seq_tendsto
  have hWc (n : ℕ) : ∀ᵐ ω ∂P, IsRightContinuous (stopIndicator (θ n) X · ω) :=
    hc.mono fun ω h ↦ h.stopIndicator
  -- the events on which optional sampling is used for the stages at the times `σ ∧ u n`, `τ ∧ u n`
  let B (n : ℕ) : Set Ω := A ∩ {ω | σ ω ≤ min (τ ω) (u n)}
  have hB (n : ℕ) : MeasurableSet[(hσ.min (hτ.min_const (u n))).measurableSpace] (B n) :=
    hσ.measurableSet_inter_le (hτ.min_const (u n)) A hA
  have hBm (n : ℕ) : MeasurableSet (B n) :=
    (hσ.min (hτ.min_const (u n))).measurableSpace_le _ (hB n)
  have hstage (n : ℕ) :
      ∫ ω in B n, stoppedValue (stopIndicator (θ n) X) (fun ω ↦ min (σ ω) (u n)) ω ∂P =
        ∫ ω in B n, stoppedValue (stopIndicator (θ n) X) (fun ω ↦ min (τ ω) (u n)) ω ∂P := by
    rw [(hmart n).setIntegral_stoppedValue_eq (hWc n) (hσ.min_const (u n))
        (fun _ ↦ min_le_right _ _) ((hσ.min (hτ.min_const (u n))).measurableSpace_mono
          (hσ.min_const (u n)) (fun _ ↦ min_le_min_left _ (min_le_right _ _)) _ (hB n)),
      (hmart n).setIntegral_stoppedValue_eq (hWc n) (hτ.min_const (u n))
        (fun _ ↦ min_le_right _ _) ((hσ.min (hτ.min_const (u n))).measurableSpace_mono
          (hτ.min_const (u n)) (fun _ ↦ min_le_right _ _) _ (hB n))]
  have hBA : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ B n ↔ ω ∈ A := by
    filter_upwards [hfin, hστ] with ω h1 h2
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 h1
    filter_upwards [hu.eventually_ge_atTop v] with n h3
    exact and_iff_left (h2.trans (le_min le_rfl (hv ▸ WithTop.coe_le_coe.2 h3)))
  have hAm := hσ.measurableSpace_le _ hA
  refine tendsto_nhds_unique (tendsto_setIntegral_stoppedValue_stopIndicator hθ hmart hc hu hσ hστ
    hfin hg hle hAm hBm hBA) ?_
  simpa only [hstage] using tendsto_setIntegral_stoppedValue_stopIndicator hθ hmart hc hu hτ
    (.refl _ _) hfin hg hle hAm hBm hBA

end ProbabilityTheory
