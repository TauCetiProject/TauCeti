/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.Probability.Process.EnergyLocalizer
public import TauCeti.Probability.Process.Predictable.Field
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.MeasureTheory.Function.ConvergenceInMeasure
import TauCeti.Probability.Process.LocalProperty
import TauCeti.Probability.Process.StochasticInterval

/-!
# Localization of predictable random fields by their energy

Let `g : ℝ≥0 → E → Ω → ℝ` be a predictable random field, an integrand of a stochastic integral
against a space-time noise, and let `ν` be the measure on `E`. The integral of `g` is first
constructed when the mean of the energy `∫_(0,T] ∫_E g(s, y)² ν(dy) ds` is finite. This file
provides the reduction of the case of almost surely finite energy to that case: `g` is switched off
after a stopping time, before its energy exceeds a level.

The field `g` with a random time `τ` gives the stopped field `g · 1_{s ≤ τ}`, whose energy is the
energy of `g` stopped at `τ`. The times to stop at come from the process of the `L²(ν)` norms of the
sections `g(s, ·)`, `MeasureTheory.Measure.fieldSectionNorm ν g`. Its accumulated energy is the
energy of `g` wherever the latter is finite, so its hitting times
`MeasureTheory.Measure.energyLocalizer` localize `g`. This follows the localization of Brownian
integrands, which have no space variable, in
`TauCeti.LocallyBrownianIntegrable.isLocalizingSequence_energyLocalizer`.

## Main results

* `MeasureTheory.Measure.fieldEnergy_ite_le`: the energy of the field stopped at `τ` is the energy
  stopped at `τ`.
* `MeasureTheory.Measure.energyLocalizer_fieldSectionNorm_le_iff`: if the energy up to the time `t`
  is finite, it is at least `C` exactly when the hitting time of `C` is at most `t`.
* `MeasureTheory.Measure.fieldEnergy_ite_le_energyLocalizer_le`: if the energy up to `T` is finite,
  the field stopped at the hitting time of `C` has energy at most `C` up to `T`.
* `TauCeti.IsPredictableField.ite_le`: stopping at a stopping time preserves predictability.
* `TauCeti.IsPredictableField.isLocalizingSequence_energyLocalizer`: if the energy is almost surely
  finite at every horizon, its hitting times of the levels `n + 1` form a localizing sequence.
* `TauCeti.IsPredictableField.ae_fieldEnergy_lt_top_iff_exists_isLocalizingSequence`: the energy is
  almost surely finite at every horizon if and only if the field, stopped along some localizing
  sequence, has finite mean energy at every horizon.
* `TauCeti.tendstoInFieldEnergy_ite_le`: if the energy up to `T` is almost surely finite and the
  random times `τ i` converge almost surely to `σ`, the stopped fields converge in energy up to `T`,
  in probability.
* `ProbabilityTheory.IsPreLocalizingSequence.tendstoInFieldEnergy_ite_le`: along stopping times
  tending almost surely to infinity, the stopped fields converge to the field in energy, in
  probability, whether or not the energy is finite.

## References

* J. Poisat, *Lecture notes on jump processes*, Université Paris-Dauphine, 2023, §5.1, Remark 5.1.
* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.2.D, for processes without a space variable.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

variable {E Ω : Type*} [MeasurableSpace E] {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {g : ℝ≥0 → E → Ω → ℝ} {ν : Measure E}

namespace MeasureTheory.Measure

open TauCeti

/-! ### Stopped fields -/

/-- The energy of a field switched off after the random time `τ` is the energy of the field, stopped
at `τ`. No measurability is needed. -/
theorem fieldEnergy_ite_le (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0)
    (ω : Ω) :
    ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0) T ω =
      stoppedProcess (ν.fieldEnergy g) τ T ω := by
  by_cases hν : SFinite ν
  swap
  · simp only [stoppedProcess_apply, fieldEnergy_of_not_sfinite hν]
  -- up to a horizon `S ≤ τ ω` the two fields agree
  have h (S : ℝ≥0) (hS : (S : WithTop ℝ≥0) ≤ τ ω) :
      ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0) S ω =
        ν.fieldEnergy g S ω := by
    refine fieldEnergy_congr ?_
    filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν S] with z hz
    exact ite_eq_left ((WithTop.coe_le_coe.2 hz.2).trans hS)
  rcases le_total (T : WithTop ℝ≥0) (τ ω) with hT | hT
  · rw [h T hT, stoppedProcess_eq_of_le hT]
  · obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hT)
    rw [stoppedProcess_eq_of_ge hT, ← hu, WithTop.untopA_eq_untop WithTop.coe_ne_top,
      WithTop.untop_coe, ← h u hu.le]
    refine fieldEnergy_eq_of_forall_eq_zero (WithTop.coe_le_coe.1 (hu ▸ hT)) fun s y hs ↦ ?_
    exact ite_eq_right (hu ▸ (WithTop.coe_lt_coe.2 hs).not_ge)

/-- Switching a field off after a random time does not increase its energy. -/
theorem fieldEnergy_ite_le_le (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0) T ω ≤
      ν.fieldEnergy g T ω := by
  simp only [fieldEnergy_def]
  refine lintegral_mono fun z ↦ ?_
  dsimp only
  split_ifs <;> simp

/-- Switching a field off after a random time switches the norms of its sections off after that
time. -/
theorem fieldSectionNorm_ite_le (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (τ : Ω → WithTop ℝ≥0)
    (s : ℝ≥0) (ω : Ω) :
    ν.fieldSectionNorm (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0) s ω =
      if (s : WithTop ℝ≥0) ≤ τ ω then ν.fieldSectionNorm g s ω else 0 := by
  simp only [fieldSectionNorm_def]
  split_ifs
  · rfl
  · exact lpNorm_fun_zero 2 ν

/-- Let the energy of a field up to `T` be finite. If the times `τ i ω` converge to `σ ω`, the
energy up to `T` of the difference of the fields stopped at `τ i` and at `σ` tends to zero. No
measurability is needed. -/
theorem tendsto_fieldEnergy_ite_le_sub {ι : Type*} {l : Filter ι} {τ : ι → Ω → WithTop ℝ≥0}
    {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0} {ω : Ω} (hfin : ν.fieldEnergy g T ω ≠ ∞)
    (hlim : Tendsto (τ · ω) l (𝓝 (σ ω))) :
    Tendsto (fun i ↦ ν.fieldEnergy
      ((fun (s : ℝ≥0) y ω ↦ if (s : WithTop ℝ≥0) ≤ τ i ω then g s y ω else 0) -
        fun (s : ℝ≥0) y ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then g s y ω else 0) T ω) l (𝓝 0) := by
  -- the stopped fields agree on `G (τ i ω)`; elsewhere one of them is `g` and the other one is `0`
  let G (u : WithTop ℝ≥0) : Set (ℝ≥0 × E) :=
    {z | (z.1 : WithTop ℝ≥0) ≤ u ↔ (z.1 : WithTop ℝ≥0) ≤ σ ω}
  have hle (u : WithTop ℝ≥0) : MeasurableSet {z : ℝ≥0 × E | (z.1 : WithTop ℝ≥0) ≤ u} :=
    measurableSet_le (WithTop.measurable_coe.comp measurable_fst) measurable_const
  have hG (u : WithTop ℝ≥0) : MeasurableSet (G u) := (hle u).iff (hle (σ ω))
  -- the energy as a finite measure in time and space
  let μ := ((Probability.timeMeasure T).prod ν).withDensity fun z ↦ ‖g z.1 z.2 ω‖ₑ ^ 2
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity (fieldEnergy_def ν g T ω ▸ hfin)
  have h (i : ι) : ν.fieldEnergy
      ((fun (s : ℝ≥0) y ω ↦ if (s : WithTop ℝ≥0) ≤ τ i ω then g s y ω else 0) -
        fun (s : ℝ≥0) y ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then g s y ω else 0) T ω =
      μ (G (τ i ω))ᶜ := by
    rw [withDensity_apply _ (hG _).compl, ← lintegral_indicator (hG _).compl, fieldEnergy_def]
    refine lintegral_congr fun z ↦ ?_
    simp only [Pi.sub_apply, indicator_apply, G, mem_compl_iff, mem_ofPred_eq]
    split_ifs <;> simp_all
  simp only [h]
  refine Tendsto.comp (g := fun u ↦ μ (G u)ᶜ) (tendsto_measure_compl_of_ae_eventually_mem
    (.of_forall fun u ↦ (hG u).nullMeasurableSet) ?_) hlim
  -- a time other than `σ ω` is eventually in `G u`
  have hne : ∀ᵐ s : ℝ≥0 ∂Probability.timeMeasure T, (s : WithTop ℝ≥0) ≠ σ ω := by
    have hsub : {s : ℝ≥0 | (s : WithTop ℝ≥0) = σ ω}.Subsingleton := fun s hs t ht ↦
      WithTop.coe_injective (hs.trans ht.symm)
    rw [Probability.timeMeasure_eq_nnvolume_restrict]
    exact measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero (nnvolume.restrict (Ioc 0 T)))
  filter_upwards [(withDensity_absolutelyContinuous _ _).ae_le
    (Measure.quasiMeasurePreserving_fst.ae hne)] with z hz
  rcases hz.lt_or_gt with h | h
  · filter_upwards [lt_mem_nhds h] with u hu using iff_of_true hu.le h.le
  · filter_upwards [gt_mem_nhds h] with u hu using iff_of_false hu.not_ge h.not_ge

/-! ### Stopping when the energy reaches a level -/

/-- If the energy of the field up to the time `t` is finite, it has reached the level `C` by the
time `t` exactly when its hitting time of `C` is at most `t`. -/
theorem energyLocalizer_fieldSectionNorm_le_iff [SFinite ν] {t : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure t).prod ν))
    (hfin : ν.fieldEnergy g t ω ≠ ∞) (C : ℝ≥0) :
    nnvolume.energyLocalizer (ν.fieldSectionNorm g) C ω ≤ t ↔ (C : ℝ≥0∞) ≤ ν.fieldEnergy g t ω := by
  rw [energyLocalizer_le_iff, accumulatedEnergy_finiteEnergyCutoff_fieldSectionNorm hg hfin]

/-- If the energy of the field up to `T` is finite, the field stopped when its energy reaches the
level `C` has energy at most `C` up to `T`. -/
theorem fieldEnergy_ite_le_energyLocalizer_le {T : ℝ≥0} {ω : Ω}
    (hg : AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω) ((Probability.timeMeasure T).prod ν))
    (hfin : ν.fieldEnergy g T ω ≠ ∞) (C : ℝ≥0) :
    ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤
      nnvolume.energyLocalizer (ν.fieldSectionNorm g) C ω then g s y ω else 0) T ω ≤ C := by
  by_cases hν : SFinite ν
  swap
  · simp only [fieldEnergy_of_not_sfinite hν, zero_le]
  have h := nnvolume.stoppedProcess_accumulatedEnergy_energyLocalizer_le (ν.fieldSectionNorm g)
    C T ω
  rw [stoppedProcess_apply] at h
  rw [fieldEnergy_ite_le, stoppedProcess_apply]
  -- the energy is also finite at the stopped horizon
  have hS : (min (T : WithTop ℝ≥0)
      (nnvolume.energyLocalizer (ν.fieldSectionNorm g) C ω)).untopA ≤ T :=
    WithTop.untopA_le (min_le_left _ _)
  rwa [← accumulatedEnergy_finiteEnergyCutoff_fieldSectionNorm (hg.mono_measure
    (Measure.prod_mono (Probability.timeMeasure_mono hS) le_rfl))
    (ne_top_of_le_ne_top hfin (ν.monotone_fieldEnergy g ω hS))]

end MeasureTheory.Measure

namespace TauCeti

variable {P : Measure Ω}

/-- A field has almost surely finite energy up to `T` if its stopped fields along random times
tending almost surely to infinity do. -/
theorem ae_fieldEnergy_lt_top_of_tendsto_top {τ : ℕ → Ω → WithTop ℝ≥0} {T : ℝ≥0}
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hfin : ∀ n, ∀ᵐ ω ∂P, ν.fieldEnergy
      (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then g s y ω else 0) T ω < ∞) :
    ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞ := by
  filter_upwards [hτ, ae_all_iff.2 hfin] with ω hω hω'
  obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 hω T).exists
  simpa only [Measure.fieldEnergy_ite_le, stoppedProcess_eq_of_le hn.le] using hω' n

/-- If the energy of a field up to `T` is almost surely finite, the field stopped when its energy
reaches the level `C` has mean energy up to `T` at most `C` times the total mass. -/
theorem lintegral_fieldEnergy_ite_le_energyLocalizer_le {T : ℝ≥0}
    (hg : ∀ᵐ ω ∂P, AEMeasurable (fun z : ℝ≥0 × E ↦ g z.1 z.2 ω)
      ((Probability.timeMeasure T).prod ν))
    (hfin : ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) (C : ℝ≥0) :
    ∫⁻ ω, ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤
      nnvolume.energyLocalizer (ν.fieldSectionNorm g) C ω then g s y ω else 0) T ω ∂P ≤
        C * P univ := by
  rw [← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [hg, hfin] with ω hgω hω
  exact Measure.fieldEnergy_ite_le_energyLocalizer_le hgω hω.ne C

namespace IsPredictableField

/-- Switching a predictable field off after a stopping time leaves it predictable. -/
protected theorem ite_le (hg : IsPredictableField ℱ g) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    IsPredictableField ℱ fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0 := by
  rw [isPredictableField_iff] at hg ⊢
  exact Measurable.ite (measurable_fst hτ.measurableSet_predictable_ge) hg measurable_const

/-- If the energy of a predictable field is almost surely finite at every horizon, its hitting times
of the levels `n + 1` form a localizing sequence. -/
theorem isLocalizingSequence_energyLocalizer [SFinite ν] (hg : IsPredictableField ℱ g)
    (hfin : ∀ T, ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    IsLocalizingSequence ℱ
      (fun n : ℕ ↦ nnvolume.energyLocalizer (ν.fieldSectionNorm g) ((n : ℝ≥0) + 1)) P :=
  hg.isStronglyPredictable_fieldSectionNorm.isLocalizingSequence_energyLocalizer nnvolume <|
    (ae_forall_fieldEnergy_lt_top hfin).mono fun ω hω T ↦
      (Measure.accumulatedEnergy_fieldSectionNorm_le
        (hg.measurable_section ω).aemeasurable).trans_lt (hω T)

/-- **Localization by the energy.** The energy of a predictable field is almost surely finite at
every horizon if and only if there is a localizing sequence along which the stopped fields have
finite mean energy at every horizon. -/
theorem ae_fieldEnergy_lt_top_iff_exists_isLocalizingSequence [IsFiniteMeasure P]
    (hg : IsPredictableField ℱ g) :
    (∀ T, ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) ↔
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ ∀ n T, ∫⁻ ω, ν.fieldEnergy
        (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then g s y ω else 0) T ω ∂P < ∞ := by
  by_cases hν : SFinite ν
  swap
  · simp only [Measure.fieldEnergy_of_not_sfinite hν, lintegral_zero, ENNReal.zero_lt_top,
      eventually_true, implies_true, and_true, true_iff]
    exact ⟨_, isLocalizingSequence_const_top ℱ P⟩
  refine ⟨fun hfin ↦ ⟨_, hg.isLocalizingSequence_energyLocalizer hfin, fun n T ↦
    (lintegral_fieldEnergy_ite_le_energyLocalizer_le
      (.of_forall fun ω ↦ (hg.measurable_section ω).aemeasurable) (hfin T) _).trans_lt
        (by finiteness)⟩, ?_⟩
  rintro ⟨τ, hτ, hfin⟩ T
  refine ae_fieldEnergy_lt_top_of_tendsto_top hτ.tendsto_top fun n ↦ ae_lt_top ?_ (hfin n T).ne
  exact ((hg.ite_le (hτ.isStoppingTime n)).measurable_fieldEnergy T).mono (ℱ.le T) le_rfl

end IsPredictableField

/-! ### Convergence of stopped fields -/

/-- **Continuity in the random time.** Let an almost everywhere jointly measurable field have almost
surely finite energy up to `T`. If the random times `τ i` converge almost surely to `σ`, then the
field stopped at `τ i` converges to the field stopped at `σ` in energy up to `T`, in probability. -/
theorem tendstoInFieldEnergy_ite_le [IsFiniteMeasure P] {ι : Type*} {l : Filter ι}
    [l.IsCountablyGenerated] {τ : ι → Ω → WithTop ℝ≥0} {σ : Ω → WithTop ℝ≥0} {T : ℝ≥0}
    (hg : AEMeasurable (fun z : (ℝ≥0 × Ω) × E ↦ g z.1.1 z.2 z.1.2)
      (((Probability.timeMeasure T).prod P).prod ν))
    (hτ : ∀ i, AEMeasurable (τ i) P) (hlim : ∀ᵐ ω ∂P, Tendsto (τ · ω) l (𝓝 (σ ω)))
    (hfin : ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    TendstoInFieldEnergy P ν T
      (fun i s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ i ω then g s y ω else 0) l
      fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then g s y ω else 0 := by
  rcases l.eq_or_neBot with rfl | hl
  · exact tendstoInFieldEnergy_iff.2 fun _ _ ↦ tendsto_bot
  have hσ : AEMeasurable σ P := aemeasurable_of_tendsto_metrizable_ae l hτ hlim
  have hm {ρ : Ω → WithTop ℝ≥0} (hρ : AEMeasurable ρ P) : AEMeasurable (fun z : (ℝ≥0 × Ω) × E ↦
      if (z.1.1 : WithTop ℝ≥0) ≤ ρ z.1.2 then g z.1.1 z.2 z.1.2 else 0)
        (((Probability.timeMeasure T).prod P).prod ν) := by
    refine (hg.indicator₀ (nullMeasurableSet_le
      (WithTop.measurable_coe.comp (measurable_fst.comp measurable_fst)).aemeasurable
      (hρ.comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_snd.comp
        Measure.quasiMeasurePreserving_fst)))).congr (.of_forall fun z ↦ ?_)
    simp only [indicator_apply, mem_ofPred_eq, Function.comp_apply]
  refine tendstoInFieldEnergy_of_ae_tendsto
    (.of_forall fun i ↦ aemeasurable_fieldEnergy ((hm (hτ i)).sub (hm hσ))) ?_
  filter_upwards [hlim, hfin] with ω hω hfinω
  exact Measure.tendsto_fieldEnergy_ite_le_sub hfinω.ne hω

end TauCeti

namespace ProbabilityTheory.IsPreLocalizingSequence

open TauCeti

/-- Along stopping times tending almost surely to infinity, the stopped fields of any random field
converge to the field in energy, in probability: up to `T` they agree with it once the stopping time
exceeds `T`. Neither measurability of the field nor finiteness of its energy is needed. -/
theorem tendstoInFieldEnergy_ite_le {P : Measure Ω} [IsFiniteMeasure P]
    {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsPreLocalizingSequence ℱ τ P) (ν : Measure E)
    (g : ℝ≥0 → E → Ω → ℝ) (T : ℝ≥0) :
    TendstoInFieldEnergy P ν T
      (fun n s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then g s y ω else 0) atTop g := by
  refine tendstoInFieldEnergy_iff.2 fun ε hε ↦ tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (hτ.tendsto_measure_le T) (fun _ ↦ zero_le)
      fun n ↦ measure_mono fun ω hω ↦ ?_
  by_contra hT
  refine hε.not_ge (hω.trans_eq ?_)
  rw [← ν.fieldEnergy_zero T ω]
  refine Measure.fieldEnergy_congr ?_
  filter_upwards [Probability.ae_mem_Ioc_timeMeasure_prod ν T] with z hz
  simp only [Pi.sub_apply, Pi.zero_apply, sub_self,
    ite_eq_left ((WithTop.coe_le_coe.2 hz.2).trans (not_le.1 hT).le)]

end ProbabilityTheory.IsPreLocalizingSequence
