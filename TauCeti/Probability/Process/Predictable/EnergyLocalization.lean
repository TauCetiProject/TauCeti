/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Process.LocalProperty
public import TauCeti.Probability.Process.EnergyLocalizer
public import TauCeti.Probability.Process.Predictable.Field
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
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
`MeasureTheory.Measure.energyLocalizer` localize `g`.

## Main definitions

* `MeasureTheory.Measure.fieldSectionNorm ν g`: the process `s ↦ ‖g(s, ·)‖` of `L²(ν)` norms.

## Main results

* `MeasureTheory.Measure.fieldEnergy_ite_le`: the energy of the field stopped at `τ` is the energy
  stopped at `τ`.
* `MeasureTheory.Measure.continuous_fieldEnergy`: an energy that is finite at every horizon is
  continuous in the horizon.
* `MeasureTheory.Measure.energyLocalizer_fieldSectionNorm_le_iff`: the energy has reached the level
  `C` by the time `t` exactly when the hitting time of `C` is at most `t`.
* `TauCeti.IsPredictableField.ite_le`: stopping at a stopping time preserves predictability.
* `TauCeti.IsPredictableField.isLocalizingSequence_energyLocalizer`: if the energy is almost surely
  finite, its hitting times of the levels `n + 1` form a localizing sequence.
* `TauCeti.IsPredictableField.ae_fieldEnergy_lt_top_iff_exists_isLocalizingSequence`: the energy is
  almost surely finite at every horizon if and only if the field, stopped along some localizing
  sequence, has finite mean energy at every horizon.
* `TauCeti.IsPredictableField.tendstoInFieldEnergy_ite_le`: if stopping times `τ i` converge almost
  surely to `τ`, the stopped fields converge in energy, in probability.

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
theorem fieldEnergy_ite_le (ν : Measure E) [SFinite ν] (g : ℝ≥0 → E → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0) T ω =
      stoppedProcess (ν.fieldEnergy g) τ T ω := by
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
theorem fieldEnergy_ite_le_le (ν : Measure E) [SFinite ν] (g : ℝ≥0 → E → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (T : ℝ≥0) (ω : Ω) :
    ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0) T ω ≤
      ν.fieldEnergy g T ω := by
  rw [fieldEnergy_ite_le]
  exact ν.monotone_fieldEnergy g ω (WithTop.untopA_le (min_le_left _ _))

/-! ### The norms of the sections -/

/-- The process `s ↦ ‖g(s, ·)‖` of the `L²(ν)` norms of the sections of a random field at fixed
times. It is `0` at the times at which the section is not square integrable. -/
noncomputable def fieldSectionNorm (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (ω : Ω) : ℝ :=
  (eLpNorm (fun y ↦ g s y ω) 2 ν).toReal

/-- The defining formula of the norm of a section. -/
theorem fieldSectionNorm_def (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    ν.fieldSectionNorm g s ω = (eLpNorm (fun y ↦ g s y ω) 2 ν).toReal :=
  (rfl)

/-- The norm of a section is nonnegative. -/
theorem fieldSectionNorm_nonneg (ν : Measure E) (g : ℝ≥0 → E → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    0 ≤ ν.fieldSectionNorm g s ω :=
  ENNReal.toReal_nonneg

/-- The squared norm of a section is at most the integral of its square, which may be infinite. -/
theorem eNorm_fieldSectionNorm_sq_le {s : ℝ≥0} {ω : Ω}
    (hg : AEStronglyMeasurable (fun y ↦ g s y ω) ν) :
    ‖ν.fieldSectionNorm g s ω‖ₑ ^ 2 ≤ ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν := by
  rw [← eLpNorm_two_sq_eq_lintegral hg, fieldSectionNorm_def, Real.eNorm_of_nonneg
    ENNReal.toReal_nonneg]
  gcongr
  exact ENNReal.ofReal_toReal_le

/-- The squared norm of a square integrable section is the integral of its square. -/
theorem eNorm_fieldSectionNorm_sq {s : ℝ≥0} {ω : Ω}
    (hg : AEStronglyMeasurable (fun y ↦ g s y ω) ν) (hfin : ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν ≠ ∞) :
    ‖ν.fieldSectionNorm g s ω‖ₑ ^ 2 = ∫⁻ y, ‖g s y ω‖ₑ ^ 2 ∂ν := by
  rw [← eLpNorm_two_sq_eq_lintegral hg] at hfin ⊢
  rw [fieldSectionNorm_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal fun h ↦ hfin (by simp [h])]

section Path

variable [SFinite ν] {ω : Ω} (hg : Measurable fun z : ℝ≥0 × E ↦ g z.1 z.2 ω)
include hg

/-- The accumulated energy of the norms of the sections is at most the energy of the field. -/
theorem accumulatedEnergy_fieldSectionNorm_le (T : ℝ≥0) :
    nnvolume.accumulatedEnergy (ν.fieldSectionNorm g) T ω ≤ ν.fieldEnergy g T ω := by
  rw [accumulatedEnergy_eq_setLIntegral_Ioc, fieldEnergy_eq_setLIntegral hg.aemeasurable]
  exact lintegral_mono fun s ↦ eNorm_fieldSectionNorm_sq_le
    (hg.comp measurable_prodMk_left).aestronglyMeasurable

/-- At a horizon at which the energy of the field is finite, it is the accumulated energy of the
norms of the sections. -/
theorem accumulatedEnergy_fieldSectionNorm {T : ℝ≥0} (hfin : ν.fieldEnergy g T ω ≠ ∞) :
    nnvolume.accumulatedEnergy (ν.fieldSectionNorm g) T ω = ν.fieldEnergy g T ω := by
  rw [fieldEnergy_eq_setLIntegral hg.aemeasurable] at hfin
  rw [accumulatedEnergy_eq_setLIntegral_Ioc, fieldEnergy_eq_setLIntegral hg.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_lt_top (hg.eNorm.pow_const 2).lintegral_prod_right' hfin] with s hs
  exact eNorm_fieldSectionNorm_sq (hg.comp measurable_prodMk_left).aestronglyMeasurable hs.ne

/-- At a horizon at which the energy of the field is finite, cutting the norms of the sections off
at infinite energy does not change their accumulated energy. -/
theorem accumulatedEnergy_finiteEnergyCutoff_fieldSectionNorm {T : ℝ≥0}
    (hfin : ν.fieldEnergy g T ω ≠ ∞) :
    nnvolume.accumulatedEnergy (nnvolume.finiteEnergyCutoff (ν.fieldSectionNorm g)) T ω =
      ν.fieldEnergy g T ω := by
  have h := accumulatedEnergy_fieldSectionNorm hg hfin
  rw [accumulatedEnergy_finiteEnergyCutoff_of_lt_top _ (h ▸ hfin.lt_top), h]

/-- The energy of the field has reached the level `C` by the time `t` exactly when its hitting time
of `C` is at most `t`. -/
theorem energyLocalizer_fieldSectionNorm_le_iff {t : ℝ≥0} (hfin : ν.fieldEnergy g t ω ≠ ∞)
    (C : ℝ≥0) :
    nnvolume.energyLocalizer (ν.fieldSectionNorm g) C ω ≤ t ↔ (C : ℝ≥0∞) ≤ ν.fieldEnergy g t ω := by
  rw [energyLocalizer_le_iff, accumulatedEnergy_finiteEnergyCutoff_fieldSectionNorm hg hfin]

variable (hfin : ∀ T, ν.fieldEnergy g T ω ≠ ∞)
include hfin

/-- An energy that is finite at every horizon is a continuous function of the horizon. -/
theorem continuous_fieldEnergy : Continuous fun T ↦ ν.fieldEnergy g T ω := by
  simpa only [accumulatedEnergy_finiteEnergyCutoff_fieldSectionNorm hg (hfin _)] using
    nnvolume.continuous_accumulatedEnergy_finiteEnergyCutoff (ν.fieldSectionNorm g) ω

/-- The field stopped when its energy reaches the level `C` has energy at most `C`. -/
theorem fieldEnergy_ite_le_energyLocalizer_le (C T : ℝ≥0) :
    ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤
      nnvolume.energyLocalizer (ν.fieldSectionNorm g) C ω then g s y ω else 0) T ω ≤ C := by
  have h := nnvolume.stoppedProcess_accumulatedEnergy_energyLocalizer_le (ν.fieldSectionNorm g)
    C T ω
  rw [stoppedProcess_apply] at h
  rwa [fieldEnergy_ite_le, stoppedProcess_apply,
    ← accumulatedEnergy_finiteEnergyCutoff_fieldSectionNorm hg (hfin _)]

end Path

end MeasureTheory.Measure

namespace TauCeti

variable {P : Measure Ω}

/-- If the energy is almost surely finite at each horizon, then almost surely it is finite at all
horizons. -/
theorem ae_forall_fieldEnergy_lt_top [SFinite ν] (hfin : ∀ T, ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    ∀ᵐ ω ∂P, ∀ T, ν.fieldEnergy g T ω < ∞ := by
  filter_upwards [ae_all_iff.2 fun n : ℕ ↦ hfin n] with ω hω T
  obtain ⟨n, hn⟩ := exists_nat_ge T
  exact (ν.monotone_fieldEnergy g ω hn).trans_lt (hω n)

/-- A field has almost surely finite energy up to `T` if its stopped fields along random times
tending almost surely to infinity do. -/
theorem ae_fieldEnergy_lt_top_of_tendsto_top [SFinite ν] {τ : ℕ → Ω → WithTop ℝ≥0} {T : ℝ≥0}
    (hτ : ∀ᵐ ω ∂P, Tendsto (τ · ω) atTop (𝓝 ⊤))
    (hfin : ∀ n, ∀ᵐ ω ∂P, ν.fieldEnergy
      (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then g s y ω else 0) T ω < ∞) :
    ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞ := by
  filter_upwards [hτ, ae_all_iff.2 hfin] with ω hω hω'
  obtain ⟨n, hn⟩ := ((WithTop.tendsto_nhds_top_iff _).1 hω T).exists
  simpa only [Measure.fieldEnergy_ite_le, stoppedProcess_eq_of_le hn.le] using hω' n

namespace IsPredictableField

/-- Switching a predictable field off after a stopping time leaves it predictable. -/
protected theorem ite_le (hg : IsPredictableField ℱ g) {τ : Ω → WithTop ℝ≥0}
    (hτ : IsStoppingTime ℱ τ) :
    IsPredictableField ℱ fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then g s y ω else 0 := by
  rw [isPredictableField_iff] at hg ⊢
  exact Measurable.ite (measurable_fst hτ.measurableSet_predictable_ge) hg measurable_const

variable [SFinite ν]

/-- The norms of the sections of a predictable field form a predictable process. -/
theorem isStronglyPredictable_fieldSectionNorm (hg : IsPredictableField ℱ g) :
    IsStronglyPredictable ℱ (ν.fieldSectionNorm g) := by
  have hg' := isPredictableField_iff.1 hg
  have h (p : ℝ≥0 × Ω) : ν.fieldSectionNorm g p.1 p.2 =
      ((∫⁻ y, ‖g p.1 y p.2‖ₑ ^ 2 ∂ν) ^ (2⁻¹ : ℝ)).toReal := by
    have hm : Measurable fun y ↦ g p.1 y p.2 := hg.measurable.comp measurable_prodMk_left
    rw [Measure.fieldSectionNorm_def, ← eLpNorm_two_sq_eq_lintegral hm.aestronglyMeasurable]
    exact congrArg _ (ENNReal.pow_rpow_inv_natCast two_ne_zero _).symm
  -- integrate over `E` with the predictable σ-algebra on `ℝ≥0 × Ω`
  let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  rw [IsStronglyPredictable, Function.uncurry_def]
  simp only [h]
  exact ((hg'.eNorm.pow_const 2).lintegral_prod_right'.pow_const _).ennreal_toReal
    |>.stronglyMeasurable

/-- If the energy of a predictable field is almost surely finite, its hitting times of the levels
`n + 1` form a localizing sequence. -/
theorem isLocalizingSequence_energyLocalizer (hg : IsPredictableField ℱ g)
    (hfin : ∀ T, ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    IsLocalizingSequence ℱ
      (fun n : ℕ ↦ nnvolume.energyLocalizer (ν.fieldSectionNorm g) ((n : ℝ≥0) + 1)) P where
  isStoppingTime n := hg.isStronglyPredictable_fieldSectionNorm.isStoppingTime_energyLocalizer _ _
  mono := .of_forall fun ω ↦ (nnvolume.monotone_energyLocalizer _ ω).comp fun _ _ hij ↦
    add_le_add (Nat.cast_le.2 hij) le_rfl
  tendsto_top := by
    filter_upwards [ae_forall_fieldEnergy_lt_top hfin] with ω hω
    exact (nnvolume.tendsto_energyLocalizer _ ω fun t ↦
      (Measure.accumulatedEnergy_fieldSectionNorm_le (hg.measurable_section ω) t).trans_lt
        (hω t)).comp (tendsto_atTop_mono
          (fun n ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop)

/-- If the energy of a predictable field is almost surely finite, the field stopped when its energy
reaches the level `C` has mean energy at most `C` times the total mass. -/
theorem lintegral_fieldEnergy_ite_le_energyLocalizer_le (hg : IsPredictableField ℱ g)
    (hfin : ∀ T, ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) (C T : ℝ≥0) :
    ∫⁻ ω, ν.fieldEnergy (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤
      nnvolume.energyLocalizer (ν.fieldSectionNorm g) C ω then g s y ω else 0) T ω ∂P ≤
        C * P univ := by
  rw [← lintegral_const]
  refine lintegral_mono_ae ?_
  filter_upwards [ae_forall_fieldEnergy_lt_top hfin] with ω hω
  exact Measure.fieldEnergy_ite_le_energyLocalizer_le (hg.measurable_section ω)
    (fun T ↦ (hω T).ne) C T

/-- **Localization by the energy.** The energy of a predictable field is almost surely finite at
every horizon if and only if there is a localizing sequence along which the stopped fields have
finite mean energy at every horizon. -/
theorem ae_fieldEnergy_lt_top_iff_exists_isLocalizingSequence [IsFiniteMeasure P]
    (hg : IsPredictableField ℱ g) :
    (∀ T, ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) ↔
      ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence ℱ τ P ∧ ∀ n T, ∫⁻ ω, ν.fieldEnergy
        (fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then g s y ω else 0) T ω ∂P < ∞ := by
  refine ⟨fun hfin ↦ ⟨_, hg.isLocalizingSequence_energyLocalizer hfin, fun n T ↦
    (hg.lintegral_fieldEnergy_ite_le_energyLocalizer_le hfin _ T).trans_lt (by finiteness)⟩, ?_⟩
  rintro ⟨τ, hτ, hfin⟩ T
  refine ae_fieldEnergy_lt_top_of_tendsto_top hτ.tendsto_top fun n ↦ ae_lt_top ?_ (hfin n T).ne
  exact ((hg.ite_le (hτ.isStoppingTime n)).measurable_fieldEnergy T).mono (ℱ.le T) le_rfl

/-- **Continuity in the stopping time.** Let a predictable field have almost surely finite energy up
to `T`. If the stopping times `τ i` converge almost surely to the stopping time `σ`, then the field
stopped at `τ i` converges to the field stopped at `σ` in energy, in probability. -/
theorem tendstoInFieldEnergy_ite_le [IsFiniteMeasure P] (hg : IsPredictableField ℱ g) {ι : Type*}
    {l : Filter ι} [l.IsCountablyGenerated] {τ : ι → Ω → WithTop ℝ≥0} {σ : Ω → WithTop ℝ≥0}
    (hτ : ∀ i, IsStoppingTime ℱ (τ i)) (hσ : IsStoppingTime ℱ σ)
    (hlim : ∀ᵐ ω ∂P, Tendsto (τ · ω) l (𝓝 (σ ω))) {T : ℝ≥0}
    (hfin : ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    TendstoInFieldEnergy P ν T
      (fun i s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ i ω then g s y ω else 0) l
      fun s y ω ↦ if (s : WithTop ℝ≥0) ≤ σ ω then g s y ω else 0 := by
  have hdiff (i : ι) := (hg.ite_le (hτ i)).sub (hg.ite_le hσ)
  refine tendstoInFieldEnergy_of_ae_tendsto (.of_forall fun i ↦
    ((hdiff i).measurable_fieldEnergy T).mono (ℱ.le T) le_rfl |>.aemeasurable) ?_
  filter_upwards [hlim, hfin] with ω hω hfinω
  simp only [Measure.fieldEnergy_def] at hfinω ⊢
  rw [← lintegral_zero (μ := (Probability.timeMeasure T).prod ν)]
  refine tendsto_lintegral_filter_of_dominated_convergence (fun z ↦ ‖g z.1 z.2 ω‖ₑ ^ 2)
    (.of_forall fun i ↦ ((hdiff i).measurable_section ω).eNorm.pow_const 2)
    (.of_forall fun i ↦ .of_forall fun z ↦ ?_) hfinω.ne ?_
  · simp only [Pi.sub_apply]
    split_ifs <;> simp
  -- at a time other than `σ ω` the two stopped fields eventually agree
  have hne : ∀ᵐ s : ℝ≥0 ∂Probability.timeMeasure T, (s : WithTop ℝ≥0) ≠ σ ω := by
    have hsub : {s : ℝ≥0 | (s : WithTop ℝ≥0) = σ ω}.Subsingleton := fun s hs t ht ↦
      WithTop.coe_injective (hs.trans ht.symm)
    rw [Probability.timeMeasure_eq_nnvolume_restrict]
    exact measure_eq_zero_iff_ae_notMem.1 (hsub.measure_zero (nnvolume.restrict (Ioc 0 T)))
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hne] with z hz
  refine tendsto_nhds_of_eventually_eq ?_
  rcases hz.lt_or_gt with h | h
  · filter_upwards [hω.eventually_const_lt h] with i hi
    simp only [Pi.sub_apply, ite_eq_left hi.le, ite_eq_left h.le, sub_self]
    simp
  · filter_upwards [hω.eventually_lt_const h] with i hi
    simp only [Pi.sub_apply, ite_eq_right hi.not_ge, ite_eq_right h.not_ge, sub_self]
    simp

/-- Along stopping times tending almost surely to infinity, the stopped fields of a predictable
field with almost surely finite energy converge to the field in energy, in probability. -/
theorem tendstoInFieldEnergy_ite_le_of_isPreLocalizingSequence [IsFiniteMeasure P]
    (hg : IsPredictableField ℱ g) {τ : ℕ → Ω → WithTop ℝ≥0} (hτ : IsPreLocalizingSequence ℱ τ P)
    {T : ℝ≥0} (hfin : ∀ᵐ ω ∂P, ν.fieldEnergy g T ω < ∞) :
    TendstoInFieldEnergy P ν T
      (fun n s y ω ↦ if (s : WithTop ℝ≥0) ≤ τ n ω then g s y ω else 0) atTop g := by
  have h := hg.tendstoInFieldEnergy_ite_le (σ := fun _ ↦ ⊤) hτ.isStoppingTime
    ((isLocalizingSequence_const_top ℱ P).isStoppingTime 0) hτ.tendsto_top hfin
  simpa only [le_top, ite_true] using h

end IsPredictableField

end TauCeti
