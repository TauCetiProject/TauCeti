/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
public import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.Basic
public import TauCeti.Order.LeftStep

import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.VectorMeasure.AddContent
import TauCeti.MeasureTheory.Measure.Stieltjes.Differentiation
import TauCeti.MeasureTheory.VectorMeasure.RadonNikodymProperty.BoundedDensity

/-!
# Densities with respect to a Stieltjes measure

Let `v` be a nondecreasing right-continuous real function on a time axis with a least element, and
let `f` be a function with values in a Banach space `F` whose increments are dominated by those of
`v`: `‖f t - f s‖ ≤ v t - v s` for `s ≤ t`. The main example is a right-continuous function `f` of
locally bounded variation and its accumulated variation `v`. If `F` has the Radon–Nikodým property,
then `f` has a density `h` for the Stieltjes measure `dv`, bounded by one:
`f t - f s = ∫ u in (s, t], h u dv`.

The density is a derivative. For `dv`-almost every `t`, the difference quotients
`(v t - v s)⁻¹ • (f t - f s)` converge to `h t` as `s` increases to `t`, and the quotient at the
immediate predecessor of `t`, if there is one, equals `h t`. So `h` can be computed along the left
steps of finite sets of times which fill the time axis. This form is the one used for processes: the
quotients along a fixed sequence of finite sets are jointly measurable in time and in a parameter,
so that the densities of a family of functions can be chosen jointly measurable.

## Main results

* `Monotone.ae_tendsto_inv_smul_sub_nhdsLT`, `Monotone.ae_inv_smul_sub_eq_of_covBy`: a function with
  a density `h` for `dv` has the derivative `h` from the left, almost everywhere.
* `TauCeti.HasRNP.exists_setIntegral_Ioc_stieltjesMeasureOfMono_eq_sub`: existence of the density.
* `TauCeti.HasRNP.setIntegral_Ioc_eq_sub_of_tendsto_leftStep`: every limit of difference quotients
  along left steps is a density.

## References

* J. Diestel, J. J. Uhl, *Vector Measures*, Chapter III, for the Radon–Nikodým property.
* J. Jacod, A. N. Shiryaev, *Limit Theorems for Stochastic Processes*, second edition,
  Proposition I.3.13, for the application to processes.
-/

public section

open Filter MeasureTheory Set TauCeti
open scoped ENNReal Topology

variable {ι F : Type*} [ConditionallyCompleteLinearOrder ι] [OrderBot ι] [TopologicalSpace ι]
  [OrderTopology ι] [SecondCountableTopology ι] [MeasurableSpace ι] [BorelSpace ι]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {f h : ι → F} {v : ι → ℝ}

namespace Monotone

omit [OrderBot ι] in
/-- If `f` has a density for the Stieltjes measure of `v`, its difference quotients are averages. -/
private theorem setAverage_Ioc_eq_inv_smul_sub (hv : Monotone v) (hv_rc : IsRightContinuous v)
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s) {s t : ι}
    (hst : s ≤ t) :
    ⨍ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = (v t - v s)⁻¹ • (f t - f s) := by
  rw [setAverage_eq, hf s t hst, measureReal_def, hv.stieltjesMeasureOfMono_Ioc hv_rc,
    ENNReal.toReal_ofReal (sub_nonneg.2 (hv hst))]

/-- **Derivative from the left with respect to a clock.** Let `v` be nondecreasing and
right-continuous. If `f` has a locally integrable density `h` for the Stieltjes measure of `v`, then
at almost every time `t` the quotients `(v t - v s)⁻¹ • (f t - f s)` converge to `h t` as `s`
increases to `t`. -/
theorem ae_tendsto_inv_smul_sub_nhdsLT [CompleteSpace F] (hv : Monotone v)
    (hv_rc : IsRightContinuous v) (hh : LocallyIntegrable h (stieltjesMeasureOfMono v))
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s) :
    ∀ᵐ t ∂stieltjesMeasureOfMono v,
      Tendsto (fun s ↦ (v t - v s)⁻¹ • (f t - f s)) (𝓝[<] t) (𝓝 (h t)) := by
  have h1 := hv.stieltjesMeasureOfMono_eq_toMeasure hv_rc
  have h2 := (StieltjesFunction.ofMonotone hv hv_rc).ae_tendsto_setAverage_Ioc_nhdsLT (h1 ▸ hh)
  rw [← h1] at h2
  filter_upwards [h2] with t ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact hv.setAverage_Ioc_eq_inv_smul_sub hv_rc hf (le_of_lt hs)

omit [OrderBot ι] in
/-- Let `v` be nondecreasing and right-continuous. If `f` has a density `h` for the Stieltjes
measure of `v`, then at almost every time `t` with an immediate predecessor `p`, the quotient
`(v t - v p)⁻¹ • (f t - f p)` is `h t`. -/
theorem ae_inv_smul_sub_eq_of_covBy [CompleteSpace F] (hv : Monotone v)
    (hv_rc : IsRightContinuous v)
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s) :
    ∀ᵐ t ∂stieltjesMeasureOfMono v, ∀ p, p ⋖ t → (v t - v p)⁻¹ • (f t - f p) = h t := by
  have h1 := hv.stieltjesMeasureOfMono_eq_toMeasure hv_rc
  have h2 := (StieltjesFunction.ofMonotone hv hv_rc).ae_setAverage_Ioc_eq_of_covBy h
  rw [← h1] at h2
  filter_upwards [h2] with t ht p hp
  rw [← hv.setAverage_Ioc_eq_inv_smul_sub hv_rc hf hp.le, ht p hp]

/-- If two functions agree up to time `b`, so do their densities, almost everywhere. -/
private theorem ae_eq_of_eqOn_Iic [CompleteSpace F] (hv : Monotone v) (hv_rc : IsRightContinuous v)
    {f' h' : ι → F} {b : ι} (hh : LocallyIntegrable h (stieltjesMeasureOfMono v))
    (hh' : LocallyIntegrable h' (stieltjesMeasureOfMono v))
    (hf : ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s)
    (hf' : ∀ s t, s ≤ t → ∫ u in Ioc s t, h' u ∂stieltjesMeasureOfMono v = f' t - f' s)
    (hff' : EqOn f f' (Iic b)) :
    ∀ᵐ t ∂stieltjesMeasureOfMono v, t ≤ b → h t = h' t := by
  filter_upwards [hv.ae_tendsto_inv_smul_sub_nhdsLT hv_rc hh hf,
    hv.ae_tendsto_inv_smul_sub_nhdsLT hv_rc hh' hf', hv.ae_inv_smul_sub_eq_of_covBy hv_rc hf,
    hv.ae_inv_smul_sub_eq_of_covBy hv_rc hf',
    measure_eq_zero_iff_ae_notMem.1 (stieltjesMeasureOfMono_singleton_bot v)]
    with t ht ht' hp hp' hbot htb
  by_cases hcov : ∃ p, p ⋖ t
  · obtain ⟨p, hpt⟩ := hcov
    rw [← hp p hpt, ← hp' p hpt, hff' htb, hff' (hpt.le.trans htb)]
  · have : (𝓝[<] t).NeBot := ⟨fun h0 ↦ (nhdsLT_eq_bot_iff.1 h0).elim
      (fun h ↦ hbot (isBot_iff_eq_bot.1 h)) hcov⟩
    refine tendsto_nhds_unique ht (ht'.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [hff' htb, hff' ((le_of_lt hs).trans htb)]

end Monotone

namespace TauCeti

omit [OrderBot ι] [NormedSpace ℝ F] in
/-- A bounded strongly measurable function is locally integrable for a Stieltjes measure. -/
private theorem locallyIntegrable_stieltjesMeasureOfMono (hm : StronglyMeasurable h)
    (h1 : ∀ t, ‖h t‖ ≤ 1) : LocallyIntegrable h (stieltjesMeasureOfMono v) :=
  (locallyIntegrable_const (1 : ℝ)).mono hm.aestronglyMeasurable
    (.of_forall fun t ↦ by simpa using h1 t)

namespace HasRNP

/-- Existence of the density for the function stopped at a horizon `b`. -/
private theorem exists_setIntegral_Ioc_eq_sub_min (hF : HasRNP F) (hv : Monotone v)
    (hv_rc : IsRightContinuous v) (hfv : ∀ s t, s ≤ t → ‖f t - f s‖ ≤ v t - v s) (b : ι) :
    ∃ h : ι → F, StronglyMeasurable h ∧ (∀ t, ‖h t‖ ≤ 1) ∧
      ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f (min t b) - f (min s b) := by
  set μ := (stieltjesMeasureOfMono v).restrict (Ioc ⊥ b)
  have : IsFiniteMeasure μ := ⟨by simp [μ, lt_top_iff_ne_top]⟩
  have hle : ∀ s ∈ {s | ∃ a b, a ≤ b ∧ s = Ioc a b},
      ‖AddContent.onIoc (fun t ↦ f (min t b)) s‖ₑ ≤ μ s := by
    rintro _ ⟨s, t, hst, rfl⟩
    rw [AddContent.onIoc_apply hst, Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc,
      sup_bot_eq, hv.stieltjesMeasureOfMono_Ioc hv_rc, ← ofReal_norm]
    rcases le_total s b with hsb | hbs
    · rw [min_eq_left hsb]
      exact ENNReal.ofReal_le_ofReal (hfv _ _ (le_min hst hsb))
    · simp [min_eq_right hbs, min_eq_right (hbs.trans hst)]
  have hgen : (inferInstance : MeasurableSpace ι) =
      MeasurableSpace.generateFrom {s | ∃ a b, a ≤ b ∧ s = Ioc a b} := by
    rw [BorelSpace.measurable_eq (X := ι), borel_eq_generateFrom_Ioc_le ι]
    congr! 7 with s a b
    ext u
    exact and_congr_right fun _ ↦ eq_comm
  have := hF.completeSpace
  obtain ⟨ν, hν, hν_le⟩ :=
    VectorMeasure.exists_extension_of_isSetSemiring_of_le_measure_of_generateFrom
      IsSetSemiring.Ioc hle hgen
  obtain ⟨h, hm, h1, rfl⟩ :=
    hF.exists_withDensityᵥ_eq_of_forall_eNorm_le μ ν fun s _ ↦ hν_le s
  have hi : Integrable h μ := .of_bound hm.aestronglyMeasurable 1 (.of_forall h1)
  refine ⟨(Ioc ⊥ b).indicator h, hm.indicator measurableSet_Ioc,
    fun t ↦ (norm_indicator_le_norm_self h t).trans (h1 t), fun s t hst ↦ ?_⟩
  have := hν _ ⟨s, t, hst, rfl⟩
  rw [AddContent.onIoc_apply hst, withDensityᵥ_apply hi measurableSet_Ioc] at this
  rw [← this, setIntegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc]

/-- **Density with respect to a Stieltjes measure.** Let `v` be nondecreasing and right-continuous,
and let `f` take values in a space with the Radon–Nikodým property, with
`‖f t - f s‖ ≤ v t - v s` for `s ≤ t`. Then there is a strongly measurable function `h`, bounded by
one, with `f t - f s = ∫ u in (s, t], h u dv` for all `s ≤ t`. The function `v` can be unbounded. -/
theorem exists_setIntegral_Ioc_stieltjesMeasureOfMono_eq_sub (hF : HasRNP F) (hv : Monotone v)
    (hv_rc : IsRightContinuous v) (hfv : ∀ s t, s ≤ t → ‖f t - f s‖ ≤ v t - v s) :
    ∃ h : ι → F, StronglyMeasurable h ∧ (∀ t, ‖h t‖ ≤ 1) ∧
      ∀ s t, s ≤ t → ∫ u in Ioc s t, h u ∂stieltjesMeasureOfMono v = f t - f s := by
  have := hF.completeSpace
  obtain ⟨b, hbm, hb⟩ := exists_seq_monotone_tendsto_atTop_atTop ι
  choose h hm h1 hint using fun n ↦ hF.exists_setIntegral_Ioc_eq_sub_min hv hv_rc hfv (b n)
  have hloc (n : ℕ) : LocallyIntegrable (h n) (stieltjesMeasureOfMono v) :=
    locallyIntegrable_stieltjesMeasureOfMono (hm n) (h1 n)
  -- The densities for two horizons agree almost everywhere up to the smaller one.
  have key : ∀ᵐ t ∂stieltjesMeasureOfMono v, ∀ n m, n ≤ m → t ≤ b n → h m t = h n t := by
    refine ae_all_iff.2 fun n ↦ ae_all_iff.2 fun m ↦ ?_
    by_cases hnm : n ≤ m
    · filter_upwards [hv.ae_eq_of_eqOn_Iic hv_rc (hloc m) (hloc n) (hint m) (hint n) (b := b n)
        fun t ht ↦ by simp [min_eq_left (mem_Iic.1 ht),
          min_eq_left ((mem_Iic.1 ht).trans (hbm hnm))]] with t ht _ using ht
    · exact .of_forall fun t h ↦ absurd h hnm
  set g : ι → F := fun t ↦ limUnder atTop (h · t)
  have hg : StronglyMeasurable g := StronglyMeasurable.limUnder hm
  refine ⟨fun t ↦ if ‖g t‖ ≤ 1 then g t else 0,
    .ite (measurableSet_le hg.norm.measurable measurable_const) hg stronglyMeasurable_zero,
    fun t ↦ by dsimp only; split_ifs with ht <;> simp [ht], fun s t hst ↦ ?_⟩
  obtain ⟨n, hn⟩ := (hb.eventually_ge_atTop t).exists
  have := hint n s t hst
  rw [min_eq_left hn, min_eq_left (hst.trans hn)] at this
  rw [← this]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [key] with u hu hust
  have hgu : g u = h n u := (tendsto_const_nhds.congr' <| (eventually_ge_atTop n).mono
    fun m hm ↦ (hu n m hm (hust.2.trans hn)).symm).limUnder_eq
  rw [hgu, ite_eq_left (h1 n u)]

/-- **The density as a limit along left steps.** Let `v` be nondecreasing and right-continuous, and
let `f` take values in a space with the Radon–Nikodým property, with `‖f t - f s‖ ≤ v t - v s` for
`s ≤ t`. Let `p n t` be the left step of `t` along finite sets `S n`, and assume that `p n t` is
eventually the immediate predecessor of `t` if there is one, and increases to `t` otherwise. If
`g t` is the limit of `(v t - v (p n t))⁻¹ • (f t - f (p n t))` whenever this limit exists and has
norm at most one, then `f t - f s = ∫ u in (s, t], g u dv` for all `s ≤ t`. The value of `g` at the
other times is not constrained: they form a null set for `dv`. -/
theorem setIntegral_Ioc_eq_sub_of_tendsto_leftStep (hF : HasRNP F) (hv : Monotone v)
    (hv_rc : IsRightContinuous v) (hfv : ∀ s t, s ≤ t → ‖f t - f s‖ ≤ v t - v s)
    {S : ℕ → Finset ι} (hS : ∀ p t, p ⋖ t → ∀ᶠ n in atTop, (S n).leftStep t = p)
    (hS' : ∀ t, t ≠ ⊥ → (∀ p, ¬ p ⋖ t) → Tendsto (fun n ↦ (S n).leftStep t) atTop (𝓝[<] t))
    {g : ι → F} (hg : ∀ t c, ‖c‖ ≤ 1 → Tendsto (fun n ↦ (v t - v ((S n).leftStep t))⁻¹ •
      (f t - f ((S n).leftStep t))) atTop (𝓝 c) → g t = c) {s t : ι} (hst : s ≤ t) :
    ∫ u in Ioc s t, g u ∂stieltjesMeasureOfMono v = f t - f s := by
  have := hF.completeSpace
  obtain ⟨h, hm, h1, hint⟩ :=
    hF.exists_setIntegral_Ioc_stieltjesMeasureOfMono_eq_sub hv hv_rc hfv
  have hloc := locallyIntegrable_stieltjesMeasureOfMono (v := v) hm h1
  rw [← hint s t hst]
  refine setIntegral_congr_ae measurableSet_Ioc ?_
  filter_upwards [hv.ae_tendsto_inv_smul_sub_nhdsLT hv_rc hloc hint,
    hv.ae_inv_smul_sub_eq_of_covBy hv_rc hint] with u hu hup hus
  refine hg u _ (h1 u) ?_
  by_cases hcov : ∃ p, p ⋖ u
  · obtain ⟨p, hp⟩ := hcov
    refine tendsto_const_nhds.congr' ((hS p u hp).mono fun n hn ↦ ?_)
    simp only [hn, hup p hp]
  · exact hu.comp (hS' u hus.1.ne_bot (not_exists.1 hcov))

end HasRNP

end TauCeti
