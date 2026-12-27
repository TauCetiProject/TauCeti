/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ERealExp
public import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp

/-!
# Tightness and integrals of coercive functions

Call `V : X → ℝ≥0∞` coercive if each of its sublevel sets `{V ≤ r}`, for finite `r`, lies in a
compact set. By Markov's inequality, a set of measures is tight if the integrals `∫⁻ x, V x ∂μ` of
a coercive function have a common finite bound.

Conversely, a tight finite measure integrates a coercive function, and even its exponential. In
this converse `V` is lower semicontinuous with compact sublevel sets.

## Main results

* `TauCeti.isTightMeasureSet_of_lintegral_le`: a finite bound on the integrals of a coercive
  function gives tightness.
* `MeasureTheory.IsTightMeasureSet.exists_lintegral_exp_ne_top`: a tight finite measure on an `R₁`
  space has a finite exponential moment of a lower semicontinuous function with compact sublevel
  sets.

## References

* A. Dembo, O. Zeitouni, *Large Deviations Techniques and Applications*, 2nd ed., Springer (1998),
  Lemma 6.2.6. There the compact sets are chosen in the same way, but no function is formed.
* Adapted from LML (https://github.com/anhhuyalex/LML at commit
  3e9c56282aa894f8ba05cd008cd6d399a2104501, Apache 2.0), files
  `LeanMachineLearning/ForMathlib/Probability/LargeDeviationsRandomMeasure.lean` and
  `LeanMachineLearning/ForMathlib/Probability/Sanov.lean`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- **Tightness from the integrals of a coercive function.** Let every sublevel set `{V ≤ r}` with
finite `r` lie in a compact set. If the integrals of `V` against the measures in `S` have a common
finite bound, then `S` is tight. -/
theorem TauCeti.isTightMeasureSet_of_lintegral_le {S : Set (Measure X)} {V : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hV : ∀ μ ∈ S, AEMeasurable V μ) (hK : ∀ r : ℝ≥0, ∃ K, IsCompact K ∧ {x | V x ≤ r} ⊆ K)
    (hC : C ≠ ∞) (h : ∀ μ ∈ S, ∫⁻ x, V x ∂μ ≤ C) : IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun δ hδ ↦ ?_
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ≥0, 0 < R ∧ C / R ≤ δ := by
    have hlim : Tendsto (fun R : ℝ≥0 ↦ C / R) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_div (ENNReal.tendsto_coe_nhds_top.2 tendsto_id) (.inr hC)
    exact ((eventually_gt_atTop 0).and (hlim.eventually_le_const hδ)).exists
  obtain ⟨K, hK, hVK⟩ := hK R
  refine ⟨K, hK, fun μ hμ ↦ ?_⟩
  calc μ Kᶜ ≤ μ {x | (R : ℝ≥0∞) ≤ V x} :=
        measure_mono fun x hx ↦ mem_ofPred.2 (not_le.1 fun h ↦ hx (hVK h)).le
    _ ≤ (∫⁻ x, V x ∂μ) / R :=
        meas_ge_le_lintegral_div (hV μ hμ) (by simpa using hR0.ne') ENNReal.coe_ne_top
    _ ≤ C / R := by gcongr; exact h μ hμ
    _ ≤ δ := hR

/-- **A tight finite measure has a finite exponential moment of a coercive function.** The function
is lower semicontinuous with compact sublevel sets, and it may take the value `∞`. -/
theorem MeasureTheory.IsTightMeasureSet.exists_lintegral_exp_ne_top [R1Space X]
    {μ : Measure X} [IsFiniteMeasure μ] (h : IsTightMeasureSet {μ}) :
    ∃ V : X → ℝ≥0∞, LowerSemicontinuous V ∧ (∀ r : ℝ≥0, IsCompact {x | V x ≤ r}) ∧
      ∫⁻ x, EReal.exp (V x) ∂μ ≠ ∞ := by
  -- Choose closed compact sets `K m` with `μ (K m)ᶜ ≤ δ m / e ^ m` and `∑ δ m < ∞`, and let `V x`
  -- be the supremum of the `m` with `x ∉ K m`. Then `exp V ≤ 1 + ∑ m, e ^ m * 1_{T m}`, where `T m`
  -- is a measurable set that contains `(K m)ᶜ` and has the same measure.
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  let e (m : ℕ) : ℝ≥0∞ := EReal.exp ((m : ℝ≥0∞) : EReal)
  have he (m : ℕ) : e m ≠ ∞ := by simp [e]
  have hK (m : ℕ) : ∃ K, IsCompact K ∧ IsClosed K ∧ μ Kᶜ ≤ δ m / e m := by
    obtain ⟨K, hK, hμK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h _
      (ENNReal.div_pos (ENNReal.coe_ne_zero.2 (hδ m).ne') (he m))
    exact ⟨closure K, hK.closure, isClosed_closure,
      (measure_mono (compl_subset_compl.2 subset_closure)).trans (hμK μ rfl)⟩
  choose K hK hKc hμK using hK
  let V (x : X) : ℝ≥0∞ := ⨆ m : ℕ, (K m)ᶜ.indicator (fun _ ↦ (m : ℝ≥0∞)) x
  let T (m : ℕ) : Set X := toMeasurable μ (K m)ᶜ
  let W (x : X) : ℝ≥0∞ := 1 + ∑' m, (T m).indicator (fun _ ↦ e m) x
  have hV : LowerSemicontinuous V :=
    lowerSemicontinuous_iSup fun m ↦ (hKc m).isOpen_compl.lowerSemicontinuous_indicator zero_le
  have hVW (x : X) : EReal.exp (V x) ≤ W x := by
    have h0 : (0 : EReal) ≤ ENNReal.log (W x) := by
      rw [← EReal.exp_le_exp_iff, ENNReal.exp_log, EReal.exp_zero]
      exact le_self_add
    rw [← ENNReal.exp_log (W x), EReal.exp_le_exp_iff, ← EReal.coe_toENNReal h0,
      EReal.coe_ennreal_le_coe_ennreal_iff]
    refine iSup_le fun m ↦ ?_
    by_cases hm : x ∈ (K m)ᶜ
    · refine EReal.coe_ennreal_le_coe_ennreal_iff.1 (EReal.exp_le_exp_iff.1 ?_)
      rw [indicator_of_mem hm, EReal.coe_toENNReal h0, ENNReal.exp_log]
      refine le_trans ?_ le_add_self
      exact (indicator_of_mem (subset_toMeasurable μ _ hm) _).ge.trans
        (le_tsum (fun m ↦ (T m).indicator (fun _ ↦ e m) x) m)
    · rw [indicator_of_notMem hm]
      exact zero_le
  refine ⟨V, hV, fun r ↦ ?_, ne_top_of_le_ne_top ?_ (lintegral_mono hVW)⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt r
    refine (hK m).of_isClosed_subset (hV.isClosed_preimage r) fun x hx ↦ by_contra fun hxm ↦ ?_
    have hle : (m : ℝ≥0∞) ≤ V x := by
      simpa only [indicator_of_mem (mem_compl hxm)] using
        le_iSup (fun m : ℕ ↦ (K m)ᶜ.indicator (fun _ ↦ (m : ℝ≥0∞)) x) m
    exact absurd (hle.trans hx) (not_le.2 (by exact_mod_cast hm))
  · have hT (m : ℕ) : MeasurableSet (T m) := measurableSet_toMeasurable μ _
    rw [lintegral_add_left measurable_const,
      lintegral_tsum fun m ↦ (measurable_const.indicator (hT m)).aemeasurable]
    refine ENNReal.add_ne_top.2 ⟨by simp, ne_top_of_le_ne_top hδsum.ne_top ?_⟩
    refine tsum_le_tsum fun m ↦ ?_
    rw [lintegral_indicator_const (hT m), measure_toMeasurable]
    exact (mul_le_mul_right (hμK m) _).trans ENNReal.mul_div_le
