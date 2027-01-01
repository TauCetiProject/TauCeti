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
measurable compact set. By Markov's inequality, a set of measures is tight if the integrals
`∫⁻ x, V x ∂μ` of a coercive function have a common finite bound. The function `V` need not be
measurable.

In the other direction, for every tight set of measures on an `R₁` space there is one lower
semicontinuous function `V` with compact sublevel sets `{V ≤ r}`, for finite `r`, such that
`∫⁻ x, exp (V x) ∂μ ≤ μ univ + 1` for all measures `μ` of the set. If the open sets of the space are
measurable, then so are the sublevel sets, and `V` is coercive.

## Main results

* `TauCeti.isTightMeasureSet_of_lintegral_le`: a finite bound on the integrals of a coercive
  function gives tightness.
* `MeasureTheory.IsTightMeasureSet.exists_lintegral_exp_le`: for a tight set of measures on an `R₁`
  space there is a lower semicontinuous function `V` with compact sublevel sets whose exponential
  has integral at most `μ univ + 1` for every measure `μ` of the set.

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
finite `r` lie in a measurable compact set. If the integrals of `V` against the measures in `S` have
a common finite bound, then `S` is tight. The function `V` need not be measurable. -/
theorem TauCeti.isTightMeasureSet_of_lintegral_le {S : Set (Measure X)} {V : X → ℝ≥0∞} {C : ℝ≥0∞}
    (hK : ∀ r : ℝ≥0, ∃ K, IsCompact K ∧ MeasurableSet K ∧ {x | V x ≤ r} ⊆ K)
    (hC : C ≠ ∞) (h : ∀ μ ∈ S, ∫⁻ x, V x ∂μ ≤ C) : IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.2 fun δ hδ ↦ ?_
  obtain ⟨n, hn, hnδ⟩ := ENNReal.exists_nat_pos_inv_mul_lt hC hδ.ne'
  obtain ⟨K, hK, hKm, hVK⟩ := hK n
  refine ⟨K, hK, fun μ hμ ↦ le_trans ?_ hnδ.le⟩
  rw [← ENNReal.mul_le_iff_le_inv (by simpa using hn.ne') (ENNReal.natCast_ne_top n),
    ← lintegral_indicator_const hKm.compl]
  refine (lintegral_mono fun x ↦ indicator_le (fun x hx ↦ ?_) x).trans (h μ hμ)
  exact (not_le.1 fun hle ↦ hx (hVK (by simpa using hle))).le

/-- **For a tight set of measures on an `R₁` space there is a common function with compact sublevel
sets and bounded exponential moments.** There is a lower semicontinuous function `V` with compact
sublevel sets `{V ≤ r}` for finite `r`, such that the integral of `exp V` is at most `μ univ + 1`
for every measure `μ` of the set. The function may take the value `∞`. If open sets are measurable,
so are the sublevel sets, and `V` satisfies the hypothesis of
`TauCeti.isTightMeasureSet_of_lintegral_le`. -/
theorem MeasureTheory.IsTightMeasureSet.exists_lintegral_exp_le [R1Space X]
    {S : Set (Measure X)} (h : IsTightMeasureSet S) :
    ∃ V : X → ℝ≥0∞, LowerSemicontinuous V ∧ (∀ r : ℝ≥0, IsCompact {x | V x ≤ r}) ∧
      ∀ μ ∈ S, ∫⁻ x, EReal.exp (V x) ∂μ ≤ μ univ + 1 := by
  -- Choose closed compact sets `K m` with `μ (K m)ᶜ ≤ δ m / e ^ m` for `μ ∈ S` and `∑ δ m < 1`, and
  -- let `V x` be the supremum of the `m` with `x ∉ K m`. Then `exp V ≤ 1 + ∑ m, e ^ m * 1_{T m}`,
  -- where `T m` is a measurable set that contains `(K m)ᶜ` and has the same measure `μ`.
  obtain ⟨δ, hδ, hδsum⟩ := ENNReal.exists_pos_sum_of_countable (ε := 1) one_ne_zero ℕ
  let e (m : ℕ) : ℝ≥0∞ := EReal.exp ((m : ℝ≥0∞) : EReal)
  have he (m : ℕ) : e m ≠ ∞ := by simp [e]
  have hK (m : ℕ) : ∃ K, IsCompact K ∧ IsClosed K ∧ ∀ μ ∈ S, μ Kᶜ ≤ δ m / e m := by
    obtain ⟨K, hK, hμK⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 h _
      (ENNReal.div_pos (ENNReal.coe_ne_zero.2 (hδ m).ne') (he m))
    exact ⟨closure K, hK.closure, isClosed_closure, fun μ hμ ↦
      (measure_mono (compl_subset_compl.2 subset_closure)).trans (hμK μ hμ)⟩
  choose K hK hKc hμK using hK
  let V (x : X) : ℝ≥0∞ := ⨆ m : ℕ, (K m)ᶜ.indicator (fun _ ↦ (m : ℝ≥0∞)) x
  have hV : LowerSemicontinuous V :=
    lowerSemicontinuous_iSup fun m ↦ (hKc m).isOpen_compl.lowerSemicontinuous_indicator zero_le
  refine ⟨V, hV, fun r ↦ ?_, fun μ hμ ↦ ?_⟩
  · obtain ⟨m, hm⟩ := exists_nat_gt r
    refine (hK m).of_isClosed_subset (hV.isClosed_preimage r) fun x hx ↦ by_contra fun hxm ↦ ?_
    have hle : (m : ℝ≥0∞) ≤ V x := by
      simpa only [indicator_of_mem (mem_compl hxm)] using
        le_iSup (fun m : ℕ ↦ (K m)ᶜ.indicator (fun _ ↦ (m : ℝ≥0∞)) x) m
    exact absurd (hle.trans hx) (not_le.2 (by exact_mod_cast hm))
  · let T (m : ℕ) : Set X := toMeasurable μ (K m)ᶜ
    let W (x : X) : ℝ≥0∞ := 1 + ∑' m, (T m).indicator (fun _ ↦ e m) x
    have hVW (x : X) : EReal.exp (V x) ≤ W x := by
      have h0 : 0 ≤ ENNReal.log (W x) := ENNReal.zero_le_log_iff.2 le_self_add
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
    have hT (m : ℕ) : MeasurableSet (T m) := measurableSet_toMeasurable μ _
    refine (lintegral_mono hVW).trans ?_
    rw [lintegral_add_left measurable_const, lintegral_one,
      lintegral_tsum fun m ↦ (measurable_const.indicator (hT m)).aemeasurable]
    gcongr
    refine (tsum_le_tsum fun m ↦ ?_).trans hδsum.le
    rw [lintegral_indicator_const (hT m), measure_toMeasurable]
    exact (mul_le_mul_right (hμK m μ hμ) _).trans ENNReal.mul_div_le
