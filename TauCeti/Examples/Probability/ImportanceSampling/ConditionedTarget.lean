/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Conditioned
public import TauCeti.Probability.ImportanceSampling.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.HasLaw

/-!
# Exact importance-sampling failure probability at the KL sample scale

For a target obtained by conditioning the proposal, the estimate of unit target mass is the
number of hits divided by its expectation. The probability of a zero estimate and its variance
can both be expressed exactly in terms of the target-to-proposal relative entropy.
-/

public section

open MeasureTheory Measure ProbabilityTheory InformationTheory Finset Filter
open scoped ENNReal

namespace TauCeti
variable {α Ω : Type*} [MeasurableSpace α] [MeasurableSpace Ω]
  {q : Measure α} [IsProbabilityMeasure q] {s : Set α}

variable {P : Measure Ω} {X : ℕ → Ω → α}

open Classical in
/-- On each finite sample the estimate of the target mass is the event hit count divided by
the expected number of hits. The identity requires only the marginal laws. -/
theorem ae_isEstimator_one_cond (hs : MeasurableSet s)
    (hX : ∀ i, HasLaw (X i) q P) (n : ℕ) :
    ∀ᵐ ω ∂P, isEstimator (cond q s) q (fun _ ↦ 1) X n ω =
      ((range n).filter (fun i ↦ X i ω ∈ s)).card / ((n : ℝ) * q.real s) := by
  classical
  have hall (i : ℕ) : ∀ᵐ ω ∂P, isWeight (cond q s) q (X i ω) =
      s.indicator (fun _ ↦ (q.real s)⁻¹) (X i ω) := by
    apply ae_of_ae_map (p := fun x ↦
      isWeight (cond q s) q x = s.indicator (fun _ ↦ (q.real s)⁻¹) x) (hX i).aemeasurable
    rw [(hX i).map_eq]
    filter_upwards [toReal_rnDeriv_cond (q := q) hs] with x hx
    simpa only [isWeight_def] using hx
  filter_upwards [ae_all_iff.2 hall] with ω hω
  rw [isEstimator_def]
  simp only [one_mul, hω, Set.indicator_apply, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, div_eq_mul_inv, mul_inv_rev]
  ring

/-- With independent miss events the chance of reporting target mass zero is exactly
the chance all draws miss the conditioning event. -/
theorem measure_isEstimator_one_cond_eq_zero (hs : MeasurableSet s)
    (hX : ∀ i, HasLaw (X i) q P) (hind : iIndepSet (fun i ↦ X i ⁻¹' sᶜ) P) (n : ℕ) :
    P {ω | isEstimator (cond q s) q (fun _ ↦ 1) X n ω = 0} = (q sᶜ) ^ n := by
  classical
  by_cases h : q s = 0
  · have hq : q sᶜ = 1 := by rw [measure_compl hs (measure_ne_top _ _), measure_univ, h, tsub_zero]
    have : IsProbabilityMeasure P := (hX 0).isProbabilityMeasure_iff.mpr inferInstance
    have hz : ∀ᵐ ω ∂P, isEstimator (cond q s) q (fun _ ↦ 1) X n ω = 0 := by
      filter_upwards [ae_isEstimator_one_cond hs hX n] with ω hw
      simp [hw, measureReal_def, h]
    rw [measure_congr (s := {ω | _}) (t := Set.univ) (hz.mono fun _ hx ↦ by simp [hx]),
      measure_univ, hq, one_pow]
  have he : {ω | isEstimator (cond q s) q (fun _ ↦ 1) X n ω = 0} =ᵐ[P]
      ⋂ i ∈ range n, X i ⁻¹' sᶜ := by
    filter_upwards [ae_isEstimator_one_cond hs hX n] with ω hw
    simp only [hw, Set.mem_iInter, Set.mem_preimage, Set.mem_compl_iff]
    by_cases hn : n = 0
    · simp [hn]
    · have hq : q.real s ≠ 0 := (ENNReal.toReal_pos h (measure_ne_top _ _)).ne'
      simp [hn, hq, Finset.filter_eq_empty_iff]
  rw [measure_congr he, hind.meas_biInter (range n)]
  have he' (i : ℕ) : P (X i ⁻¹' sᶜ) = q sᶜ := by
    rw [← (hX i).map_eq, Measure.map_apply_of_aemeasurable (hX i).aemeasurable hs.compl]
  simp only [he', Finset.prod_const, Finset.card_range]

/-- Exact failure probability in terms of the KL divergence for the conditioned-target family.
The experiment includes zero samples. -/
theorem measureReal_isEstimator_one_cond_eq_zero (hs : MeasurableSet s) (h : q s ≠ 0)
    (hX : ∀ i, HasLaw (X i) q P) (hind : iIndepSet (fun i ↦ X i ⁻¹' sᶜ) P) (n : ℕ) :
    P.real {ω | isEstimator (cond q s) q (fun _ ↦ 1) X n ω = 0} =
      (1 - (Real.exp (klDiv (cond q s) q).toReal)⁻¹) ^ n := by
  rw [measureReal_def, measure_isEstimator_one_cond_eq_zero hs hX hind,
    ENNReal.toReal_pow, exp_toReal_klDiv_cond hs h, inv_inv]
  change (q.real sᶜ) ^ n = _
  rw [measureReal_compl hs, show q.real Set.univ = 1 by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]]

/-- For pairwise independent draws, the exact variance is the exponential of the
target-to-proposal KL divergence minus one, divided by the number of draws. -/
theorem variance_isEstimator_one_cond (hs : MeasurableSet s) (h : q s ≠ 0)
    (hX : ∀ i, HasLaw (X i) q P) (hind : Pairwise fun i j ↦ X i ⟂ᵢ[P] X j) (n : ℕ) :
    variance (isEstimator (cond q s) q (fun _ ↦ 1) X n) P =
      (Real.exp (klDiv (cond q s) q).toReal - 1) / n := by
  have : IsProbabilityMeasure (cond q s) := cond_isProbabilityMeasure h
  have hu : isWeight (cond q s) q =ᵐ[q] s.indicator (fun _ ↦ (q.real s)⁻¹) :=
    by simpa only [Filter.EventuallyEq, isWeight_def] using toReal_rnDeriv_cond (q := q) hs
  have hm : MemLp (fun x ↦ 1 * isWeight (cond q s) q x) 2 q := by
    simpa only [one_mul] using
      (((memLp_const (p := 2) ((q.real s)⁻¹)).indicator hs.nullMeasurableSet).ae_eq hu.symm)
  have he : (fun x ↦ (1 : ℝ) ^ 2 * isWeight (cond q s) q x) =ᵐ[cond q s]
      fun _ ↦ (q.real s)⁻¹ := by
    filter_upwards [cond_absolutelyContinuous.ae_le hu, ae_cond_mem hs] with x hx hxs
    simp [hx, hxs]
  rw [variance_isEstimator hX hind aestronglyMeasurable_const
    ((withDensity_absolutelyContinuous _ _).trans cond_absolutelyContinuous) hm,
    integral_congr_ae he, exp_toReal_klDiv_cond hs h]
  simp [measureReal_def]

end TauCeti
