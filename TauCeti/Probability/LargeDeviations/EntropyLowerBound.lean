/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.InformationTheory.KullbackLeibler.Basic

import TauCeti.Analysis.SpecialFunctions.Log.ENNRealLog.Basic
import TauCeti.InformationTheory.KullbackLeibler.EventBound

/-!
# The entropy method for large deviation lower bounds

Let `P i` and `Q i` be probability measures on spaces `X i`, indexed along a filter `l`, and let
`ε i ≥ 0` be a bounded inverse speed, for instance one that tends to `0`. If the events `A i`
have probability tending to `1` under `P i`, then their probabilities under `Q i` cannot decay
faster than the relative entropies allow:

`-limsup ε klDiv P Q ≤ liminf ε log Q(A)`.

This is the usual way to a large deviation lower bound: a change of measure from `Q i` to a family
`P i` under which the event is typical, the cost of which is measured by relative entropy alone. No
information on the fluctuations of the logarithmic density `log (dP/dQ)` is needed.

## Main results

* `TauCeti.Probability.neg_le_liminf_coe_mul_log_measure_of_klDiv`: the lower bound.

## References

* The argument is that of the lower bound in Sanov's theorem in B. Braams, `lean-CKMA`,
  <https://github.com/bjbraams/lean-CKMA>, file `CKMA/Probability/LargeDeviations/Sanov.lean`
  (`le_liminf_sanovBlockLaw_of_mem`), stated here for arbitrary families of measures.
-/

public section

open Filter Topology MeasureTheory InformationTheory
open scoped ENNReal NNReal

namespace TauCeti.Probability

/-- The bound for one event, at an inverse speed `e` that may be `0`. -/
private theorem coe_neg_add_binEntropy_div_le_coe_mul_log {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {e : ℝ≥0} {d : ℝ}
    (hkl : (e : ℝ≥0∞) * klDiv P Q < ENNReal.ofReal d) {A : Set X} (hA : P A ≠ 0) :
    ((-(d + e * Real.binEntropy (P.real A)) / P.real A : ℝ) : EReal) ≤
      ((e : ℝ) : EReal) * ENNReal.log (Q A) := by
  have hd : 0 < d := ENNReal.ofReal_pos.1 (zero_le.trans_lt hkl)
  have ha : 0 < P.real A :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top P A)).2 hA)
  rcases eq_or_ne e 0 with rfl | he
  · have : -d / P.real A ≤ 0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hd.le) ha.le
    simpa using this
  have hfin : klDiv P Q ≠ ⊤ := fun htop ↦ by simp [htop, he] at hkl
  have hkl' : e * (klDiv P Q).toReal ≤ d := by
    have h := ENNReal.toReal_lt_of_lt_ofReal hkl
    rw [ENNReal.toReal_mul, ENNReal.coe_toReal] at h
    exact h.le
  have he' : 0 < e := pos_iff_ne_zero.2 he
  have he'' : (0 : ℝ) < e := he'
  set r : ℝ := -(d + e * Real.binEntropy (P.real A)) / P.real A with hr
  have hQ : ENNReal.ofReal (Real.exp (r / e)) ≤ Q A := by
    rw [← ofReal_measureReal (measure_ne_top Q A)]
    refine ENNReal.ofReal_le_ofReal (le_trans (Real.exp_le_exp.2 ?_)
      (Measure.exp_neg_klDiv_add_binEntropy_div_le_measureReal hfin hA))
    rw [hr, div_right_comm, div_le_div_iff_of_pos_right ha, div_le_iff₀ he'']
    linarith
  calc (r : EReal) = ((e : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (Real.exp (r / e))) := by
        simpa using (ENNReal.coe_mul_log_ofReal_exp_div_mul he' r 1).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (ENNReal.log_le_log_iff.2 hQ) (EReal.coe_nonneg.2 he''.le)

/-- **The entropy lower bound for large deviations.** Let the inverse speed `ε` be bounded,
and let `P i` and `Q i` be probability measures with
`limsup ε i * klDiv (P i) (Q i) ≤ c`. If the probabilities of the events `A i` under `P i` tend to
`1`, then `-c ≤ liminf ε i * log (Q i (A i))`. The spaces that carry the measures may vary with
`i`, and the events need not be measurable. -/
theorem neg_le_liminf_coe_mul_log_measure_of_klDiv {ι : Type*} {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {l : Filter ι} {ε : ι → ℝ≥0} (hε : l.IsBoundedUnder (· ≤ ·) ε)
    {P Q : ∀ i, Measure (X i)} [∀ i, IsProbabilityMeasure (P i)]
    [∀ i, IsProbabilityMeasure (Q i)] {A : ∀ i, Set (X i)}
    (hA : Tendsto (fun i ↦ P i (A i)) l (𝓝 1)) {c : ℝ≥0∞}
    (hc : limsup (fun i ↦ (ε i : ℝ≥0∞) * klDiv (P i) (Q i)) l ≤ c) :
    -(c : EReal) ≤ liminf (fun i ↦ ((ε i : ℝ) : EReal) * ENNReal.log (Q i (A i))) l := by
  rcases l.eq_or_neBot with rfl | _
  · simp
  refine EReal.neg_le.1 (EReal.le_of_forall_lt_iff_le.1 fun d hd ↦ ?_)
  have hd0 : 0 < d := EReal.coe_pos.1 ((EReal.coe_ennreal_nonneg c).trans_lt hd)
  have hcd : c < ENNReal.ofReal d := by
    rwa [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal, max_eq_left hd0.le]
  have hA' : Tendsto (fun i ↦ (P i).real (A i)) l (𝓝 1) :=
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hA
  -- The lower bounds for the single events tend to `-d`, since the binary entropies tend to `0`.
  have hh : Tendsto (fun i ↦ Real.binEntropy ((P i).real (A i))) l (𝓝 0) := by
    simpa [Function.comp_def] using (Real.binEntropy_continuous.tendsto 1).comp hA'
  have hεh : Tendsto (fun i ↦ ε i * Real.binEntropy ((P i).real (A i))) l (𝓝 0) := by
    obtain ⟨C, hC⟩ := hε
    refine bdd_le_mul_tendsto_zero' (C : ℝ) ((eventually_map.1 hC).mono fun i hi ↦ ?_) hh
    rw [NNReal.abs_eq]
    exact NNReal.coe_le_coe.2 hi
  have hr : Tendsto (fun i ↦ -(d + ε i * Real.binEntropy ((P i).real (A i))) / (P i).real (A i)) l
      (𝓝 (-d)) := by
    simpa [Pi.div_def] using (hεh.const_add d).neg.div hA' one_ne_zero
  rw [EReal.neg_le, ← EReal.coe_neg,
    ← ((continuous_coe_real_ereal.tendsto _).comp hr).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [eventually_lt_of_limsup_lt (hc.trans_lt hcd), hA.eventually_ne one_ne_zero]
    with i hkl hPA using coe_neg_add_binEntropy_div_le_coe_mul_log hkl hPA

end TauCeti.Probability
