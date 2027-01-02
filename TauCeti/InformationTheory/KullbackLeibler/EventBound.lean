/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.InformationTheory.KullbackLeibler.Bernoulli

/-!
# Lower bounds for the probability of an event from relative entropy

If an event has positive probability under `P` and `klDiv P Q` is finite, then its probability under
`Q` is not smaller than a bound that depends on `klDiv P Q` and on the probability under `P` only:

`exp (-(klDiv P Q + h(P(A))) / P(A)) ≤ Q(A)`,

where `h` is the binary entropy, which is at most `log 2`. For events whose probability under `P`
is near `1` the exponent is near `-klDiv P Q`. This is the form
of the change of measure used for lower bounds in the theory of large deviations.

## Main results

* `TauCeti.neg_mul_log_sub_binEntropy_le_klBin`: `-a log b - h(a) ≤ klBin a b` for
  `a, b ∈ [0, 1]`.
* `MeasureTheory.Measure.exp_neg_klDiv_add_binEntropy_div_le_measureReal`: the bound above.

## References

* The weaker inequality `P(A) (-log Q(A)) - log 2 ≤ klDiv P Q` is proved as
  `measureReal_mul_neg_log_sub_log_two_le_klDiv` in B. Braams, `lean-CKSD`,
  <https://github.com/bjbraams/lean-CKSD>, file `CKSD/Nonparametric/LowerBounds/Testing.lean`.
-/

public section

open InformationTheory TauCeti

/-- The lower bound `-a log b - h(a) ≤ klBin a b` for `a, b ∈ [0, 1]`, where `h` is the binary
entropy. It refines `TauCeti.neg_mul_log_sub_log_two_le_klBin`, since `h(a) ≤ log 2`. -/
theorem TauCeti.neg_mul_log_sub_binEntropy_le_klBin {a b : ℝ} (ha : a ∈ Set.Icc 0 1)
    (hb : b ∈ Set.Icc 0 1) : -(a * Real.log b) - Real.binEntropy a ≤ klBin a b := by
  have h₀ : a * Real.log a ≤ 0 := Real.mul_log_nonpos ha.1 ha.2
  have h₁ : (1 - a) * Real.log (1 - a) ≤ 0 :=
    Real.mul_log_nonpos (sub_nonneg.2 ha.2) (sub_le_self 1 ha.1)
  have hh : Real.binEntropy a = -(a * Real.log a) - (1 - a) * Real.log (1 - a) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog]
    ring
  rcases hb.1.eq_or_lt with rfl | hb₀
  · simp only [klBin_zero_right, Real.log_zero, mul_zero, neg_zero]
    linarith
  rcases hb.2.eq_or_lt with rfl | hb₁
  · simp only [klBin_one_right, Real.log_one, mul_zero, neg_zero]
    linarith
  rw [klBin_eq_neg_binEntropy_sub hb₀.ne' hb₁.ne]
  have : (1 - a) * Real.log (1 - b) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 ha.2)
    (Real.log_nonpos (sub_nonneg.2 hb₁.le) (sub_le_self 1 hb₀.le))
  linarith

namespace MeasureTheory.Measure

/-- **Lower bound for the probability of an event from relative entropy.** For probability measures
`P` and `Q` with `klDiv P Q` finite, every set `A`, not necessarily measurable, with `P A ≠ 0` has
`Q`-probability at least `exp (-(klDiv P Q + h(P(A))) / P(A))`, where `h` is the binary
entropy. -/
theorem exp_neg_klDiv_add_binEntropy_div_le_measureReal {X : Type*} [MeasurableSpace X]
    {P Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (h : klDiv P Q ≠ ⊤)
    {A : Set X} (hA : P A ≠ 0) :
    Real.exp (-((klDiv P Q).toReal + Real.binEntropy (P.real A)) / P.real A) ≤ Q.real A := by
  have ha : 0 < P.real A :=
    measureReal_nonneg.lt_of_ne' ((measureReal_ne_zero_iff (measure_ne_top P A)).2 hA)
  have hb : 0 < Q.real A := measureReal_nonneg.lt_of_ne'
    ((measureReal_ne_zero_iff (measure_ne_top Q A)).2 fun hQ ↦ hA ((klDiv_ne_top_iff.1 h).1 hQ))
  have hkl : klBin (P.real A) (Q.real A) ≤ (klDiv P Q).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal h).1 (ofReal_klBin_le_klDiv P Q A)
  have hbin := neg_mul_log_sub_binEntropy_le_klBin (a := P.real A) (b := Q.real A)
    ⟨ha.le, measureReal_le_one⟩ ⟨hb.le, measureReal_le_one⟩
  rw [← Real.le_log_iff_exp_le hb, div_le_iff₀' ha]
  linarith

end MeasureTheory.Measure
