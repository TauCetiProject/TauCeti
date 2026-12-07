/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Entropy.Finite.Basic

import TauCeti.Analysis.SpecialFunctions.Log.MulLog
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Comparing entropy under finite probability measures

The tangent gap of `u ↦ u * log u` gives an upper bound for functional entropy at any positive
reference value. Comparing its nonnegative summands then compares entropy under two probability
measures by the largest ratio of their singleton masses.

This is the entropy comparison in Aldous and Fill, *Reversible Markov Chains and Random Walks
on Graphs*, Chapter 8, Lemma 8.38. It supplies the change of reference measure needed to compare
logarithmic Sobolev constants.
-/

public section

open MeasureTheory

namespace MeasureTheory.Measure

variable {S : Type*} [Finite S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Entropy is bounded by the integral of the tangent gap at any positive reference value,
provided the mean of the test function is nonnegative. -/
theorem entropy_le_integral_mul_log_tangent_gap (μ : Measure S) [IsProbabilityMeasure μ]
    {g : S → ℝ} (hg : 0 ≤ ∫ x, g x ∂μ) {t : ℝ} (ht : 0 < t) :
    μ.entropy g ≤ ∫ x, g x * Real.log (g x) - (Real.log t + 1) * g x + t ∂μ := by
  have h := Real.mul_log_sub_mul_log_ge ht hg
  rw [entropy_def, integral_add
    (f := fun x => g x * Real.log (g x) - (Real.log t + 1) * g x)
    (g := fun _ => t) Integrable.of_finite Integrable.of_finite,
    integral_sub (f := fun x => g x * Real.log (g x))
      (g := fun x => (Real.log t + 1) * g x) Integrable.of_finite Integrable.of_finite,
    integral_const_mul, integral_const]
  simp only [probReal_univ, one_smul]
  nlinarith

/-- Entropy of a nonnegative function under one finite probability measure is at most its
entropy under a probability measure charging every state, multiplied by the largest ratio of
singleton masses. -/
theorem entropy_le_iSup_measureReal_div_mul_entropy (μ ν : Measure S)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hν : ∀ x, ν {x} ≠ 0)
    {g : S → ℝ} (hg : ∀ x, 0 ≤ g x) :
    μ.entropy g ≤ (⨆ x, μ.real {x} / ν.real {x}) * ν.entropy g := by
  let := Fintype.ofFinite S
  let M := ⨆ x, μ.real {x} / ν.real {x}
  let m := ∫ x, g x ∂ν
  have hνpos (x : S) : 0 < ν.real {x} :=
    ENNReal.toReal_pos (hν x) (measure_ne_top _ _)
  have hmass (x : S) : μ.real {x} ≤ M * ν.real {x} :=
    (div_le_iff₀ (hνpos x)).mp
      (le_ciSup (f := fun z => μ.real {z} / ν.real {z}) (Set.finite_range _).bddAbove x)
  by_cases hm : m = 0
  · have hsum : ∑ x, ν.real {x} * g x = 0 := by
      simpa only [m, integral_fintype Integrable.of_finite, smul_eq_mul] using hm
    have hgzero (x : S) : g x = 0 := by
      have hx := (Finset.sum_eq_zero_iff_of_nonneg
        (fun z _ => mul_nonneg measureReal_nonneg (hg z))).mp hsum x (Finset.mem_univ x)
      exact (mul_eq_zero.mp hx).resolve_left (hνpos x).ne'
    have hfun : g = fun _ => 0 := funext hgzero
    simpa only [hfun, entropy_zero, mul_zero] using (le_refl (0 : ℝ))
  · have hmpos : 0 < m := (integral_nonneg hg).lt_of_ne' hm
    have hgap (x : S) : 0 ≤ g x * Real.log (g x) - (Real.log m + 1) * g x + m := by
      have h := Real.mul_log_sub_mul_log_ge hmpos (hg x)
      nlinarith
    have hle :
        (∫ x, g x * Real.log (g x) - (Real.log m + 1) * g x + m ∂μ) ≤
          M * ∫ x, g x * Real.log (g x) - (Real.log m + 1) * g x + m ∂ν := by
      simp only [integral_fintype Integrable.of_finite, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_le_sum fun x _ => by
        simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hmass x) (hgap x)
    have heq : (∫ x, g x * Real.log (g x) - (Real.log m + 1) * g x + m ∂ν) =
        ν.entropy g := by
      rw [entropy_def, integral_add
        (f := fun x => g x * Real.log (g x) - (Real.log m + 1) * g x)
        (g := fun _ => m) Integrable.of_finite Integrable.of_finite,
        integral_sub (f := fun x => g x * Real.log (g x))
          (g := fun x => (Real.log m + 1) * g x) Integrable.of_finite Integrable.of_finite,
        integral_const_mul, integral_const]
      simp only [probReal_univ, one_smul]
      dsimp only [m]
      ring
    exact (μ.entropy_le_integral_mul_log_tangent_gap (integral_nonneg hg) hmpos).trans
      (heq ▸ hle)

end MeasureTheory.Measure
