/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Analysis.MellinTransform.Basic
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# The Mellin transform of the Beta weight

For `0 < Re (s + a)` and `-1 < Re b`, the function `t ↦ t^a (1 - t)^b` on `(0, 1]`, extended by
zero to the rest of `(0, ∞)`, has a convergent Mellin transform at `s`, and

`∫₀^1 t^{s - 1} t^a (1 - t)^b dt = B(s + a, b + 1)`,

where `B = Complex.betaIntegral` is Euler's Beta integral of the first kind (DLMF 5.12.1).

## Main results

* `TauCeti.hasMellin_cpow_mul_one_sub_cpow_Ioc`: the Mellin transform of the Beta weight
  `t^a (1 - t)^b` on `(0, 1]` is `B(s + a, b + 1)`.
* `TauCeti.hasMellin_max_one_sub_pow_div_factorial`: at positive integral order, the normalized
  cutoff has Mellin transform equal to the reciprocal of a rising Pochhammer polynomial.

## References

* NIST Digital Library of Mathematical Functions, equation 5.12.1.
-/

public section

open Set MeasureTheory Complex

namespace TauCeti

/-- **The Mellin transform of the Beta weight.** For `0 < Re (s + a)` and `-1 < Re b`, the
function `t ↦ t^a (1 - t)^b` on `(0, 1]`, extended by zero, has Mellin transform `B(s + a, b + 1)`
at `s`. -/
theorem hasMellin_cpow_mul_one_sub_cpow_Ioc {a b s : ℂ} (hsa : 0 < (s + a).re)
    (hb : -1 < b.re) :
    HasMellin ((Ioc 0 1).indicator fun t : ℝ ↦ (t : ℂ) ^ a * (1 - (t : ℂ)) ^ b) s
      (betaIntegral (s + a) (b + 1)) := by
  have hbeta := betaIntegral_convergent (u := s + a) (v := b + 1) hsa
    (by simp only [add_re, one_re]; linarith)
  rw [add_sub_cancel_right, intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hbeta
  -- the Mellin transform of the indicator of `(1 - t)^b` at `s + a` is the Beta integral
  have h : HasMellin ((Ioc 0 1).indicator fun t : ℝ ↦ (1 - (t : ℂ)) ^ b) (s + a)
      (betaIntegral (s + a) (b + 1)) := by
    simp_rw [HasMellin, mellin, MellinConvergent, ← indicator_smul, smul_eq_mul, IntegrableOn,
      integrable_indicator_iff measurableSet_Ioc, IntegrableOn,
      integral_indicator measurableSet_Ioc, Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self,
      betaIntegral, add_sub_cancel_right, intervalIntegral.integral_of_le zero_le_one]
    exact ⟨hbeta, trivial⟩
  -- multiplying by `t^a` shifts the Mellin variable from `s + a` to `s`, as in `hasMellin_cpow_Ioc`
  simp_rw [HasMellin, ← MellinConvergent.cpow_smul, ← mellin_cpow_smul, ← indicator_smul,
    smul_eq_mul] at h
  exact h

/-- For `1 ≤ j` and `0 < Re s`, the Mellin transform of
`(max (1 - t) 0)^j / j!` is `1 / (s(s + 1) ⋯ (s + j))`. -/
theorem hasMellin_max_one_sub_pow_div_factorial (j : ℕ) (hj : 1 ≤ j) {s : ℂ}
    (hs : 0 < s.re) :
    HasMellin (fun t : ℝ ↦ ((max (1 - t) 0 : ℝ) : ℂ) ^ j / (j.factorial : ℂ)) s
      ((ascPochhammer ℂ (j + 1)).eval s)⁻¹ := by
  have hb : -1 < (j : ℂ).re := by
    simpa only [natCast_re] using neg_one_lt_zero.trans_le (Nat.cast_nonneg (α := ℝ) j)
  have hbeta : HasMellin ((Ioc 0 1).indicator fun t : ℝ ↦ (1 - (t : ℂ)) ^ j) s
      ((j.factorial : ℂ) / (ascPochhammer ℂ (j + 1)).eval s) := by
    rw [ascPochhammer_eval_eq_prod_range, ← betaIntegral_eval_nat_add_one_right hs]
    simpa only [add_zero, cpow_zero, one_mul, cpow_natCast] using
      (hasMellin_cpow_mul_one_sub_cpow_Ioc (a := 0) (b := j) (by rwa [add_zero]) hb)
  have heq : EqOn ((Ioc 0 1).indicator fun t : ℝ ↦ (1 - (t : ℂ)) ^ j)
      (fun t : ℝ ↦ ((max (1 - t) 0 : ℝ) : ℂ) ^ j) (Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := ht
    by_cases h : t ≤ 1
    · simp [ht0, h]
    · simp [h, max_eq_right (sub_nonpos.mpr (le_of_not_ge h)), Nat.one_le_iff_ne_zero.mp hj]
  have h := (hasMellin_congr heq).mp hbeta
  have hfac : (j.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hnorm : (j.factorial : ℂ)⁻¹ •
      mellin (fun t : ℝ ↦ ((max (1 - t) 0 : ℝ) : ℂ) ^ j) s =
      ((ascPochhammer ℂ (j + 1)).eval s)⁻¹ := by
    rw [h.2, smul_eq_mul, ← mul_div_assoc]
    simp only [inv_mul_cancel₀ hfac, one_div]
  simpa only [hnorm, smul_eq_mul, inv_mul_eq_div] using
    hasMellin_const_smul h.1 ((j.factorial : ℂ)⁻¹)

end TauCeti
