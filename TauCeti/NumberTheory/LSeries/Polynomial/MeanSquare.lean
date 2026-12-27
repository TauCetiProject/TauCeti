/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.LargeSieve.CosecantForm
import TauCeti.Analysis.Fourier.MeanSquare
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# The mean square of a Dirichlet polynomial

The integrated square of `∑ aₙ n^(-it)` over `[-T, T]` has a diagonal proportional to the
integration length. Its off-diagonal is the difference of two Hilbert forms at the logarithmic
frequencies, with the coefficients rotated at opposite endpoints. Since `log n` is at distance
at least `1 / (n + 1)` from the logarithm of every other positive integer, the weighted Hilbert
inequality bounds the off-diagonal by `3π ∑ (n + 1) |aₙ|²`, uniformly in `T`; in particular by
`6π ∑ n |aₙ|²`. This is the mean value theorem of Montgomery and Vaughan, *Hilbert's inequality*
(1974), Corollary 2.

## Main results

* `TauCeti.LSeries.ofReal_intervalIntegral_norm_sum_mul_natCast_cpow_sq`: the exact expansion of
  the mean square into its diagonal and two Hilbert forms.
* `TauCeti.LSeries.abs_intervalIntegral_norm_sum_mul_natCast_cpow_sq_sub_le`: the mean value
  theorem with error at most `3π ∑ (n + 1) |aₙ|²`.
* `TauCeti.LSeries.abs_intervalIntegral_norm_sum_mul_natCast_cpow_sq_sub_le_six_pi`: the same
  with error at most `6π ∑ n |aₙ|²`.

## References

* H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) **8**
  (1974), 73–82, Corollary 2 and §4.
-/

public section

open Complex Finset
open scoped ComplexConjugate Real

namespace TauCeti.LSeries

/-- The term `n^(-it)` of a Dirichlet polynomial is the exponential at frequency `-log n`. -/
private theorem exp_neg_log_mul_I {n : ℕ} (hn : n ≠ 0) (t : ℝ) :
    exp (↑(-Real.log n) * t * I) = (n : ℂ) ^ (-(t : ℂ) * I) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn), ← ofReal_natCast, ← ofReal_log hn'.le]
  push_cast
  ring_nf

/-- The mean square of a Dirichlet polynomial on `[-T,T]`, written as its diagonal and two
Hilbert forms. The support may be any finite set of positive indices. This is an equality
of complex numbers, with the real integral on the left embedded in `ℂ`. -/
theorem ofReal_intervalIntegral_norm_sum_mul_natCast_cpow_sq (s : Finset ℕ) (h₀ : 0 ∉ s)
    (a : ℕ → ℂ) (T : ℝ) :
    let H (t : ℝ) := ∑ m ∈ s, ∑ n ∈ s.erase m,
      (a m * (m : ℂ) ^ (-(t : ℂ) * I)) * conj (a n * (n : ℂ) ^ (-(t : ℂ) * I)) /
        ((Real.log n : ℂ) - (Real.log m : ℂ))
    ((∫ t in -T..T, ‖∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 : ℝ) : ℂ) =
      (2 * T : ℂ) * (∑ n ∈ s, (‖a n‖ ^ 2 : ℝ) : ℂ) + (H T - H (-T)) / I := by
  intro H
  let ν (n : ℕ) : ℝ := -Real.log n
  have hn (n : ℕ) (hs : n ∈ s) : 0 < (n : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (fun h ↦ h₀ (h ▸ hs)))
  have hinj : Set.InjOn ν s := by
    intro m hm n hns h
    exact_mod_cast Real.log_injOn_pos (hn m hm) (hn n hns) (neg_injective h)
  have hp (n : ℕ) (hs : n ∈ s) (t : ℝ) :
      exp (↑(ν n) * t * I) = (n : ℂ) ^ (-(t : ℂ) * I) :=
    exp_neg_log_mul_I (fun h ↦ h₀ (h ▸ hs)) t
  have hP (t : ℝ) : (∑ n ∈ s, a n * exp (↑(ν n) * t * I)) =
      ∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * I) :=
    sum_congr rfl fun n hn' ↦ by rw [hp n hn']
  have hH (t : ℝ) :
      (∑ m ∈ s, ∑ n ∈ s.erase m, (a m * exp (↑(ν m) * t * I)) *
        conj (a n * exp (↑(ν n) * t * I)) / ((ν m : ℂ) - (ν n : ℂ))) = H t := by
    refine sum_congr rfl fun m hm ↦ sum_congr rfl fun n hn' ↦ ?_
    rw [hp m hm, hp n (mem_of_mem_erase hn')]
    simp [ν, sub_eq_add_neg, add_comm]
  have h := ofReal_intervalIntegral_norm_sum_mul_exp_sq s a ν hinj (-T) T
  dsimp only at h
  rw [hH T, hH (-T)] at h
  simpa only [hP, ofReal_neg, sub_neg_eq_add, ← two_mul] using h

/-- **The mean value theorem for Dirichlet polynomials** of Montgomery and Vaughan. For any
finite set `s` of positive indices and any real `T`, the integrated square of `∑ aₙ n^(-it)` over
`[-T, T]` differs from `2T ∑ |aₙ|²` by at most `3π ∑ (n + 1) |aₙ|²`, a bound independent of `T`.

This is Corollary 2 of H. L. Montgomery and R. C. Vaughan, *Hilbert's inequality*, J. London
Math. Soc. (2) **8** (1974), 73–82, with the spacing `|log m - log n| ≥ 1 / (n + 1)`. -/
theorem abs_intervalIntegral_norm_sum_mul_natCast_cpow_sq_sub_le (s : Finset ℕ) (h₀ : 0 ∉ s)
    (a : ℕ → ℂ) (T : ℝ) :
    |(∫ t in -T..T, ‖∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) -
        2 * T * ∑ n ∈ s, ‖a n‖ ^ 2| ≤
      3 * π * ∑ n ∈ s, ((n : ℝ) + 1) * ‖a n‖ ^ 2 := by
  have hpos (n : ℕ) (hn : n ∈ s) : 0 < n := Nat.pos_of_ne_zero fun h ↦ h₀ (h ▸ hn)
  have h := TauCeti.abs_intervalIntegral_norm_sum_mul_exp_sq_sub_le s a
    (ν := fun n ↦ -Real.log n) (δ := fun n ↦ ((n : ℝ) + 1)⁻¹) (fun n _ ↦ by positivity)
    (fun n hn m hm hnm ↦ by
      simpa only [neg_sub_neg] using
        Real.inv_natCast_add_one_le_abs_log_sub_log (hpos m hm) (hpos n hn) hnm.symm)
    (-T) T
  have hP (t : ℝ) : (∑ n ∈ s, a n * exp (↑(-Real.log n) * t * I)) =
      ∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * I) :=
    sum_congr rfl fun n hn ↦ by rw [exp_neg_log_mul_I (hpos n hn).ne']
  simpa only [hP, sub_neg_eq_add, ← two_mul, div_inv_eq_mul, mul_comm (‖a _‖ ^ 2)] using h

/-- **The mean value theorem for Dirichlet polynomials** in the form
`|∫_{-T}^{T} |∑ aₙ n^(-it)|² dt - 2T ∑ |aₙ|²| ≤ 6π ∑ n |aₙ|²`, for any finite set `s` of positive
indices and any real `T`. It follows from
`TauCeti.LSeries.abs_intervalIntegral_norm_sum_mul_natCast_cpow_sq_sub_le` since `n + 1 ≤ 2n`. -/
theorem abs_intervalIntegral_norm_sum_mul_natCast_cpow_sq_sub_le_six_pi (s : Finset ℕ)
    (h₀ : 0 ∉ s) (a : ℕ → ℂ) (T : ℝ) :
    |(∫ t in -T..T, ‖∑ n ∈ s, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2) -
        2 * T * ∑ n ∈ s, ‖a n‖ ^ 2| ≤
      6 * π * ∑ n ∈ s, (n : ℝ) * ‖a n‖ ^ 2 := by
  have hle : ∑ n ∈ s, ((n : ℝ) + 1) * ‖a n‖ ^ 2 ≤ 2 * ∑ n ∈ s, (n : ℝ) * ‖a n‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun n hn ↦ ?_
    have h₁ : (1 : ℝ) ≤ n := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr fun h ↦ h₀ (h ▸ hn)
    nlinarith [sq_nonneg ‖a n‖]
  refine (abs_intervalIntegral_norm_sum_mul_natCast_cpow_sq_sub_le s h₀ a T).trans ?_
  nlinarith [Real.pi_pos]

end TauCeti.LSeries
