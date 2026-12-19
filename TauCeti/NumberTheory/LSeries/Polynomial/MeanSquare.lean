/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Fourier.MeanSquare

/-!
# The exact mean-square expansion of a Dirichlet polynomial

The integrated square of `∑ aₙ n^(-it)` has a diagonal proportional to the integration
length. Its off-diagonal is the difference of two Hilbert forms at the logarithmic frequencies,
with the coefficients rotated at opposite endpoints. This is the identity in the mean-square
argument of Montgomery and Vaughan, *Hilbert's inequality* (1974), Corollary 2.
-/

public section

open Complex Finset
open scoped ComplexConjugate

namespace TauCeti.LSeries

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
      exp (↑(ν n) * t * I) = (n : ℂ) ^ (-(t : ℂ) * I) := by
    have hne : (n : ℂ) ≠ 0 := by exact_mod_cast (hn n hs).ne'
    rw [cpow_def_of_ne_zero hne, ← ofReal_natCast, ← ofReal_log (hn n hs).le]
    push_cast [ν]
    congr 1
    ring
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

end TauCeti.LSeries
