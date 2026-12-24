/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.MeasureTheory.Integral.Lebesgue.Pi

/-!
# The cycle lemma for product measures

Let `x 0, …, x (n - 1)` be the coordinates of a product of `n` copies of a measure `ν` on `ℕ`. By
the cycle lemma `List.card_filter_isForestCode_rotate`, if `x 0 + ⋯ + x (n - 1) + r = n`, then
exactly `r` of the `n` rotations of the word `x 0, …, x (n - 1)` code a forest of `r` plane trees;
otherwise none does. The product measure is invariant under rotations, so averaging over them
compares the integrals of a function of the word over these two events, provided that the function
is invariant under rotations of the words with `x 0 + ⋯ + x (n - 1) + r = n`.

## Main statements

* `MeasureTheory.Measure.natCast_mul_setLIntegral_pi_isForestCode`: `n` times the integral over the
  words that code a forest of `r` trees is `r` times the integral over the words with
  `x 0 + ⋯ + x (n - 1) + r = n`.

## References

* J. Pitman, *Combinatorial stochastic processes*, Lecture Notes in Math. 1875, Springer (2006),
  §6.1, Lemma 6.1, p. 123.
-/

public section

open scoped ENNReal

namespace MeasureTheory.Measure

/-- **The cycle lemma for product measures.** Let `x 0, …, x (n - 1)` be the coordinates of a
product of `n` copies of `ν`, and let `G` be a function of words that is invariant under rotations
of the words of length `n` whose sum plus `r` is `n`. Then `n` times the integral of `G` over the
words that code a forest of `r` trees is `r` times its integral over the words with
`x 0 + ⋯ + x (n - 1) + r = n`: on the latter event, exactly `r` of the `n` rotations of the word
code such a forest. For `n = 0` both sides vanish. -/
theorem natCast_mul_setLIntegral_pi_isForestCode (ν : Measure ℕ) (r n : ℕ) {G : List ℕ → ℝ≥0∞}
    (hG : ∀ w, w.length = n → w.sum + r = n → ∀ i, G (w.rotate i) = G w) :
    (n : ℝ≥0∞) * ∫⁻ x in {x : Fin n → ℕ | (List.ofFn x).IsForestCode r}, G (List.ofFn x)
        ∂Measure.pi (fun _ ↦ ν) =
      r * ∫⁻ x in {x : Fin n → ℕ | ∑ i, x i + r = n}, G (List.ofFn x) ∂Measure.pi fun _ ↦ ν := by
  -- The integral does not change when the word is rotated.
  have hrot (i : ℕ) : ∫⁻ x in {x : Fin n → ℕ | (List.ofFn x).IsForestCode r}, G (List.ofFn x)
        ∂Measure.pi (fun _ ↦ ν) =
      ∫⁻ x, (if ((List.ofFn x).rotate i).IsForestCode r then 1 else 0) * G (List.ofFn x)
        ∂Measure.pi fun _ : Fin n ↦ ν := by
    have h := lintegral_pi_ofFn_rotate ν n i fun w ↦ (if w.IsForestCode r then 1 else 0) * G w
    rw [← lintegral_indicator .of_discrete]
    refine Eq.trans (lintegral_congr fun x ↦ by simp [Set.indicator_apply]) (h.symm.trans ?_)
    refine lintegral_congr fun x ↦ ?_
    split_ifs with hx
    · have hsum := hx.sum_add_eq_length
      rw [List.sum_rotate, List.length_rotate, List.length_ofFn] at hsum
      rw [hG _ List.length_ofFn hsum]
    · simp only [zero_mul]
  have hcount (x : Fin n → ℕ) :
      ∑ i ∈ Finset.range n, (if ((List.ofFn x).rotate i).IsForestCode r then (1 : ℝ≥0∞) else 0) =
        if ∑ i, x i + r = n then (r : ℝ≥0∞) else 0 := by
    split_ifs with hx
    · have h := List.card_filter_isForestCode_rotate (w := List.ofFn x) (r := r)
        (by simpa [List.sum_ofFn] using hx)
      rw [List.length_ofFn] at h
      rw [Finset.sum_boole, h]
    · refine Finset.sum_eq_zero fun i _ ↦ ite_eq_right fun h ↦ hx ?_
      simpa [List.sum_rotate, List.sum_ofFn] using h.sum_add_eq_length
  calc
    _ = ∑ i ∈ Finset.range n, ∫⁻ x, (if ((List.ofFn x).rotate i).IsForestCode r then 1 else 0) *
        G (List.ofFn x) ∂Measure.pi fun _ : Fin n ↦ ν := by
      rw [Finset.sum_congr rfl fun i _ ↦ (hrot i).symm, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    _ = ∫⁻ x, (if ∑ i, x i + r = n then (r : ℝ≥0∞) else 0) * G (List.ofFn x)
        ∂Measure.pi fun _ : Fin n ↦ ν := by
      rw [← lintegral_finsetSum _ fun _ _ ↦ .of_discrete]
      simp only [← Finset.sum_mul, hcount]
    _ = _ := by
      rw [← lintegral_const_mul _ .of_discrete, ← lintegral_indicator .of_discrete]
      exact lintegral_congr fun x ↦ by simp [Set.indicator_apply]

end MeasureTheory.Measure
