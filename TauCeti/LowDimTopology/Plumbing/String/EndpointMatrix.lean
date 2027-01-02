/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.ContinuedFractions.HirzebruchJung

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Swap

/-!
# The endpoint transition matrix of a plumbing string

Travelling a genus-zero plumbing string from the disk chart at its left endpoint to the disk
chart at its right endpoint composes, at each vertex, the Euler transition
`TauCeti.StringPlumbing.eulerMatrix` with the factor swap of a positive plumbing edge. The
accumulated change of basis is `TauCeti.StringPlumbing.endpointMatrix`.

The product is the transpose of the Hirzebruch–Jung matrix of the digit list, read after a factor
swap (`TauCeti.StringPlumbing.endpointMatrix_eq_swap_mul_transpose`), so its arithmetic is the
continued-fraction arithmetic already developed in
`TauCeti.Algebra.ContinuedFractions.HirzebruchJung`: the bottom row of `endpointMatrix` is the
first column of `TauCeti.HirzebruchJung.hjMatrix`, and the ratio of that row is the negative
continued fraction `[[b₁, …, bₗ]]`.

This module is purely the matrix and numerator arithmetic, so that consumers of the endpoint
algebra do not have to import the geometric boundary construction or singular homology.

## Main definitions

* `TauCeti.StringPlumbing.eulerMatrix`, `TauCeti.StringPlumbing.endpointMatrix`,
  `TauCeti.StringPlumbing.reverseEndpointMatrix`: the Euler transition, the accumulated endpoint
  transition, and its inverse.
* `TauCeti.StringPlumbing.lensNumerator`: the numerator of the negative continued fraction, as a
  natural number.

## Main results

* `TauCeti.StringPlumbing.endpointMatrix_eq_swap_mul_transpose`: the comparison with
  `TauCeti.HirzebruchJung.hjMatrix`, from which every entry, determinant, sign and append
  statement below is transferred.
* `TauCeti.StringPlumbing.endpointMatrix_ratio_eq_hjEval`: the bottom row has ratio
  `[[b₁, …, bₗ]]`.
* `TauCeti.StringPlumbing.reverseEndpointMatrix_mul`,
  `TauCeti.StringPlumbing.mul_reverseEndpointMatrix`: the two inverse cancellations.

## Reference

P. Orlik, Seifert Manifolds, Lecture Notes in Mathematics 291, Springer, 1972,
sections 2.1–2.2, pp. 23–27, especially Lemma 1.
-/

public section

open Matrix

namespace TauCeti.StringPlumbing

/-- Euler transition from the first disk chart to the second when the Euler number is `-b`. -/
@[expose] def eulerMatrix (b : ℕ) : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; b, 1]

/-- The defining matrix of the Euler transition. -/
theorem eulerMatrix_eq (b : ℕ) : eulerMatrix b = !![-1, 0; (b : ℤ), 1] := rfl

@[simp] theorem eulerMatrix_zero_zero (b : ℕ) : eulerMatrix b 0 0 = -1 := rfl

@[simp] theorem eulerMatrix_zero_one (b : ℕ) : eulerMatrix b 0 1 = 0 := rfl

@[simp] theorem eulerMatrix_one_zero (b : ℕ) : eulerMatrix b 1 0 = (b : ℤ) := rfl

@[simp] theorem eulerMatrix_one_one (b : ℕ) : eulerMatrix b 1 1 = 1 := rfl

/-- The ordered transition between the two outer disk charts. The empty-list value
serves as a seed for the ordered product. -/
@[expose] def endpointMatrix : List ℕ → Matrix (Fin 2) (Fin 2) ℤ
  | [] => Matrix.swap ℤ (0 : Fin 2) 1
  | b :: bs => endpointMatrix bs * (Matrix.swap ℤ (0 : Fin 2) 1 * eulerMatrix b)

@[simp]
theorem endpointMatrix_nil : endpointMatrix [] = Matrix.swap ℤ (0 : Fin 2) 1 := rfl

/-- The defining recurrence: one more vertex changes Euler chart and then swaps the two
plumbing factors. -/
theorem endpointMatrix_cons (b : ℕ) (bs : List ℕ) :
    endpointMatrix (b :: bs) =
      endpointMatrix bs * (Matrix.swap ℤ (0 : Fin 2) 1 * eulerMatrix b) := rfl

/-- A single vertex contributes its Euler transition, without a plumbing edge. -/
@[simp]
theorem endpointMatrix_singleton (b : ℕ) : endpointMatrix [b] = eulerMatrix b := by
  rw [endpointMatrix_cons, endpointMatrix_nil, ← Matrix.mul_assoc, Matrix.swap_mul_self,
    Matrix.one_mul]

/-- The Euler transition read after the positive factor swap is the transpose of the
Hirzebruch–Jung step matrix. -/
private theorem swap_mul_eulerMatrix (b : ℕ) :
    Matrix.swap ℤ (0 : Fin 2) 1 * eulerMatrix b =
      (HirzebruchJung.hjStepMatrix (b : ℤ) : Matrix (Fin 2) (Fin 2) ℤ)ᵀ := by
  rw [HirzebruchJung.coe_hjStepMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- **The endpoint transition is the Hirzebruch–Jung matrix.** Travelling the string accumulates
the transpose of `TauCeti.HirzebruchJung.hjMatrix`, read after one factor swap. Every entry,
determinant and sign statement about `endpointMatrix` is transferred along this identity. -/
theorem endpointMatrix_eq_swap_mul_transpose (bs : List ℕ) :
    endpointMatrix bs =
      Matrix.swap ℤ (0 : Fin 2) 1 *
        (HirzebruchJung.hjMatrix bs : Matrix (Fin 2) (Fin 2) ℤ)ᵀ := by
  induction bs with
  | nil => simp
  | cons b bs ih =>
    rw [endpointMatrix_cons, ih, Matrix.mul_assoc, swap_mul_eulerMatrix, ← Matrix.transpose_mul,
      ← Matrix.SpecialLinearGroup.coe_mul, ← HirzebruchJung.hjMatrix_cons]

theorem endpointMatrix_zero_zero (bs : List ℕ) :
    endpointMatrix bs 0 0 = HirzebruchJung.hjMatrix bs 0 1 := by
  rw [endpointMatrix_eq_swap_mul_transpose]
  simp

theorem endpointMatrix_zero_one (bs : List ℕ) :
    endpointMatrix bs 0 1 = HirzebruchJung.hjMatrix bs 1 1 := by
  rw [endpointMatrix_eq_swap_mul_transpose]
  simp

/-- The bottom row of the endpoint transition is the first column of the Hirzebruch–Jung
matrix: this entry is its numerator. -/
theorem endpointMatrix_one_zero (bs : List ℕ) :
    endpointMatrix bs 1 0 = HirzebruchJung.hjMatrix bs 0 0 := by
  rw [endpointMatrix_eq_swap_mul_transpose]
  simp

/-- The bottom row of the endpoint transition is the first column of the Hirzebruch–Jung
matrix: this entry is its denominator. -/
theorem endpointMatrix_one_one (bs : List ℕ) :
    endpointMatrix bs 1 1 = HirzebruchJung.hjMatrix bs 1 0 := by
  rw [endpointMatrix_eq_swap_mul_transpose]
  simp

/-- The bottom row records the signed meridian/longitude coefficients in the outer charts. -/
theorem endpointMatrix_cons_bottom (b : ℕ) (bs : List ℕ) :
    (endpointMatrix (b :: bs) 1 0, endpointMatrix (b :: bs) 1 1) =
      (b * endpointMatrix bs 1 0 - endpointMatrix bs 1 1, endpointMatrix bs 1 0) := by
  simp only [endpointMatrix_one_zero, endpointMatrix_one_one, HirzebruchJung.hjMatrix_cons,
    HirzebruchJung.hjStepMatrix_mul_apply_zero_zero, HirzebruchJung.hjStepMatrix_mul_apply_one_zero]

/-- There is one more Euler sign reversal than factor swap in a nonempty string. -/
@[simp]
theorem det_endpointMatrix (bs : List ℕ) : (endpointMatrix bs).det = -1 := by
  rw [endpointMatrix_eq_swap_mul_transpose, Matrix.det_mul, Matrix.det_transpose,
    Matrix.SpecialLinearGroup.det_coe, mul_one]
  rw [show Matrix.swap ℤ (0 : Fin 2) 1 = !![0, 1; 1, 0] by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.swap]]
  rw [Matrix.det_fin_two_of]
  ring

/-- For digits at least two the lower row is ordered and has nonnegative second entry.
The empty seed has lower row `(1, 0)`. -/
theorem endpointMatrix_bottom_nonneg_lt {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) :
    0 ≤ endpointMatrix bs 1 1 ∧ endpointMatrix bs 1 1 < endpointMatrix bs 1 0 := by
  rw [endpointMatrix_one_zero, endpointMatrix_one_one]
  cases bs with
  | nil => simp
  | cons b bs =>
    obtain ⟨h10, h00, -, -, -, -⟩ := HirzebruchJung.hjMatrix_entries (by simp) h
    exact ⟨h10.le, h00⟩

/-- A nonempty string with digits at least two has positive denominator. -/
theorem endpointMatrix_bottom_right_pos {bs : List ℕ} (hne : bs ≠ [])
    (h : ∀ b ∈ bs, 2 ≤ b) : 0 < endpointMatrix bs 1 1 := by
  rw [endpointMatrix_one_one]
  exact (HirzebruchJung.hjMatrix_entries hne h).1

/-- For digits at least two the numerator is positive, including for the empty seed. -/
theorem endpointMatrix_bottom_left_pos {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) :
    0 < endpointMatrix bs 1 0 :=
  (endpointMatrix_bottom_nonneg_lt h).1.trans_lt (endpointMatrix_bottom_nonneg_lt h).2

/-- The determinant supplies the Bézout identity for the native reverse-direction surgery. -/
theorem endpointMatrix_native_bezout (bs : List ℕ) :
    endpointMatrix bs 0 1 * endpointMatrix bs 1 0 +
      endpointMatrix bs 0 0 * (-endpointMatrix bs 1 1) = 1 := by
  have h := det_endpointMatrix bs
  rw [Matrix.det_fin_two] at h
  linear_combination -h

/-- The ratio of the lower row is the negative continued fraction of the digit list.
For the empty algebraic seed the rational ratio is zero. -/
theorem endpointMatrix_ratio_eq_hjEval {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) :
    (endpointMatrix bs 1 0 : ℚ) / (endpointMatrix bs 1 1 : ℚ) =
      HirzebruchJung.hjEval bs := by
  obtain ⟨hq, hpq⟩ := endpointMatrix_bottom_nonneg_lt h
  rw [endpointMatrix_one_one] at hq
  rw [endpointMatrix_one_zero, endpointMatrix_one_one] at hpq
  rw [endpointMatrix_one_zero, endpointMatrix_one_one]
  have hp : (0 : ℤ) ≤ HirzebruchJung.hjMatrix bs 0 0 := hq.trans hpq.le
  have key := HirzebruchJung.hjEval_hjExpansion
    (n := (HirzebruchJung.hjMatrix bs 0 0).natAbs) (r := (HirzebruchJung.hjMatrix bs 1 0).natAbs)
    (by omega)
  rw [HirzebruchJung.hjExpansion_hjMatrix h] at key
  have hpn : (((HirzebruchJung.hjMatrix bs 0 0).natAbs : ℕ) : ℚ) =
      ((HirzebruchJung.hjMatrix bs 0 0 : ℤ) : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ), Int.natAbs_of_nonneg hp]
  have hqn : (((HirzebruchJung.hjMatrix bs 1 0).natAbs : ℕ) : ℚ) =
      ((HirzebruchJung.hjMatrix bs 1 0 : ℤ) : ℚ) := by
    rw [← Int.cast_natCast (R := ℚ), Int.natAbs_of_nonneg hq]
  rw [key, hpn, hqn]

/-- The right-to-left transition in the outer disk charts. The determinant is `-1`, so the
inverse of the endpoint transition is the negative of its adjugate. -/
@[expose] def reverseEndpointMatrix (bs : List ℕ) : Matrix (Fin 2) (Fin 2) ℤ :=
  -(endpointMatrix bs).adjugate

/-- The entries of the right-to-left transition. -/
theorem reverseEndpointMatrix_eq (bs : List ℕ) :
    reverseEndpointMatrix bs =
      !![-endpointMatrix bs 1 1, endpointMatrix bs 0 1;
        endpointMatrix bs 1 0, -endpointMatrix bs 0 0] := by
  rw [reverseEndpointMatrix, Matrix.adjugate_fin_two]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

@[simp] theorem reverseEndpointMatrix_zero_zero (bs : List ℕ) :
    reverseEndpointMatrix bs 0 0 = -endpointMatrix bs 1 1 := by
  rw [reverseEndpointMatrix_eq]; simp

@[simp] theorem reverseEndpointMatrix_zero_one (bs : List ℕ) :
    reverseEndpointMatrix bs 0 1 = endpointMatrix bs 0 1 := by
  rw [reverseEndpointMatrix_eq]; simp

@[simp] theorem reverseEndpointMatrix_one_zero (bs : List ℕ) :
    reverseEndpointMatrix bs 1 0 = endpointMatrix bs 1 0 := by
  rw [reverseEndpointMatrix_eq]; simp

@[simp] theorem reverseEndpointMatrix_one_one (bs : List ℕ) :
    reverseEndpointMatrix bs 1 1 = -endpointMatrix bs 0 0 := by
  rw [reverseEndpointMatrix_eq]; simp

/-- Reversing the outer transition and traversing it again gives the identity. -/
@[simp]
theorem reverseEndpointMatrix_mul (bs : List ℕ) :
    reverseEndpointMatrix bs * endpointMatrix bs = 1 := by
  rw [reverseEndpointMatrix, neg_mul, Matrix.adjugate_mul, det_endpointMatrix]
  simp

/-- Traversing the outer transition and reversing it gives the identity. -/
@[simp]
theorem mul_reverseEndpointMatrix (bs : List ℕ) :
    endpointMatrix bs * reverseEndpointMatrix bs = 1 := by
  rw [reverseEndpointMatrix, mul_neg, Matrix.mul_adjugate, det_endpointMatrix]
  simp

/-- Concatenating two strings composes their endpoint transitions, with one factor swap for the
plumbing edge joining them. -/
theorem endpointMatrix_append (xs ys : List ℕ) :
    endpointMatrix (xs ++ ys) =
      endpointMatrix ys * (Matrix.swap ℤ (0 : Fin 2) 1 * endpointMatrix xs) := by
  simp only [endpointMatrix_eq_swap_mul_transpose, HirzebruchJung.hjMatrix_append,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Matrix.swap ℤ (0 : Fin 2) 1) (Matrix.swap ℤ (0 : Fin 2) 1),
    Matrix.swap_mul_self, Matrix.one_mul]

/-- In the two-vertex chain the lower row is `(b₁ b₂ - 1, b₂)`. -/
theorem endpointMatrix_pair_bottom (b₁ b₂ : ℕ) :
    (endpointMatrix [b₁, b₂] 1 0, endpointMatrix [b₁, b₂] 1 1) =
      ((b₁ : ℤ) * b₂ - 1, (b₂ : ℤ)) := by
  rw [endpointMatrix_cons_bottom, endpointMatrix_singleton]
  simp

/-- The numerator of the negative continued fraction of the digit list, as a natural number.
This is `Int.toNat` of the lower-left entry of `endpointMatrix`, so it is truncated to `0`
whenever that entry is negative; `TauCeti.StringPlumbing.lensNumerator_pos` gives a sufficient
condition for the truncation not to occur. -/
@[expose] def lensNumerator (bs : List ℕ) : ℕ := (endpointMatrix bs 1 0).toNat

/-- The defining equation of the numerator. -/
theorem lensNumerator_eq (bs : List ℕ) : lensNumerator bs = (endpointMatrix bs 1 0).toNat := rfl

/-- The numerator is positive, hence untruncated, as soon as every digit is at least two.
The hypothesis is sufficient, not necessary; the empty list also has numerator `1`. -/
theorem lensNumerator_pos {bs : List ℕ} (h : ∀ b ∈ bs, 2 ≤ b) : 0 < lensNumerator bs := by
  have hp := endpointMatrix_bottom_left_pos h
  rw [lensNumerator]
  omega

/-- When the numerator is untruncated it is the lower-left entry of `endpointMatrix`. -/
theorem coe_lensNumerator {bs : List ℕ} (h : 0 < lensNumerator bs) :
    (lensNumerator bs : ℤ) = endpointMatrix bs 1 0 := by
  rw [lensNumerator] at h ⊢
  exact Int.toNat_of_nonneg (by omega)

/-- Two vertices have numerator `b₁ b₂ − 1`; the matching denominator is `b₂`, by
`TauCeti.StringPlumbing.endpointMatrix_pair_bottom`. -/
@[simp]
theorem lensNumerator_pair (b₁ b₂ : ℕ) :
    lensNumerator [b₁, b₂] = b₁ * b₂ - 1 := by
  have hp := congrArg Prod.fst (endpointMatrix_pair_bottom b₁ b₂)
  simp only at hp
  rw [lensNumerator, hp]
  omega

end TauCeti.StringPlumbing
