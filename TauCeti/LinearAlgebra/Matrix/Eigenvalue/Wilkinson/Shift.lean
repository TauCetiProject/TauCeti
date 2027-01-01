/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Wilkinson's shift

The QR algorithm for a symmetric tridiagonal matrix is accelerated by shifting each iterate by an
approximation of an eigenvalue. Wilkinson's shift is the eigenvalue of the trailing `2 × 2` block
`[[a, b], [b, c]]` nearest to the last diagonal entry `c`, and the smaller eigenvalue if both are
equally near. With `δ = (a - c) / 2` and `sgn 0 = 1` it is
`c - sgn(δ) b² / (|δ| + √(δ² + b²))`, read as `c` when `δ = b = 0`. The other eigenvalue is
`a + c` minus the shift. A Hermitian block `[[a, b], [star b, c]]` has the eigenvalues of the real
block with `‖b‖` in place of `b`.

## Main definitions

* `TauCeti.wilkinsonShift a b c`: Wilkinson's shift for the block `[[a, b], [b, c]]`.

## Main results

* `TauCeti.wilkinsonShift_eq`: the shift as a root of the characteristic equation in closed form,
  `(a + c) / 2 ∓ √(δ² + b²)`.
* `TauCeti.wilkinsonShift_spec`: the shift solves the characteristic equation
  `(x - a) (x - c) = b²`, is no farther from `c` than the other root, and is the smaller root in
  case of a tie.
* `TauCeti.abs_sub_wilkinsonShift_le`: the shift differs from `c` by at most `|b|`.
* `TauCeti.charpoly_eq_wilkinsonShift`, `TauCeti.spectrum_eq_wilkinsonShift`: the characteristic
  polynomial and the spectrum of a Hermitian `2 × 2` matrix in terms of the shift.
* `TauCeti.eq_wilkinsonShift_iff`: the shift is the unique eigenvalue of `[[a, b], [b, c]]` nearest
  to `c`, with ties broken in favour of the smaller eigenvalue.

## References

* B. N. Parlett, *The Symmetric Eigenvalue Problem*, SIAM Classics in Applied Mathematics, 1998,
  §8.9, p. 163 (for the QL algorithm, which uses the leading block).
* J. Stoer, R. Bulirsch, *Introduction to Numerical Analysis*, 3rd ed., Springer, 2002,
  (6.6.5.7b), p. 430.
-/

public section

open Matrix Polynomial

namespace TauCeti

/-- **Wilkinson's shift** for the symmetric block `[[a, b], [b, c]]`:
`c - sgn(δ) b² / (|δ| + √(δ² + b²))` with `δ = (a - c) / 2` and `sgn 0 = 1`. For `a = c` and
`b = 0` the quotient is `0 / 0 = 0` and the value is `c`. -/
noncomputable def wilkinsonShift (a b c : ℝ) : ℝ :=
  c - (if 0 ≤ (a - c) / 2 then 1 else -1) * b ^ 2 /
    (|(a - c) / 2| + √(((a - c) / 2) ^ 2 + b ^ 2))

variable (a b c : ℝ)

/-- Unfolding `wilkinsonShift`. -/
theorem wilkinsonShift_def :
    wilkinsonShift a b c = c - (if 0 ≤ (a - c) / 2 then 1 else -1) * b ^ 2 /
      (|(a - c) / 2| + √(((a - c) / 2) ^ 2 + b ^ 2)) := by
  rw [wilkinsonShift]

/-- For a diagonal block the shift is the last diagonal entry. -/
@[simp]
theorem wilkinsonShift_zero : wilkinsonShift a 0 c = c := by simp [wilkinsonShift_def]

/-- The shift does not depend on the sign of the off-diagonal entry. -/
@[simp]
theorem wilkinsonShift_neg : wilkinsonShift a (-b) c = wilkinsonShift a b c := by
  simp [wilkinsonShift_def]

/-- The shift depends on the off-diagonal entry only through its absolute value. -/
@[simp]
theorem wilkinsonShift_abs : wilkinsonShift a |b| c = wilkinsonShift a b c := by
  simp [wilkinsonShift_def]

/-- The shift in closed form: with `r = √(((a - c) / 2)² + b²)`, it is `(a + c) / 2 - r` for `c ≤ a`
and `(a + c) / 2 + r` for `a < c`. -/
theorem wilkinsonShift_eq :
    wilkinsonShift a b c =
      (a + c) / 2 - (if c ≤ a then 1 else -1) * √(((a - c) / 2) ^ 2 + b ^ 2) := by
  set δ := (a - c) / 2 with hδ
  have hr : √(δ ^ 2 + b ^ 2) ^ 2 = δ ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  -- Remove the quotient: `b² = (r - |δ|) (r + |δ|)`.
  have hq : b ^ 2 / (|δ| + √(δ ^ 2 + b ^ 2)) = √(δ ^ 2 + b ^ 2) - |δ| := by
    rcases (add_nonneg (abs_nonneg δ) (Real.sqrt_nonneg _)).eq_or_lt with h0 | h0
    · rw [← h0, div_zero]
      linarith [abs_nonneg δ, Real.sqrt_nonneg (δ ^ 2 + b ^ 2)]
    · rw [div_eq_iff h0.ne']
      linear_combination -hr + sq_abs δ
  have hs : 0 ≤ δ ↔ c ≤ a := by rw [hδ, le_div_iff₀ two_pos, zero_mul, sub_nonneg]
  rw [wilkinsonShift_def, ← hδ, mul_div_assoc, hq]
  simp only [hs]
  split_ifs with h
  · rw [abs_of_nonneg (hs.2 h), hδ]
    ring
  · rw [abs_of_neg (not_le.1 (mt hs.1 h)), hδ]
    ring

/-- **Characterization of Wilkinson's shift by the characteristic equation.** The shift `w` is a
root of `(x - a) (x - c) = b²`, no farther from `c` than the other root `a + c - w`, and the
smaller of the two roots when they are equally far from `c`. -/
theorem wilkinsonShift_spec :
    (wilkinsonShift a b c - a) * (wilkinsonShift a b c - c) = b ^ 2 ∧
      |c - wilkinsonShift a b c| ≤ |c - (a + c - wilkinsonShift a b c)| ∧
      (|c - wilkinsonShift a b c| = |c - (a + c - wilkinsonShift a b c)| →
        wilkinsonShift a b c ≤ a + c - wilkinsonShift a b c) := by
  have hr : √(((a - c) / 2) ^ 2 + b ^ 2) ^ 2 = ((a - c) / 2) ^ 2 + b ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hr0 := Real.sqrt_nonneg (((a - c) / 2) ^ 2 + b ^ 2)
  rw [wilkinsonShift_eq]
  split_ifs with h
  · refine ⟨by linear_combination hr, sq_le_sq.1 (by nlinarith), fun _ ↦ by linarith⟩
  · refine ⟨by linear_combination hr, sq_le_sq.1 (by nlinarith), fun he ↦ ?_⟩
    have := (sq_eq_sq_iff_abs_eq_abs _ _).2 he
    nlinarith

/-- Wilkinson's shift differs from the last diagonal entry `c` by at most the absolute
value of the off-diagonal entry. -/
theorem abs_sub_wilkinsonShift_le : |c - wilkinsonShift a b c| ≤ |b| := by
  obtain ⟨hroot, hle, -⟩ := wilkinsonShift_spec a b c
  rw [show c - (a + c - wilkinsonShift a b c) = wilkinsonShift a b c - a by ring] at hle
  refine sq_le_sq.1 ?_
  calc (c - wilkinsonShift a b c) ^ 2
      = |c - wilkinsonShift a b c| * |c - wilkinsonShift a b c| := by rw [abs_mul_abs_self, sq]
    _ ≤ |wilkinsonShift a b c - a| * |c - wilkinsonShift a b c| := by gcongr
    _ = b ^ 2 := by rw [abs_sub_comm c, ← abs_mul, hroot, abs_sq]

section Hermitian

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The eigenvalues of the Hermitian matrix `[[a, b], [star b, c]]` are Wilkinson's shift
`w = wilkinsonShift a ‖b‖ c` and `a + c - w`: the factorization of the characteristic
polynomial. -/
theorem charpoly_eq_wilkinsonShift (a : ℝ) (b : 𝕜) (c : ℝ) :
    (!![(a : 𝕜), b; star b, (c : 𝕜)]).charpoly =
      (X - C (wilkinsonShift a ‖b‖ c : 𝕜)) *
        (X - C ((a + c - wilkinsonShift a ‖b‖ c : ℝ) : 𝕜)) := by
  set w := wilkinsonShift a ‖b‖ c
  have hw : (w - a) * (w - c) = ‖b‖ ^ 2 := (wilkinsonShift_spec a ‖b‖ c).1
  have hdet : (a : 𝕜) * c - b * star b = w * ((a + c - w : ℝ) : 𝕜) := by
    rw [RCLike.star_def, RCLike.mul_conj, ← RCLike.ofReal_pow, ← hw]
    push_cast
    ring
  rw [charpoly_fin_two, trace_fin_two_of, det_fin_two_of, hdet]
  push_cast
  simp only [map_add, map_sub, map_mul]
  ring

/-- The spectrum of the Hermitian matrix `[[a, b], [star b, c]]` consists of Wilkinson's shift
`w = wilkinsonShift a ‖b‖ c` and of `a + c - w`. -/
theorem spectrum_eq_wilkinsonShift (a : ℝ) (b : 𝕜) (c : ℝ) :
    spectrum 𝕜 !![(a : 𝕜), b; star b, (c : 𝕜)] =
      {(wilkinsonShift a ‖b‖ c : 𝕜), ((a + c - wilkinsonShift a ‖b‖ c : ℝ) : 𝕜)} := by
  ext x
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_eq_wilkinsonShift, root_mul, root_X_sub_C,
    root_X_sub_C, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact or_congr eq_comm eq_comm

end Hermitian

/-- **Characterization of Wilkinson's shift.** The shift is the eigenvalue of `[[a, b], [b, c]]`
nearest to `c`, and the smaller eigenvalue if both are equally near. -/
theorem eq_wilkinsonShift_iff {x : ℝ} :
    x = wilkinsonShift a b c ↔ x ∈ spectrum ℝ !![a, b; b, c] ∧
      ∀ μ ∈ spectrum ℝ !![a, b; b, c], |c - x| ≤ |c - μ| ∧ (|c - x| = |c - μ| → x ≤ μ) := by
  have hs : spectrum ℝ !![a, b; b, c] =
      {wilkinsonShift a b c, a + c - wilkinsonShift a b c} := by
    simpa using spectrum_eq_wilkinsonShift a b c
  obtain ⟨-, hle, htie⟩ := wilkinsonShift_spec a b c
  simp only [hs, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq]
  constructor
  · rintro rfl
    exact ⟨.inl rfl, ⟨le_rfl, fun _ ↦ le_rfl⟩, hle, htie⟩
  · rintro ⟨rfl | rfl, ⟨hle', htie'⟩, -⟩
    · rfl
    · exact le_antisymm (htie' (hle'.antisymm hle)) (htie (hle.antisymm hle'))

end TauCeti
