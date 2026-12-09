/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The determinants `det (1 - A ^ n)` of a `2 × 2` matrix of determinant `± 1`

Let `A` be a `2 × 2` matrix with trace `τ` and determinant `δ = ± 1`. Its characteristic
polynomial is `X ^ 2 - τ X + δ`, and a root `z` of modulus one satisfies `z conj z = 1`, so
`z + δ conj z = τ`. For `δ = 1` this says `τ = 2 re z`, and for `δ = -1` it says `τ = 2 i im z`.
Hence no complex eigenvalue of a real `A` has modulus one exactly when `1 + δ < |τ|`: when
`|τ| > 2` for `δ = 1` and when `τ ≠ 0` for `δ = -1`
(`Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two`). For `δ = 1` and `|τ| ≤ 2` the eigenvalues
`τ / 2 ± i √(1 - τ ^ 2 / 4)` lie on the unit circle, and for `δ = -1` and `τ = 0` they are `± 1`.

Over a linearly ordered commutative ring, the weaker condition `τ ≠ 0` and `1 + δ ≤ |τ|` (which
also admits `|τ| = 2` for `δ = 1`) determines the sign of `det (1 - A ^ n)` for every `n`. With `σ`
the sign of `τ`, the traces `sₙ = σⁿ tr (A ^ n)` of the powers of `σ A` satisfy
`s₀ = 2`, `s₁ = |τ|` and `sₙ₊₂ = |τ| sₙ₊₁ - δ sₙ`, so by induction `1 + δⁿ ≤ sₙ`. Since
`det (1 - A ^ n) = 1 - tr (A ^ n) + δⁿ`, this gives

`|det (1 - A ^ n)| = σⁿ (tr (A ^ n) - 1 - δⁿ)`

(`Matrix.abs_det_one_sub_pow_fin_two`). For an integer matrix, `|det (1 - A ^ n)|` is the number
of fixed points of the `n`-th iterate of the endomorphism of the torus `ℝ² / ℤ²` that `A` induces,
so this expresses those counts through the traces of the powers of `A`. Without the condition the
formula fails: the rotation `!![0, -1; 1, 0]` has `τ = 0`, and `!![0, 1; -1, 1]`, of order six,
has `δ = 1` and `τ = 1`.

## Main results

* `Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two`: a real `2 × 2` matrix with `|det A| = 1` has
  no complex eigenvalue of modulus one exactly when `1 + det A < |trace A|`.
* `Matrix.sign_pow_mul_trace_pow_add_two_fin_two`: with `σ` the sign of `trace A ≠ 0`, the traces
  `σⁿ tr (A ^ n)` of the powers of `σ A` satisfy the recurrence of a matrix of trace `|trace A|`.
* `Matrix.abs_det_one_sub_pow_fin_two`: if `|det A| = 1`, `trace A ≠ 0` and
  `1 + det A ≤ |trace A|`, then `|det (1 - A ^ n)| = σⁿ (tr (A ^ n) - 1 - (det A)ⁿ)` with `σ` the
  sign of `trace A`.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, Section 3.1 and
  the proof of Proposition 1.
-/

public section

open Polynomial

namespace Matrix

/-! ### Eigenvalues on the unit circle -/

/-- A complex number is an eigenvalue of a real `2 × 2` matrix `A` exactly when it is a root of
`z ^ 2 - trace A z + det A`. -/
private theorem mem_aroots_charpoly_iff_fin_two (A : Matrix (Fin 2) (Fin 2) ℝ) (z : ℂ) :
    z ∈ A.charpoly.aroots ℂ ↔ z ^ 2 - A.trace * z + A.det = 0 := by
  rw [mem_aroots, and_iff_right (charpoly_monic A).ne_zero, charpoly_fin_two]
  simp

/-- If a real `2 × 2` matrix `A` with `|det A| = 1` has `|trace A| ≤ 1 + det A`, then it has a
complex eigenvalue of modulus one: `τ / 2 + i √(1 - τ ^ 2 / 4)` for `det A = 1`, where
`|τ| ≤ 2`, and `1` for `det A = -1`, where `τ = 0`. -/
private theorem exists_mem_aroots_norm_eq_one_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |A.det| = 1) (h : |A.trace| ≤ 1 + A.det) :
    ∃ z ∈ A.charpoly.aroots ℂ, ‖z‖ = 1 := by
  rcases (abs_eq zero_le_one).1 hdet with hδ | hδ
  · rw [hδ] at h
    have hsq : 0 ≤ 1 - (A.trace / 2) ^ 2 := by
      nlinarith [abs_le.1 (show |A.trace| ≤ 2 by linarith), sq_abs A.trace]
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w * w = 1 - (A.trace / 2) ^ 2 := ⟨_, Real.mul_self_sqrt hsq⟩
    refine ⟨⟨A.trace / 2, w⟩, (mem_aroots_charpoly_iff_fin_two A _).2 ?_, ?_⟩
    · apply Complex.ext
      · simp [sq, hδ]
        linear_combination (-1 : ℝ) * hw
      · simp [sq]
        ring
    · rw [Complex.norm_def, Complex.normSq_mk, hw]
      ring_nf
      exact Real.sqrt_one
  · rw [hδ, add_neg_cancel, abs_nonpos_iff] at h
    exact ⟨1, (mem_aroots_charpoly_iff_fin_two A 1).2 (by simp [h, hδ]), norm_one⟩

/-- If a real `2 × 2` matrix `A` with `|det A| = 1` has a complex eigenvalue `z` of modulus one,
then `|trace A| ≤ 1 + det A`: since `z conj z = 1`, `trace A = z + det A conj z`, which is
`2 re z` for `det A = 1` and `2 i im z` for `det A = -1`. -/
private theorem abs_trace_le_of_mem_aroots_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |A.det| = 1) {z : ℂ} (hz : z ∈ A.charpoly.aroots ℂ) (hz1 : ‖z‖ = 1) :
    |A.trace| ≤ 1 + A.det := by
  have hc : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj', hz1]
    norm_num
  have hz' := (mem_aroots_charpoly_iff_fin_two A z).1 hz
  have hsum : z + A.det * (starRingEnd ℂ) z = A.trace := by
    linear_combination (starRingEnd ℂ) z * hz' - (z - A.trace) * hc
  have hre := congrArg Complex.re hsum
  simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at hre
  rcases (abs_eq zero_le_one).1 hdet with hδ | hδ <;> rw [hδ] at hre ⊢
  · rw [← hre, one_mul]
    linarith [abs_add_le z.re z.re, (Complex.abs_re_le_norm z).trans hz1.le]
  · rw [← hre]
    norm_num

/-- **Eigenvalues of modulus one of a `2 × 2` matrix of determinant `± 1`.** A real `2 × 2` matrix
`A` with `|det A| = 1` has no complex eigenvalue of modulus one exactly when
`1 + det A < |trace A|`, that is, when `|trace A| > 2` for `det A = 1` and when `trace A ≠ 0` for
`det A = -1`. -/
theorem forall_mem_aroots_norm_ne_one_iff_fin_two {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : |A.det| = 1) :
    (∀ z ∈ A.charpoly.aroots ℂ, ‖z‖ ≠ 1) ↔ 1 + A.det < |A.trace| := by
  refine ⟨fun h ↦ ?_, fun h z hz hz1 ↦ ?_⟩
  · by_contra! h'
    obtain ⟨z, hz, hz1⟩ := exists_mem_aroots_norm_eq_one_fin_two hdet h'
    exact h z hz hz1
  · exact (abs_trace_le_of_mem_aroots_fin_two hdet hz hz1).not_gt h

/-! ### The count `|det (1 - A ^ n)|` -/

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The traces of the powers of `σ A`.** For a `2 × 2` matrix `A` with `trace A ≠ 0` and `σ` the
sign of `trace A`, the matrix `σ A` has trace `|trace A|` and determinant `det A`, so the traces
`sₙ = σⁿ tr (A ^ n)` of its powers satisfy the Cayley–Hamilton recurrence
`sₙ₊₂ = |trace A| sₙ₊₁ - det A sₙ`. -/
theorem sign_pow_mul_trace_pow_add_two_fin_two {A : Matrix (Fin 2) (Fin 2) R}
    (htr : A.trace ≠ 0) (n : ℕ) :
    (SignType.sign A.trace : R) ^ (n + 2) * (A ^ (n + 2)).trace =
      |A.trace| * ((SignType.sign A.trace : R) ^ (n + 1) * (A ^ (n + 1)).trace) -
        A.det * ((SignType.sign A.trace : R) ^ n * (A ^ n).trace) := by
  have hσσ : (SignType.sign A.trace : R) * SignType.sign A.trace = 1 := by
    rcases htr.lt_or_gt with h' | h' <;> simp [sign_neg, sign_pos, h']
  rw [trace_pow_add_two_fin_two]
  linear_combination ((SignType.sign A.trace : R) ^ (n + 1) * (A ^ (n + 1)).trace) *
      sign_mul_self A.trace - (A.det * (SignType.sign A.trace : R) ^ n * (A ^ n).trace) * hσσ

/-- For a `2 × 2` matrix `A` with `|det A| = 1`, `trace A ≠ 0` and `1 + det A ≤ |trace A|`, the
traces `sₙ = σⁿ tr (A ^ n)` of the powers of `σ A`, where `σ` is the sign of `trace A`, satisfy
`1 + (det A)ⁿ ≤ sₙ`. -/
private theorem one_add_det_pow_le_sign_pow_mul_trace_pow {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : |A.det| = 1) (htr : A.trace ≠ 0) (h : 1 + A.det ≤ |A.trace|) (n : ℕ) :
    1 + A.det ^ n ≤ (SignType.sign A.trace : R) ^ n * (A ^ n).trace := by
  obtain ⟨s, hs⟩ : ∃ s : ℕ → R, ∀ m, s m = (SignType.sign A.trace : R) ^ m * (A ^ m).trace :=
    ⟨_, fun _ ↦ rfl⟩
  have hs₀ : s 0 = 2 := by simp [hs, trace_one]
  have hs₁ : s 1 = |A.trace| := by simp [hs, sign_mul_self]
  have hrec (m : ℕ) : s (m + 2) = |A.trace| * s (m + 1) - A.det * s m := by
    simpa only [hs] using sign_pow_mul_trace_pow_add_two_fin_two htr m
  rw [← hs]
  rcases (abs_eq zero_le_one).1 hdet with hδ | hδ
  · -- For `det A = 1`, `s` is nondecreasing from `s₀ = 2`, since `|trace A| ≥ 2`.
    rw [hδ] at h hrec ⊢
    have key (m : ℕ) : 2 ≤ s m ∧ s m ≤ s (m + 1) := by
      induction m with
      | zero => exact ⟨hs₀.ge, by rw [hs₀, hs₁]; linarith⟩
      | succ m ih =>
        refine ⟨ih.1.trans ih.2, ?_⟩
        rw [hrec]
        nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ |A.trace| by linarith)
          (zero_le_two.trans (ih.1.trans ih.2))]
    rw [one_pow]
    linarith [(key n).1]
  · -- For `det A = -1`, `s` is positive, and at least `2` at even indices.
    rw [hδ] at hrec ⊢
    have hτ : 0 < |A.trace| := abs_pos.2 htr
    have hpos (m : ℕ) : 0 < s m ∧ 0 < s (m + 1) := by
      induction m with
      | zero => exact ⟨by rw [hs₀]; exact zero_lt_two, by rwa [hs₁]⟩
      | succ m ih =>
        refine ⟨ih.2, ?_⟩
        rw [hrec]
        nlinarith [mul_pos hτ ih.2]
    have heven (k : ℕ) : 2 ≤ s (2 * k) := by
      induction k with
      | zero => exact hs₀.ge
      | succ k ih =>
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, hrec]
        nlinarith [mul_pos hτ (hpos (2 * k)).2]
    rcases n.even_or_odd with ⟨k, rfl⟩ | ho
    · rw [Even.neg_one_pow ⟨k, rfl⟩, ← two_mul k]
      linarith [heven k]
    · rw [ho.neg_one_pow]
      linarith [(hpos n).1]

/-- **The determinants `det (1 - A ^ n)` of a `2 × 2` matrix of determinant `± 1`.** If a `2 × 2`
matrix `A` over a linearly ordered commutative ring has `|det A| = 1`, `trace A ≠ 0` and
`1 + det A ≤ |trace A|`, then for every `n`, with `σ` the sign of `trace A`,

`|det (1 - A ^ n)| = σⁿ (tr (A ^ n) - 1 - (det A)ⁿ)`.

The condition holds when no complex eigenvalue of `A` has modulus one
(`Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two`), and also for `|trace A| = 2` when
`det A = 1`. -/
theorem abs_det_one_sub_pow_fin_two {A : Matrix (Fin 2) (Fin 2) R} (hdet : |A.det| = 1)
    (htr : A.trace ≠ 0) (h : 1 + A.det ≤ |A.trace|) (n : ℕ) :
    |(1 - A ^ n).det| = (SignType.sign A.trace : R) ^ n * ((A ^ n).trace - 1 - A.det ^ n) := by
  have hb := one_add_det_pow_le_sign_pow_mul_trace_pow hdet htr h n
  -- `σⁿ = ± 1` and `(det A)ⁿ = ± 1`.
  have hσ : (SignType.sign A.trace : R) ^ n = 1 ∨ (SignType.sign A.trace : R) ^ n = -1 := by
    rcases htr.lt_or_gt with h' | h' <;> simp [sign_neg, sign_pos, h', neg_one_pow_eq_or]
  have hδ : 0 ≤ 1 + A.det ^ n := by
    rcases (abs_eq zero_le_one).1 hdet with hδ | hδ <;> rw [hδ]
    · simp
    · rcases neg_one_pow_eq_or R n with h' | h' <;> rw [h'] <;> norm_num
  rw [det_one_sub_fin_two, det_pow]
  rcases hσ with hσ | hσ <;> rw [hσ] at hb ⊢
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]
    ring

end Ordered

end Matrix
