/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# The determinants `det (1 - A ^ n)` of a `2 × 2` matrix of determinant `± 1`

Let `A` be a `2 × 2` matrix over a linearly ordered commutative ring, with trace `τ` and
determinant `δ = ± 1`. The condition `τ ≠ 0` and `1 + δ ≤ |τ|` determines the sign of
`det (1 - A ^ n)` for every `n`. For a real matrix it holds when `A` is hyperbolic, which is
`1 + δ < |τ|` (`Matrix.forall_mem_aroots_norm_ne_one_iff_fin_two`), and it also admits
`|τ| = 2` for `δ = 1`. With `σ` the sign of `τ`, the traces `sₙ = σⁿ tr (A ^ n)` of the powers
of `σ A` satisfy `s₀ = 2`, `s₁ = |τ|` and `sₙ₊₂ = |τ| sₙ₊₁ - δ sₙ`, so `1 + δⁿ ≤ sₙ`. Since
`det (1 - A ^ n) = 1 - tr (A ^ n) + δⁿ`, this gives

`|det (1 - A ^ n)| = σⁿ (tr (A ^ n) - 1 - δⁿ)`

(`Matrix.abs_det_one_sub_pow_fin_two`). For an integer matrix, `|det (1 - A ^ n)|` is the number
of fixed points of the `n`-th iterate of the endomorphism of the torus `ℝ² / ℤ²` that `A` induces,
so this expresses those counts through the traces of the powers of `A`. Without the condition the
formula fails: the rotation `!![0, -1; 1, 0]` has `τ = 0`, and `!![0, 1; -1, 1]`, of order six,
has `δ = 1` and `τ = 1`.

## Main results

* `Matrix.trace_sign_trace_smul`, `Matrix.det_sign_smul_fin_two`: with `σ` the sign of
  `trace A`, the matrix `σ A` has trace `|trace A|`, and for `trace A ≠ 0` and `A` of size `2`
  determinant `det A`.
* `Matrix.abs_det_one_sub_pow_fin_two`: if `|det A| = 1`, `trace A ≠ 0` and
  `1 + det A ≤ |trace A|`, then `|det (1 - A ^ n)| = σⁿ (tr (A ^ n) - 1 - (det A)ⁿ)` with `σ` the
  sign of `trace A`.

## References

* M. Baake, J. A. G. Roberts and A. Weiss, *Periodic orbits of linear endomorphisms on the
  2-torus and its lattices*, Nonlinearity 21 (2008), 2427–2446, arXiv:0808.3489, the proof of
  Proposition 1.
-/

public section

namespace Matrix

section Ordered

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Scaling a square matrix `A` by the sign `σ` of its trace makes the trace nonnegative:
`σ A` has trace `|trace A|`. -/
theorem trace_sign_trace_smul {n : Type*} [Fintype n] (A : Matrix n n R) :
    ((SignType.sign A.trace : R) • A).trace = |A.trace| := by
  rw [trace_smul, smul_eq_mul, sign_mul_self]

omit [IsStrictOrderedRing R] in
/-- Scaling a `2 × 2` matrix by the sign of a nonzero element does not change its determinant. -/
theorem det_sign_smul_fin_two {a : R} (ha : a ≠ 0) (A : Matrix (Fin 2) (Fin 2) R) :
    ((SignType.sign a : R) • A).det = A.det := by
  rw [det_smul, Fintype.card_fin, sq, ← SignType.coe_mul,
    SignType.mul_self_eq_one_iff.2 (sign_ne_zero.2 ha), SignType.coe_one, one_mul]

/-- For a `2 × 2` matrix `A` with `|det A| = 1`, `trace A ≠ 0` and `1 + det A ≤ |trace A|`, the
traces `sₙ = σⁿ tr (A ^ n)` of the powers of `σ A`, where `σ` is the sign of `trace A`, satisfy
`1 + (det A)ⁿ ≤ sₙ`. -/
private theorem one_add_det_pow_le_sign_pow_mul_trace_pow {A : Matrix (Fin 2) (Fin 2) R}
    (hdet : |A.det| = 1) (htr : A.trace ≠ 0) (h : 1 + A.det ≤ |A.trace|) (n : ℕ) :
    1 + A.det ^ n ≤ (SignType.sign A.trace : R) ^ n * (A ^ n).trace := by
  -- `σ A` has trace `|trace A|` and determinant `det A`, and `σⁿ tr (A ^ n)` is `tr ((σ A) ^ n)`.
  set B := (SignType.sign A.trace : R) • A
  have hBtr : B.trace = |A.trace| := trace_sign_trace_smul A
  have hBdet : B.det = A.det := det_sign_smul_fin_two htr A
  rw [← smul_eq_mul, ← trace_smul, ← smul_pow]
  rcases (abs_eq zero_le_one).1 hdet with hδ | hδ
  · rw [hδ] at h hBdet
    rw [hδ, one_pow, one_add_one_eq_two]
    rcases (show 2 ≤ |A.trace| by linarith).lt_or_eq with h2 | h2
    · rcases eq_or_ne n 0 with rfl | hn
      · simp [trace_one]
      · exact (two_lt_trace_pow hBdet (hBtr ▸ h2) hn).le
    · exact (trace_pow_eq_two_of_trace_eq_two hBdet (hBtr.trans h2.symm) n).ge
  · -- For `det A = -1`, `sₙ = tr ((σ A) ^ n)` is positive, and at least `2` at even indices.
    obtain ⟨s, hs⟩ : ∃ s : ℕ → R, ∀ m, s m = (B ^ m).trace := ⟨_, fun _ ↦ rfl⟩
    have hs₀ : s 0 = 2 := by simp [hs, trace_one]
    have hs₁ : s 1 = |A.trace| := by simp [hs, hBtr]
    have hrec (m : ℕ) : s (m + 2) = |A.trace| * s (m + 1) + s m := by
      simp only [hs]
      rw [trace_pow_add_two_fin_two, hBtr, hBdet, hδ]
      ring
    rw [← hs, hδ]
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
    have h1 : (SignType.sign A.trace : R) * SignType.sign A.trace = 1 := by
      rw [← SignType.coe_mul, SignType.mul_self_eq_one_iff.2 (sign_ne_zero.2 htr), SignType.coe_one]
    rcases mul_self_eq_one_iff.1 h1 with h' | h' <;> simp [h', neg_one_pow_eq_or]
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
