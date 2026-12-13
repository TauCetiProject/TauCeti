/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Sign.Basic
public import TauCeti.RingTheory.Polynomial.ThreeTermRecurrence

/-!
# Diagonal symmetrization of a real Jacobi matrix

Let `J_n = jacobiMatrix a b c n` be a real Jacobi matrix with `a_k c_{k+1} > 0` for `k + 1 < n`.
With `d_0 = 1` and `d_{k+1} = d_k √(a_k c_{k+1}) / a_k` (that is, `d_{k+1} = d_k sign(a_k)
√(c_{k+1} / a_k)`), the conjugate `D⁻¹ J_n D` by `D = diag(d_0, ..., d_{n-1})` is the Jacobi
matrix with the same diagonal and with the off-diagonal entries `√(a_k c_{k+1})` at `(k, k + 1)`
and at `(k + 1, k)`. In particular it is symmetric.

## Main definitions

* `TauCeti.jacobiSymmetrizer a c`: the sequence `d` of diagonal scalings.

## Main statements

* `TauCeti.jacobiSymmetrizer_succ_eq_sign_mul`: the ratio `d_{k+1} / d_k` is
  `sign(a_k) √(c_{k+1} / a_k)`.
* `TauCeti.jacobiSymmetrizer_ne_zero`: the scaling `d_k` is nonzero.
* `TauCeti.diagonal_inv_mul_jacobiMatrix_mul_diagonal`: the conjugation formula.
* `TauCeti.isSymm_diagonal_inv_mul_jacobiMatrix_mul_diagonal`: the conjugate is symmetric, with
  no sign condition.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, §2.2.
-/

@[expose] public section

namespace TauCeti

open Matrix

/-- The diagonal scalings `d_0 = 1`, `d_{k+1} = d_k √(a_k c_{k+1}) / a_k` that conjugate the
Jacobi matrix `jacobiMatrix a b c n` to a symmetric matrix. -/
noncomputable def jacobiSymmetrizer (a c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => jacobiSymmetrizer a c k * (√(a k * c (k + 1)) / a k)

variable {a c : ℕ → ℝ}

@[simp]
theorem jacobiSymmetrizer_zero (a c : ℕ → ℝ) : jacobiSymmetrizer a c 0 = 1 := rfl

@[simp]
theorem jacobiSymmetrizer_succ (a c : ℕ → ℝ) (k : ℕ) :
    jacobiSymmetrizer a c (k + 1) = jacobiSymmetrizer a c k * (√(a k * c (k + 1)) / a k) := rfl

/-- The ratio `d_{k+1} / d_k` is `sign(a_k) √(c_{k+1} / a_k)`. -/
theorem jacobiSymmetrizer_succ_eq_sign_mul (a c : ℕ → ℝ) (k : ℕ) :
    jacobiSymmetrizer a c (k + 1) =
      jacobiSymmetrizer a c k * (SignType.sign (a k) * √(c (k + 1) / a k)) := by
  rw [jacobiSymmetrizer_succ]
  congr 1
  have hdiv : c (k + 1) / a k = a k * c (k + 1) / a k ^ 2 := by
    rcases eq_or_ne (a k) 0 with h | h
    · simp [h]
    · field_simp
  rw [hdiv, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq_eq_abs]
  rcases lt_trichotomy (a k) 0 with h | h | h
  · rw [sign_neg h, abs_of_neg h, div_neg, SignType.coe_neg_one, neg_one_mul, neg_neg]
  · simp [h]
  · rw [sign_pos h, abs_of_pos h, SignType.coe_one, one_mul]

/-- If `0 < a * c`, then dividing `c` by the scaling factor `√(a * c) / a` gives `√(a * c)`. -/
private theorem div_sqrt_mul_div_self {x y : ℝ} (h : 0 < x * y) :
    y / (√(x * y) / x) = √(x * y) := by
  have hs : √(x * y) ≠ 0 := (Real.sqrt_pos.2 h).ne'
  rw [div_div_eq_mul_div, div_eq_iff hs, Real.mul_self_sqrt h.le, mul_comm]

/-- The scaling `d_k` is nonzero when `a_i c_{i+1} > 0` for `i < k`. -/
theorem jacobiSymmetrizer_ne_zero {k : ℕ} (h : ∀ i < k, 0 < a i * c (i + 1)) :
    jacobiSymmetrizer a c k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h k k.lt_succ_self
    have ha : a k ≠ 0 := by rintro hak; simp [hak] at hk
    rw [jacobiSymmetrizer_succ]
    exact mul_ne_zero (ih fun i hi ↦ h i (by omega))
      (div_ne_zero (Real.sqrt_pos.2 hk).ne' ha)

/-- If `a_k c_{k+1} > 0` for `k + 1 < n`, then the conjugate `D⁻¹ J_n D` of the Jacobi matrix
`J_n = jacobiMatrix a b c n` by `D = diag(jacobiSymmetrizer a c)` is the Jacobi matrix with the
diagonal `b` and with the entries `√(a_k c_{k+1})` at `(k, k + 1)` and at `(k + 1, k)`. -/
theorem diagonal_inv_mul_jacobiMatrix_mul_diagonal (b : ℕ → ℝ) {n : ℕ}
    (h : ∀ k, k + 1 < n → 0 < a k * c (k + 1)) :
    diagonal (fun i : Fin n ↦ (jacobiSymmetrizer a c i)⁻¹) * jacobiMatrix a b c n *
        diagonal (fun i : Fin n ↦ jacobiSymmetrizer a c i) =
      jacobiMatrix (fun k ↦ √(a k * c (k + 1))) b (fun k ↦ √(a (k - 1) * c k)) n := by
  have hd : ∀ i : Fin n, jacobiSymmetrizer a c i ≠ 0 := fun i ↦
    jacobiSymmetrizer_ne_zero fun k hk ↦ h k (by omega)
  ext i j
  rw [mul_diagonal, diagonal_mul]
  obtain h₁ | h₁ | h₁ | h₁ : (i : ℕ) = j ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨
      ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by omega
  · rw [Fin.ext h₁, jacobiMatrix_apply_self, jacobiMatrix_apply_self,
      mul_comm _ (b _), inv_mul_cancel_right₀ (hd j)]
  · have hk := h i (by omega)
    have ha : a i ≠ 0 := by rintro hai; simp [hai] at hk
    rw [jacobiMatrix_apply_superdiag _ _ _ h₁, jacobiMatrix_apply_superdiag _ _ _ h₁, h₁,
      jacobiSymmetrizer_succ, mul_left_comm, ← mul_assoc, ← mul_assoc,
      mul_inv_cancel₀ (hd i), one_mul, mul_div_cancel₀ _ ha]
  · have hk := h j (by omega)
    rw [jacobiMatrix_apply_subdiag _ _ _ h₁, jacobiMatrix_apply_subdiag _ _ _ h₁, h₁,
      jacobiSymmetrizer_succ, Nat.add_sub_cancel, mul_inv, mul_comm (jacobiSymmetrizer a c j)⁻¹,
      mul_assoc, mul_comm (c _), mul_assoc, inv_mul_cancel_left₀ (hd j), ← div_eq_inv_mul,
      div_sqrt_mul_div_self hk]
  · rw [jacobiMatrix_apply_eq_zero _ _ _ h₁, jacobiMatrix_apply_eq_zero _ _ _ h₁, mul_zero,
      zero_mul]

/-- The two entries at `(k, k + 1)` and `(k + 1, k)` of the conjugate agree for any `x = a_k`,
`y = c_{k+1}` and `d = d_k`, also when `x * y ≤ 0`, where both of them vanish. -/
private theorem inv_mul_mul_eq_inv_mul_mul (x y d : ℝ) :
    (d * (√(x * y) / x))⁻¹ * y * d = d⁻¹ * x * (d * (√(x * y) / x)) := by
  by_cases hd : d = 0
  · simp [hd]
  by_cases ht : √(x * y) / x = 0
  · simp [ht]
  obtain ⟨hs, hx⟩ := div_ne_zero_iff.1 ht
  have key : ∀ t : ℝ, t ≠ 0 → (d * t)⁻¹ * y * d = y / t ∧ d⁻¹ * x * (d * t) = x * t :=
    fun t ht ↦ ⟨by field_simp, by field_simp⟩
  rw [(key _ ht).1, (key _ ht).2, div_sqrt_mul_div_self (Real.sqrt_ne_zero'.1 hs),
    mul_div_cancel₀ _ hx]

/-- The conjugate `D⁻¹ J_n D` of the Jacobi matrix `J_n = jacobiMatrix a b c n` by
`D = diag(jacobiSymmetrizer a c)` is symmetric. No sign condition on `a` and `c` is needed: when
`a_k c_{k+1} ≤ 0`, the scalings `d_{k+1}, d_{k+2}, ...` vanish, and so do the entries of the
conjugate at `(k, k + 1)` and `(k + 1, k)`. -/
theorem isSymm_diagonal_inv_mul_jacobiMatrix_mul_diagonal (a b c : ℕ → ℝ) (n : ℕ) :
    (diagonal (fun i : Fin n ↦ (jacobiSymmetrizer a c i)⁻¹) * jacobiMatrix a b c n *
        diagonal (fun i : Fin n ↦ jacobiSymmetrizer a c i)).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_
  rw [mul_diagonal, diagonal_mul, mul_diagonal, diagonal_mul]
  obtain h₁ | h₁ | h₁ | h₁ : (i : ℕ) = j ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨
      ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by omega
  · rw [Fin.ext h₁]
  · rw [jacobiMatrix_apply_subdiag _ _ _ h₁, jacobiMatrix_apply_superdiag _ _ _ h₁, h₁,
      jacobiSymmetrizer_succ]
    exact inv_mul_mul_eq_inv_mul_mul _ _ _
  · rw [jacobiMatrix_apply_superdiag _ _ _ h₁, jacobiMatrix_apply_subdiag _ _ _ h₁, h₁,
      jacobiSymmetrizer_succ]
    exact (inv_mul_mul_eq_inv_mul_mul _ _ _).symm
  · rw [jacobiMatrix_apply_eq_zero _ _ _ h₁.symm, jacobiMatrix_apply_eq_zero _ _ _ h₁, mul_zero,
      zero_mul, mul_zero, zero_mul]

end TauCeti
