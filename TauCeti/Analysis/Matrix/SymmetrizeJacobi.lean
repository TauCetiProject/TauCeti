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

* `TauCeti.jacobiSymmetrizer_succ_eq_sign_mul`: the recursion in the sign form,
  `d_{k+1} = d_k sign(a_k) √(c_{k+1} / a_k)`.
* `TauCeti.jacobiSymmetrizer_ne_zero`: the scaling `d_k` is nonzero.
* `TauCeti.jacobiSymmetrizer_pos`, `TauCeti.forall_jacobiSymmetrizer_pos_iff`: the scalings
  `d_0, ..., d_k` are positive exactly when `a_i > 0` and `c_{i+1} > 0` for `i < k`.
* `TauCeti.diagonal_inv_mul_jacobiMatrix_mul_diagonal`: the conjugation of a Jacobi matrix over a
  field by an invertible diagonal matrix.
* `TauCeti.diagonal_inv_mul_jacobiMatrix_mul_diagonal_jacobiSymmetrizer`: the conjugation formula.
* `TauCeti.isSymm_jacobiMatrix_sqrt_mul`: the Jacobi matrix of the conjugation formula is
  symmetric.

## References

* M. E. H. Ismail, *Classical and Quantum Orthogonal Polynomials in One Variable*, Cambridge
  University Press, 2005, p. 24.
-/

public section

namespace TauCeti

open Matrix

/-- The diagonal scalings `d_0 = 1`, `d_{k+1} = d_k √(a_k c_{k+1}) / a_k` that conjugate the
Jacobi matrix `jacobiMatrix a b c n` to a symmetric matrix. -/
noncomputable def jacobiSymmetrizer (a c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => jacobiSymmetrizer a c k * (√(a k * c (k + 1)) / a k)

variable {a c : ℕ → ℝ}

@[simp]
theorem jacobiSymmetrizer_zero (a c : ℕ → ℝ) : jacobiSymmetrizer a c 0 = 1 := (rfl)

@[simp]
theorem jacobiSymmetrizer_succ (a c : ℕ → ℝ) (k : ℕ) :
    jacobiSymmetrizer a c (k + 1) = jacobiSymmetrizer a c k * (√(a k * c (k + 1)) / a k) := (rfl)

/-- The recursion in the sign form: `d_{k+1} = d_k sign(a_k) √(c_{k+1} / a_k)`. -/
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

/-- The scaling `d_k` is nonzero when `a_i c_{i+1} > 0` for `i < k`. -/
theorem jacobiSymmetrizer_ne_zero {k : ℕ} (h : ∀ i < k, 0 < a i * c (i + 1)) :
    jacobiSymmetrizer a c k ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk := h k k.lt_succ_self
    rw [jacobiSymmetrizer_succ]
    exact mul_ne_zero (ih fun i hi ↦ h i (by omega))
      (div_ne_zero (Real.sqrt_pos.2 hk).ne' (left_ne_zero_of_mul hk.ne'))

/-- The scaling `d_k` is positive when `a_i > 0` and `c_{i+1} > 0` for `i < k`. -/
theorem jacobiSymmetrizer_pos {k : ℕ} (h : ∀ i < k, 0 < a i ∧ 0 < c (i + 1)) :
    0 < jacobiSymmetrizer a c k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨ha, hc⟩ := h k k.lt_succ_self
    rw [jacobiSymmetrizer_succ]
    exact mul_pos (ih fun i hi ↦ h i (by omega)) (div_pos (Real.sqrt_pos.2 (mul_pos ha hc)) ha)

/-- The scalings `d_0, ..., d_k` are positive exactly when `a_i > 0` and `c_{i+1} > 0` for
`i < k`. -/
theorem forall_jacobiSymmetrizer_pos_iff (a c : ℕ → ℝ) (k : ℕ) :
    (∀ i ≤ k, 0 < jacobiSymmetrizer a c i) ↔ ∀ i < k, 0 < a i ∧ 0 < c (i + 1) := by
  refine ⟨fun hpos i hi ↦ ?_, fun h i hi ↦ jacobiSymmetrizer_pos fun j hj ↦ h j (by omega)⟩
  have hsucc := hpos (i + 1) hi
  rw [jacobiSymmetrizer_succ] at hsucc
  rcases div_pos_iff.1 (pos_of_mul_pos_right hsucc (hpos i hi.le).le) with ⟨hs, ha⟩ | ⟨hs, -⟩
  · exact ⟨ha, pos_of_mul_pos_right (Real.sqrt_pos.1 hs) ha.le⟩
  · exact absurd hs (Real.sqrt_nonneg _).not_gt

/-- Over a field, the conjugate `D⁻¹ J_n D` of the Jacobi matrix `J_n = jacobiMatrix a b c n` by
`D = diag(d_0, ..., d_{n-1})` with `d_i ≠ 0` is the Jacobi matrix with the diagonal `b`, the
entries `a_k d_{k+1} / d_k` at `(k, k + 1)` and the entries `c_k d_{k-1} / d_k` at `(k, k - 1)`. -/
theorem diagonal_inv_mul_jacobiMatrix_mul_diagonal {K : Type*} [Field K] (a b c d : ℕ → K)
    {n : ℕ} (hd : ∀ i < n, d i ≠ 0) :
    diagonal (fun i : Fin n ↦ (d i)⁻¹) * jacobiMatrix a b c n * diagonal (fun i : Fin n ↦ d i) =
      jacobiMatrix (fun k ↦ a k * d (k + 1) / d k) b (fun k ↦ c k * d (k - 1) / d k) n := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  obtain h₁ | h₁ | h₁ | h₁ : (i : ℕ) = j ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨
      ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by omega
  · rw [Fin.ext h₁, jacobiMatrix_apply_self, jacobiMatrix_apply_self,
      mul_comm _ (b _), inv_mul_cancel_right₀ (hd j j.isLt)]
  · rw [jacobiMatrix_apply_superdiag _ _ _ h₁, jacobiMatrix_apply_superdiag _ _ _ h₁, h₁]
    ring
  · rw [jacobiMatrix_apply_subdiag _ _ _ h₁, jacobiMatrix_apply_subdiag _ _ _ h₁, h₁,
      Nat.add_sub_cancel]
    ring
  · rw [jacobiMatrix_apply_eq_zero _ _ _ h₁, jacobiMatrix_apply_eq_zero _ _ _ h₁, mul_zero,
      zero_mul]

/-- If `a_k c_{k+1} > 0` for `k + 1 < n`, then the conjugate `D⁻¹ J_n D` of the Jacobi matrix
`J_n = jacobiMatrix a b c n` by `D = diag(jacobiSymmetrizer a c)` is the Jacobi matrix with the
diagonal `b` and with the entries `√(a_k c_{k+1})` at `(k, k + 1)` and at `(k + 1, k)`. -/
theorem diagonal_inv_mul_jacobiMatrix_mul_diagonal_jacobiSymmetrizer (b : ℕ → ℝ) {n : ℕ}
    (h : ∀ k, k + 1 < n → 0 < a k * c (k + 1)) :
    diagonal (fun i : Fin n ↦ (jacobiSymmetrizer a c i)⁻¹) * jacobiMatrix a b c n *
        diagonal (fun i : Fin n ↦ jacobiSymmetrizer a c i) =
      jacobiMatrix (fun k ↦ √(a k * c (k + 1))) b (fun k ↦ √(a (k - 1) * c k)) n := by
  have hd : ∀ i < n, jacobiSymmetrizer a c i ≠ 0 := fun i hi ↦
    jacobiSymmetrizer_ne_zero fun k hk ↦ h k (by omega)
  have hsq : ∀ k, k + 1 < n → a k * (√(a k * c (k + 1)) / a k) = √(a k * c (k + 1)) ∧
      c (k + 1) / (√(a k * c (k + 1)) / a k) = √(a k * c (k + 1)) := fun k hk ↦ by
    have ha := left_ne_zero_of_mul (h k hk).ne'
    refine ⟨mul_div_cancel₀ _ ha, ?_⟩
    rw [div_div_eq_mul_div, mul_comm (c _), Real.div_sqrt]
  rw [diagonal_inv_mul_jacobiMatrix_mul_diagonal _ _ _ _ hd]
  ext i j
  obtain h₁ | h₁ | h₁ | h₁ : (i : ℕ) = j ∨ (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 ∨
      ((i : ℕ) + 1 < j ∨ (j : ℕ) + 1 < i) := by omega
  · rw [Fin.ext h₁, jacobiMatrix_apply_self, jacobiMatrix_apply_self]
  · rw [jacobiMatrix_apply_superdiag _ _ _ h₁, jacobiMatrix_apply_superdiag _ _ _ h₁,
      jacobiSymmetrizer_succ, mul_div_assoc, mul_div_cancel_left₀ _ (hd i (by omega)),
      (hsq i (by omega)).1]
  · rw [jacobiMatrix_apply_subdiag _ _ _ h₁, jacobiMatrix_apply_subdiag _ _ _ h₁, h₁,
      Nat.add_sub_cancel, jacobiSymmetrizer_succ, mul_comm (c _),
      mul_div_mul_left _ _ (hd j (by omega)),
      (hsq j (by omega)).2]
  · rw [jacobiMatrix_apply_eq_zero _ _ _ h₁, jacobiMatrix_apply_eq_zero _ _ _ h₁]

/-- The Jacobi matrix with the diagonal `b` and with the entries `√(a_k c_{k+1})` at `(k, k + 1)`
and at `(k + 1, k)` is symmetric. -/
theorem isSymm_jacobiMatrix_sqrt_mul (a b c : ℕ → ℝ) (n : ℕ) :
    (jacobiMatrix (fun k ↦ √(a k * c (k + 1))) b (fun k ↦ √(a (k - 1) * c k)) n).IsSymm :=
  (isSymm_jacobiMatrix_iff _ _ _).2 fun k hk _ ↦ by simp only [Nat.sub_add_cancel hk]

end TauCeti
