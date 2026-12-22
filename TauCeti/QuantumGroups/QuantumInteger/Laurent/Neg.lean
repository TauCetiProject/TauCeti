/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Rescale
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# Laurent quantum integers under `v ↦ -v`

The substitution `v ↦ -v` of `ℤ[v, v⁻¹]`, `LaurentPolynomial.rescale ℤ (-1)`, multiplies the Laurent
quantum integers, factorials and Gaussian binomials by signs. These signs compare quantum groups at
the parameters `q` and `-q`.

## Main results

* `TauCeti.rescale_neg_one_laurentQuantumInteger`: `[n]` goes to `(-1)^(n+1) [n]`.
* `TauCeti.rescale_neg_one_laurentQuantumFactorial`: `[n]!` goes to `(-1)^(n(n-1)/2) [n]!`.
* `TauCeti.rescale_neg_one_signedLaurentQuantumBinomial`: `[m choose r]` goes to
  `(-1)^(r(m+1)) [m choose r]`, for every integer `m`.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti

/-! ### Quantum integers and factorials -/

/-- The quantum integer `[n]` goes to `(-1)^(n+1) [n]` under `v ↦ -v`. -/
@[simp] theorem rescale_neg_one_laurentQuantumInteger (n : ℤ) :
    rescale ℤ (-1) (laurentQuantumInteger n) =
      ((n + 1).negOnePow : ℤ) • laurentQuantumInteger n := by
  have hT : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := T_sub_T_ne_zero (by omega)
  have h := congrArg (rescale ℤ (-1)) (T_sub_T_neg_mul_laurentQuantumInteger n)
  rw [map_mul, map_sub, map_sub, rescale_neg_one_T, rescale_neg_one_T, rescale_neg_one_T,
    rescale_neg_one_T,
    Int.negOnePow_neg, Int.negOnePow_neg, Int.negOnePow_one, ← smul_sub, ← smul_sub,
    ← T_sub_T_neg_mul_laurentQuantumInteger n, Units.val_neg, Units.val_one, neg_one_smul,
    neg_mul, neg_eq_iff_eq_neg] at h
  refine mul_left_cancel₀ hT (h.trans ?_)
  rw [Int.negOnePow_succ, Units.val_neg, neg_smul, mul_neg, mul_smul_comm]

/-- The quantum factorial `[n]!` goes to `(-1)^(n(n-1)/2) [n]!` under `v ↦ -v`. -/
@[simp] theorem rescale_neg_one_laurentQuantumFactorial (n : ℕ) :
    rescale ℤ (-1) (laurentQuantumFactorial n) =
      (-1 : ℤ) ^ n.choose 2 • laurentQuantumFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (((n : ℤ) + 1 + 1).negOnePow : ℤ) = (-1) ^ n := by
      rw [add_assoc, Int.negOnePow_add, Int.negOnePow_even (1 + 1) (by decide), mul_one,
        Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [laurentQuantumFactorial_succ, map_mul, ih, rescale_neg_one_laurentQuantumInteger, h,
      smul_mul_smul_comm, ← pow_add, Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm n]

/-! ### Gaussian binomials -/

private theorem laurentQuantumInteger_succ_ne_zero (r : ℕ) :
    laurentQuantumInteger ((r : ℤ) + 1) ≠ 0 := fun h =>
  laurentQuantumFactorial_ne_zero (r + 1) (by rw [laurentQuantumFactorial_succ, h, mul_zero])

/-- The Gaussian binomial `[m choose r]` goes to `(-1)^(r(m+1)) [m choose r]` under `v ↦ -v`, for
every integer `m`. -/
@[simp] theorem rescale_neg_one_signedLaurentQuantumBinomial (m : ℤ) (r : ℕ) :
    rescale ℤ (-1) (signedLaurentQuantumBinomial m r) =
      ((r * (m + 1) : ℤ).negOnePow : ℤ) • signedLaurentQuantumBinomial m r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := congrArg (rescale ℤ (-1)) (signedLaurentQuantumBinomial_succ_right_eq m r)
    rw [map_mul, map_mul, ih, rescale_neg_one_laurentQuantumInteger,
      rescale_neg_one_laurentQuantumInteger,
      smul_mul_smul_comm, ← signedLaurentQuantumBinomial_succ_right_eq, mul_smul_comm,
      ← Units.val_mul, ← Int.negOnePow_add] at h
    refine mul_right_cancel₀ (laurentQuantumInteger_succ_ne_zero r) ?_
    have h2 := congrArg (((r : ℤ) + 1 + 1).negOnePow.val • ·) h
    simp only [smul_smul, ← Units.val_mul, ← Int.negOnePow_add] at h2
    rw [Int.negOnePow_even _ (Even.add_self _), Units.val_one, one_smul] at h2
    rw [h2, smul_mul_assoc]
    congr 2
    rw [show (r : ℤ) + 1 + 1 + (r * (m + 1) + (m - r + 1)) = ((r + 1 : ℕ) : ℤ) * (m + 1) + 2 * 1 by
      push_cast; ring, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]

/-- The Gaussian binomial `[n choose r]` goes to `(-1)^(r(n+1)) [n choose r]` under `v ↦ -v`. -/
@[simp] theorem rescale_neg_one_laurentQuantumBinomial (n r : ℕ) :
    rescale ℤ (-1) (laurentQuantumBinomial n r) =
      (-1 : ℤ) ^ (r * (n + 1)) • laurentQuantumBinomial n r := by
  have h := rescale_neg_one_signedLaurentQuantumBinomial n r
  rwa [signedLaurentQuantumBinomial_natCast, show (r * (n + 1) : ℤ) = ((r * (n + 1) : ℕ) : ℤ) by
    push_cast; rfl, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h

end TauCeti
