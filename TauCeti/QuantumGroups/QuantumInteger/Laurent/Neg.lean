/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.FractionRing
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
* `TauCeti.laurentFractionRescale_neg_one_laurentParameter`: the extension of the substitution to a
  field of fractions of `ℤ[v, v⁻¹]` sends the quantum parameter to its negative.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti

/-! ### The quantum parameter -/

/-- The automorphism `v ↦ -v` of a field of fractions of `ℤ[v, v⁻¹]` sends the quantum parameter to
its negative. -/
@[simp] theorem laurentFractionRescale_neg_one_laurentParameter (K : Type*) [Field K]
    [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K] :
    laurentFractionRescale K (-1 : ℤˣ) (laurentParameter K) = -laurentParameter K := by
  rw [laurentParameter_def, laurentFractionRescale_algebraMap, rescale_neg_one_T]
  simp

/-! ### Quantum integers and factorials -/

/-- The quantum integer `[n]` goes to `(-1)^(n+1) [n]` under `v ↦ -v`. -/
@[simp] theorem rescale_neg_one_laurentQuantumInteger (n : ℤ) :
    rescale ℤ (-1) (laurentQuantumInteger n) =
      ((n + 1).negOnePow : ℤ) • laurentQuantumInteger n := by
  -- Apply `v ↦ -v` to `(v - v⁻¹) [n] = vⁿ - v⁻ⁿ`: the factor `v - v⁻¹` changes sign, and the
  -- right side is multiplied by `(-1)ⁿ`.
  have hT : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := T_sub_T_ne_zero (by omega)
  have h := congrArg (rescale ℤ (-1)) (T_sub_T_neg_mul_laurentQuantumInteger n)
  refine mul_left_cancel₀ hT ?_
  simp only [map_mul, map_sub, rescale_neg_one_T, Int.negOnePow_neg, Int.negOnePow_succ,
    Int.negOnePow_one, Units.val_neg, Units.val_one, zsmul_eq_mul, Int.cast_neg, Int.cast_one]
    at h ⊢
  linear_combination -h + ((n.negOnePow : ℤ) : ℤ[T;T⁻¹]) * T_sub_T_neg_mul_laurentQuantumInteger n

/-- The quantum factorial `[n]!` goes to `(-1)^(n(n-1)/2) [n]!` under `v ↦ -v`. -/
@[simp] theorem rescale_neg_one_laurentQuantumFactorial (n : ℕ) :
    rescale ℤ (-1) (laurentQuantumFactorial n) =
      (-1 : ℤ) ^ n.choose 2 • laurentQuantumFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (((n : ℤ) + 1 + 1).negOnePow : ℤ) = (-1) ^ n := by
      rw [← Int.coe_negOnePow_natCast, add_assoc, Int.negOnePow_add,
        Int.negOnePow_even (1 + 1) (by decide), mul_one]
    rw [laurentQuantumFactorial_succ, map_mul, ih, rescale_neg_one_laurentQuantumInteger, h,
      smul_mul_smul_comm, ← pow_add]
    simp only [Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm]

/-! ### Gaussian binomials -/

/-- The Gaussian binomial `[m choose r]` goes to `(-1)^(r(m+1)) [m choose r]` under `v ↦ -v`, for
every integer `m`. -/
@[simp] theorem rescale_neg_one_signedLaurentQuantumBinomial (m : ℤ) (r : ℕ) :
    rescale ℤ (-1) (signedLaurentQuantumBinomial m r) =
      ((r * (m + 1) : ℤ).negOnePow : ℤ) • signedLaurentQuantumBinomial m r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : (r * (m + 1) + (m - r + 1) : ℤ).negOnePow =
        (((r + 1 : ℕ) : ℤ) * (m + 1) + (r + 1 + 1)).negOnePow :=
      (Int.negOnePow_eq_iff _ _).mpr ⟨-(r + 1), by push_cast; ring⟩
    -- Cancel the image of `[r + 1]` in the image of the absorption identity.
    refine mul_right_cancel₀ (b := rescale ℤ (-1) (laurentQuantumInteger (r + 1))) ?_ ?_
    · rw [rescale_neg_one_laurentQuantumInteger]
      exact smul_ne_zero (Units.ne_zero _) (laurentQuantumInteger_ne_zero (by omega))
    · rw [← map_mul, signedLaurentQuantumBinomial_succ_right_eq]
      simp only [map_mul, ih, rescale_neg_one_laurentQuantumInteger, smul_mul_smul_comm]
      simp only [← signedLaurentQuantumBinomial_succ_right_eq, ← Units.val_mul,
        ← Int.negOnePow_add, hs]

/-- The Gaussian binomial `[n choose r]` goes to `(-1)^(r(n+1)) [n choose r]` under `v ↦ -v`. -/
@[simp] theorem rescale_neg_one_laurentQuantumBinomial (n r : ℕ) :
    rescale ℤ (-1) (laurentQuantumBinomial n r) =
      (-1 : ℤ) ^ (r * (n + 1)) • laurentQuantumBinomial n r := by
  have h := rescale_neg_one_signedLaurentQuantumBinomial n r
  have hs : (r * (n + 1) : ℤ) = ((r * (n + 1) : ℕ) : ℤ) := by push_cast; rfl
  rwa [signedLaurentQuantumBinomial_natCast, hs, Int.coe_negOnePow_natCast] at h

end TauCeti
