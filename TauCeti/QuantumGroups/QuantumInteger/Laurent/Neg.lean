/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

/-!
# Laurent quantum integers under `v ↦ -v`

The automorphism `v ↦ -v` of `R[v, v⁻¹]` multiplies the Laurent quantum integers, factorials and
Gaussian binomials by signs. These signs compare quantum groups at the parameters `q` and `-q`.

## Main definitions

* `TauCeti.laurentNeg`: the substitution `v ↦ -v` in Laurent polynomials.

## Main results

* `TauCeti.map_laurentNeg_of_map_T_eq_neg`: two ring homomorphisms out of `ℤ[v, v⁻¹]` whose values
  at `v` differ by a sign differ by `v ↦ -v`.
* `TauCeti.laurentNeg_laurentQuantumInteger`: `[n]` goes to `(-1)^(n+1) [n]`.
* `TauCeti.laurentNeg_laurentQuantumFactorial`: `[n]!` goes to `(-1)^(n(n-1)/2) [n]!`.
* `TauCeti.laurentNeg_signedLaurentQuantumBinomial`: `[m choose r]` goes to
  `(-1)^(r(m+1)) [m choose r]`, for every integer `m`.
-/

public section

noncomputable section

open LaurentPolynomial

namespace TauCeti

section Ring

variable {R : Type*} [CommRing R]

/-- The substitution `v ↦ -v` in Laurent polynomials, as an algebra homomorphism. -/
def laurentNeg : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] :=
  laurentEval (-(LaurentPolynomial.isUnit_T (R := R) 1).unit)

theorem laurentNeg_T_one : laurentNeg (T 1 : R[T;T⁻¹]) = -T 1 := by
  simp [laurentNeg]

/-- `vⁿ` goes to `(-1)ⁿ vⁿ`. -/
@[simp] theorem laurentNeg_T (n : ℤ) :
    laurentNeg (T n : R[T;T⁻¹]) = (n.negOnePow : ℤ) • T n := by
  have h' := AlgHom.apply_laurentPolynomial_T_of_apply_T_one (φ := AlgHom.id R R[T;T⁻¹])
    (u := (LaurentPolynomial.isUnit_T (R := R) 1).unit) (by simp) n
  rw [AlgHom.id_apply] at h'
  rw [AlgHom.apply_laurentPolynomial_T_of_apply_T_one (φ := laurentNeg)
    (u := -(LaurentPolynomial.isUnit_T (R := R) 1).unit) (by simp [laurentNeg_T_one]) n]
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_zpow, Int.negOnePow_even n hn, ← h', Units.val_one, one_smul]
  · rw [hn.neg_zpow, Int.negOnePow_odd n hn, Units.val_neg, ← h', Units.val_neg, Units.val_one,
      neg_one_smul]

/-- Two algebra homomorphisms out of `R[v, v⁻¹]` whose values at `v` differ by a sign differ by the
substitution `v ↦ -v`. -/
theorem algHom_laurentNeg_of_map_T_eq_neg {A : Type*} [Ring A] [Algebra R A]
    {φ ψ : R[T;T⁻¹] →ₐ[R] A} (h : φ (T 1) = -ψ (T 1)) (a : R[T;T⁻¹]) : φ a = ψ (laurentNeg a) := by
  let u : Aˣ := Units.map (φ : R[T;T⁻¹] →* A) (LaurentPolynomial.isUnit_T (R := R) 1).unit
  have h1 := DFunLike.congr_fun (laurentEval_unique (R := R) u φ rfl) a
  have h2 := DFunLike.congr_fun (laurentEval_unique (R := R) u (ψ.comp laurentNeg)
    (by
      change ψ (laurentNeg (T 1)) = φ (T 1)
      rw [laurentNeg_T_one, map_neg, h])) a
  exact h1.trans h2.symm

/-- `v ↦ -v` is an involution. -/
@[simp] theorem laurentNeg_laurentNeg (a : R[T;T⁻¹]) : laurentNeg (laurentNeg a) = a :=
  (algHom_laurentNeg_of_map_T_eq_neg (φ := AlgHom.id R R[T;T⁻¹]) (ψ := laurentNeg)
    (by rw [laurentNeg_T_one, neg_neg, AlgHom.id_apply]) a).symm

end Ring

/-- Two ring homomorphisms out of `ℤ[v, v⁻¹]` whose values at `v` differ by a sign differ by the
substitution `v ↦ -v`. -/
theorem map_laurentNeg_of_map_T_eq_neg {A : Type*} [Ring A] {φ ψ : ℤ[T;T⁻¹] →+* A}
    (h : φ (T 1) = -ψ (T 1)) (a : ℤ[T;T⁻¹]) : φ a = ψ (laurentNeg a) :=
  algHom_laurentNeg_of_map_T_eq_neg (φ := φ.toIntAlgHom) (ψ := ψ.toIntAlgHom) h a

/-! ### Quantum integers and factorials -/

/-- The quantum integer `[n]` goes to `(-1)^(n+1) [n]` under `v ↦ -v`. -/
@[simp] theorem laurentNeg_laurentQuantumInteger (n : ℤ) :
    laurentNeg (laurentQuantumInteger n) = ((n + 1).negOnePow : ℤ) • laurentQuantumInteger n := by
  have hT : (T 1 - T (-1) : ℤ[T;T⁻¹]) ≠ 0 := T_sub_T_ne_zero (by omega)
  have h := congrArg laurentNeg (T_sub_T_neg_mul_laurentQuantumInteger n)
  rw [map_mul, map_sub, map_sub, laurentNeg_T, laurentNeg_T, laurentNeg_T, laurentNeg_T,
    Int.negOnePow_neg, Int.negOnePow_neg, Int.negOnePow_one, ← smul_sub, ← smul_sub,
    ← T_sub_T_neg_mul_laurentQuantumInteger n, Units.val_neg, Units.val_one, neg_one_smul,
    neg_mul, neg_eq_iff_eq_neg] at h
  refine mul_left_cancel₀ hT (h.trans ?_)
  rw [Int.negOnePow_succ, Units.val_neg, neg_smul, mul_neg, mul_smul_comm]

/-- The quantum factorial `[n]!` goes to `(-1)^(n(n-1)/2) [n]!` under `v ↦ -v`. -/
@[simp] theorem laurentNeg_laurentQuantumFactorial (n : ℕ) :
    laurentNeg (laurentQuantumFactorial n) = (-1 : ℤ) ^ n.choose 2 • laurentQuantumFactorial n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (((n : ℤ) + 1 + 1).negOnePow : ℤ) = (-1) ^ n := by
      rw [add_assoc, Int.negOnePow_add, Int.negOnePow_even (1 + 1) (by decide), mul_one,
        Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [laurentQuantumFactorial_succ, map_mul, ih, laurentNeg_laurentQuantumInteger, h,
      smul_mul_smul_comm, ← pow_add, Nat.choose_succ_succ' n 1, Nat.choose_one_right, add_comm n]

/-! ### Gaussian binomials -/

private theorem laurentQuantumInteger_succ_ne_zero (r : ℕ) :
    laurentQuantumInteger ((r : ℤ) + 1) ≠ 0 := fun h =>
  laurentQuantumFactorial_ne_zero (r + 1) (by rw [laurentQuantumFactorial_succ, h, mul_zero])

/-- The absorption identity `[m choose r + 1] [r + 1] = [m choose r] [m - r]`, for every
integer `m`. -/
theorem signedLaurentQuantumBinomial_succ_right_eq (m : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial m (r + 1) * laurentQuantumInteger ((r : ℤ) + 1) =
      signedLaurentQuantumBinomial m r * laurentQuantumInteger (m - r) := by
  refine mul_right_cancel₀ (laurentQuantumFactorial_ne_zero r) ?_
  have h := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial m (r + 1)
  rw [Finset.prod_range_succ, ← signedLaurentQuantumBinomial_mul_laurentQuantumFactorial,
    laurentQuantumFactorial_succ] at h
  linear_combination h

/-- The Gaussian binomial `[m choose r]` goes to `(-1)^(r(m+1)) [m choose r]` under `v ↦ -v`, for
every integer `m`. -/
@[simp] theorem laurentNeg_signedLaurentQuantumBinomial (m : ℤ) (r : ℕ) :
    laurentNeg (signedLaurentQuantumBinomial m r) =
      ((r * (m + 1) : ℤ).negOnePow : ℤ) • signedLaurentQuantumBinomial m r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h := congrArg laurentNeg (signedLaurentQuantumBinomial_succ_right_eq m r)
    rw [map_mul, map_mul, ih, laurentNeg_laurentQuantumInteger, laurentNeg_laurentQuantumInteger,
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
@[simp] theorem laurentNeg_laurentQuantumBinomial (n r : ℕ) :
    laurentNeg (laurentQuantumBinomial n r) =
      (-1 : ℤ) ^ (r * (n + 1)) • laurentQuantumBinomial n r := by
  have h := laurentNeg_signedLaurentQuantumBinomial n r
  rwa [signedLaurentQuantumBinomial_natCast, show (r * (n + 1) : ℤ) = ((r * (n + 1) : ℕ) : ℤ) by
    push_cast; rfl, Int.negOnePow_def, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_neg,
    Units.val_one] at h

end TauCeti
