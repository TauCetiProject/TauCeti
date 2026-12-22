/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import TauCeti.Algebra.Polynomial.Laurent.Basic

/-!
# The substitution `T ↦ -T` in Laurent polynomials

The substitution `T ↦ -T` of `R[T;T⁻¹]` multiplies the coefficient of `Tⁿ` by `(-1)ⁿ`. Two algebra
homomorphisms out of `R[T;T⁻¹]` whose values at `T` differ by a sign differ by this substitution.

## Main definitions

* `LaurentPolynomial.negT`: the substitution `T ↦ -T`.

## Main results

* `LaurentPolynomial.coeff_negT`: the coefficients.
* `LaurentPolynomial.negT_negT`: the substitution is an involution.
* `LaurentPolynomial.algHom_negT_of_map_T_eq_neg`, `LaurentPolynomial.map_negT_of_map_T_eq_neg`:
  the comparison of two homomorphisms whose values at `T` differ by a sign.
-/

public section

noncomputable section

open TauCeti

namespace LaurentPolynomial

section Ring

variable {R : Type*} [CommRing R]

/-- The substitution `T ↦ -T` in Laurent polynomials, as an algebra homomorphism. -/
def negT : R[T;T⁻¹] →ₐ[R] R[T;T⁻¹] :=
  laurentEval (-(isUnit_T (R := R) 1).unit)

@[simp] theorem negT_C (r : R) : negT (C r) = C r := by
  rw [AlgHom.apply_laurentPolynomial_C, C_eq_algebraMap]

theorem negT_T_one : negT (T 1 : R[T;T⁻¹]) = -T 1 := by
  simp [negT]

/-- `Tⁿ` goes to `(-1)ⁿ Tⁿ`. -/
@[simp] theorem negT_T (n : ℤ) :
    negT (T n : R[T;T⁻¹]) = (n.negOnePow : ℤ) • T n := by
  have h' := AlgHom.apply_laurentPolynomial_T_of_apply_T_one (φ := AlgHom.id R R[T;T⁻¹])
    (u := (isUnit_T (R := R) 1).unit) (by simp) n
  rw [AlgHom.id_apply] at h'
  rw [AlgHom.apply_laurentPolynomial_T_of_apply_T_one (φ := negT)
    (u := -(isUnit_T (R := R) 1).unit) (by simp [negT_T_one]) n]
  rcases Int.even_or_odd n with hn | hn
  · rw [hn.neg_zpow, Int.negOnePow_even n hn, ← h', Units.val_one, one_smul]
  · rw [hn.neg_zpow, Int.negOnePow_odd n hn, Units.val_neg, ← h', Units.val_neg, Units.val_one,
      neg_one_smul]

/-- The substitution multiplies the coefficient of `Tⁿ` by `(-1)ⁿ`. -/
@[simp] theorem coeff_negT (p : R[T;T⁻¹]) (n : ℤ) :
    (negT p).coeff n = (-1 : R) ^ n.natAbs * p.coeff n := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | C_mul_T k r =>
    rw [map_mul, negT_C, negT_T, mul_smul_comm, ← single_eq_C_mul_T,
      AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [h, ← Int.cast_smul_eq_zsmul R, Int.coe_negOnePow, smul_eq_mul]
    · simp

/-- Two algebra homomorphisms out of `R[T;T⁻¹]` whose values at `T` differ by a sign differ by the
substitution `T ↦ -T`. -/
theorem algHom_negT_of_map_T_eq_neg {A : Type*} [Ring A] [Algebra R A]
    {φ ψ : R[T;T⁻¹] →ₐ[R] A} (h : φ (T 1) = -ψ (T 1)) (a : R[T;T⁻¹]) : φ a = ψ (negT a) := by
  let u : Aˣ := Units.map (φ : R[T;T⁻¹] →* A) (isUnit_T (R := R) 1).unit
  have h1 := DFunLike.congr_fun (laurentEval_unique (R := R) u φ rfl) a
  have h2 := DFunLike.congr_fun (laurentEval_unique (R := R) u (ψ.comp negT)
    (by
      change ψ (negT (T 1)) = φ (T 1)
      rw [negT_T_one, map_neg, h])) a
  exact h1.trans h2.symm

/-- `T ↦ -T` is an involution. -/
@[simp] theorem negT_negT (a : R[T;T⁻¹]) : negT (negT a) = a :=
  (algHom_negT_of_map_T_eq_neg (φ := AlgHom.id R R[T;T⁻¹]) (ψ := negT)
    (by rw [negT_T_one, neg_neg, AlgHom.id_apply]) a).symm

end Ring

/-- Two ring homomorphisms out of `ℤ[T;T⁻¹]` whose values at `T` differ by a sign differ by the
substitution `T ↦ -T`. -/
theorem map_negT_of_map_T_eq_neg {A : Type*} [Ring A] {φ ψ : ℤ[T;T⁻¹] →+* A}
    (h : φ (T 1) = -ψ (T 1)) (a : ℤ[T;T⁻¹]) : φ a = ψ (negT a) :=
  algHom_negT_of_map_T_eq_neg (φ := φ.toIntAlgHom) (ψ := ψ.toIntAlgHom) h a

end LaurentPolynomial
