/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# Inversion on fraction fields of Laurent polynomials

Let `R` be a commutative ring. The involution `T ↦ T⁻¹` of `R[T;T⁻¹]` (Mathlib's
`LaurentPolynomial.invert`) extends to every fraction field `K` of `R[T;T⁻¹]`. A Laurent polynomial
that is fixed by `T ↦ T⁻¹` and has no positive exponents is a constant.

## Main definitions

* `TauCeti.laurentFractionInvert`: the automorphism `T ↦ T⁻¹` of `K`.

## Main results

* `TauCeti.laurentFractionInvert_laurentFractionInvert`: it is an involution.
* `LaurentPolynomial.eq_C_of_invert_eq_self_of_coeff_eq_zero`: the statement on constants.
-/

public section

open LaurentPolynomial

/-- A Laurent polynomial that is fixed by `T ↦ T⁻¹` and has no positive exponents is a constant. -/
theorem LaurentPolynomial.eq_C_of_invert_eq_self_of_coeff_eq_zero {R : Type*} [CommSemiring R]
    {p : R[T;T⁻¹]} (hp : invert p = p) (h : ∀ n, 0 < n → p.coeff n = 0) : p = C (p.coeff 0) := by
  ext n
  rw [C_apply]
  split_ifs with hn
  · rw [hn]
  · rcases lt_or_gt_of_ne hn with hn | hn
    · rw [← hp, invert_apply, h _ (by omega)]
    · exact h _ hn

namespace TauCeti

variable (R : Type*) [CommRing R] (K : Type*) [Field K] [Algebra R[T;T⁻¹] K]
  [IsFractionRing R[T;T⁻¹] K]

/-- The automorphism `T ↦ T⁻¹` of a fraction field `K` of `R[T;T⁻¹]`. -/
noncomputable def laurentFractionInvert : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingEquiv

variable {R} in
/-- On Laurent polynomials, the automorphism `T ↦ T⁻¹` of `K` is `LaurentPolynomial.invert`. -/
@[simp]
theorem laurentFractionInvert_algebraMap (p : R[T;T⁻¹]) :
    laurentFractionInvert R K (algebraMap R[T;T⁻¹] K p) = algebraMap R[T;T⁻¹] K (invert p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

/-- `T ↦ T⁻¹` is an involution of a fraction field of `R[T;T⁻¹]`. -/
@[simp]
theorem laurentFractionInvert_laurentFractionInvert (x : K) :
    laurentFractionInvert R K (laurentFractionInvert R K x) = x := by
  obtain ⟨p, q, -, rfl⟩ := IsFractionRing.div_surjective (A := R[T;T⁻¹]) x
  simp [involutive_invert _]

/-- `T ↦ T⁻¹` is an involution of a fraction field of `R[T;T⁻¹]`, as a statement on functions. -/
theorem laurentFractionInvert_involutive : Function.Involutive (laurentFractionInvert R K) :=
  laurentFractionInvert_laurentFractionInvert R K

/-- The automorphism `T ↦ T⁻¹` of `K` is its own inverse. -/
@[simp]
theorem laurentFractionInvert_symm :
    (laurentFractionInvert R K).symm = laurentFractionInvert R K :=
  RingEquiv.ext fun x ↦ (RingEquiv.symm_apply_eq _).2
    (laurentFractionInvert_laurentFractionInvert R K x).symm

end TauCeti
