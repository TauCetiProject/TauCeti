/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Polynomial.Laurent.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# Fraction rings of Laurent polynomials

`LaurentPolynomial.fractionGenericUnit` is the image of the Laurent variable as a unit of the
fraction field of `ℤ[v, v⁻¹]`. Its value is characterized by
`LaurentPolynomial.val_fractionGenericUnit`. It is not a root of unity, so every `1 - v ^ n` with
`n ≠ 0` is a unit of the fraction field.

Let `R` be a commutative ring. The involution `T ↦ T⁻¹` of `R[T;T⁻¹]` (Mathlib's
`LaurentPolynomial.invert`) extends to every ring of fractions `K` of `R[T;T⁻¹]`, and so does the
rescaling `T ↦ c T` by a unit `c` of `R` (`LaurentPolynomial.rescale`).

## Main definitions

* `LaurentPolynomial.fractionGenericUnit`: the generic unit `v` in the fraction field.
* `TauCeti.laurentFractionInvert`: the automorphism `T ↦ T⁻¹` of `K`.
* `TauCeti.laurentFractionRescale`: the automorphism `T ↦ c T` of `K`.

## Main results

* `LaurentPolynomial.isUnit_one_sub_fractionGenericUnit_pow`: `1 - v ^ n` is a unit for `n ≠ 0`.
* `TauCeti.laurentFractionInvert_symm`, `TauCeti.laurentFractionInvert_laurentFractionInvert`: the
  automorphism `T ↦ T⁻¹` is its own inverse.
* `TauCeti.laurentFractionRescale_one`, `TauCeti.laurentFractionRescale_laurentFractionRescale`,
  `TauCeti.laurentFractionRescale_symm`: the automorphisms `T ↦ c T` compose by multiplication of
  the units, and the inverse of `T ↦ c T` is `T ↦ c⁻¹ T`.
-/

public section

namespace LaurentPolynomial

/-- The generic parameter `v` of `ℤ[v, v⁻¹]`, as a unit of the fraction field `ℚ(v)`. -/
noncomputable def fractionGenericUnit : (FractionRing (LaurentPolynomial ℤ))ˣ :=
  Units.map (algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ)) :
    LaurentPolynomial ℤ →* FractionRing (LaurentPolynomial ℤ)) (LaurentPolynomial.genericUnit ℤ)

/-- The value of `fractionGenericUnit` is the image of the generic unit `v`. -/
@[simp]
theorem val_fractionGenericUnit :
    (fractionGenericUnit : FractionRing (LaurentPolynomial ℤ)) =
      algebraMap (LaurentPolynomial ℤ) (FractionRing (LaurentPolynomial ℤ))
        (LaurentPolynomial.genericUnit ℤ) := by
  rw [fractionGenericUnit, Units.coe_map, MonoidHom.coe_ofClass]

/-- In the fraction field `ℚ(v)` every `1 - v ^ n` with `n ≠ 0` is a unit. -/
theorem isUnit_one_sub_fractionGenericUnit_pow {n : ℕ} (hn : n ≠ 0) :
    IsUnit (1 - (fractionGenericUnit : FractionRing (LaurentPolynomial ℤ)) ^ n) := by
  have h : (1 - (genericUnit ℤ : LaurentPolynomial ℤ) ^ n) ≠ 0 := by
    simpa [T_pow] using T_sub_T_ne_zero (R := ℤ) (m := 0) (n := n) (by omega)
  simpa only [isUnit_iff_ne_zero, val_fractionGenericUnit, map_sub, map_one, map_pow] using
    (map_ne_zero_iff _ (IsFractionRing.injective (LaurentPolynomial ℤ)
      (FractionRing (LaurentPolynomial ℤ)))).2 h

end LaurentPolynomial

namespace TauCeti

open LaurentPolynomial

variable (R : Type*) [CommRing R] (K : Type*) [CommRing K] [Algebra R[T;T⁻¹] K]
  [IsFractionRing R[T;T⁻¹] K]

/-- The automorphism `T ↦ T⁻¹` of a ring of fractions `K` of `R[T;T⁻¹]`. -/
noncomputable def laurentFractionInvert : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (invert : R[T;T⁻¹] ≃ₐ[R] R[T;T⁻¹]).toRingEquiv

variable {R} in
/-- On Laurent polynomials, the automorphism `T ↦ T⁻¹` of `K` is `LaurentPolynomial.invert`. -/
@[simp]
theorem laurentFractionInvert_algebraMap (p : R[T;T⁻¹]) :
    laurentFractionInvert R K (algebraMap R[T;T⁻¹] K p) = algebraMap R[T;T⁻¹] K (invert p) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ p

/-- The automorphism `T ↦ T⁻¹` of `K` is its own inverse. -/
@[simp]
theorem laurentFractionInvert_symm :
    (laurentFractionInvert R K).symm = laurentFractionInvert R K := by
  rw [laurentFractionInvert, IsFractionRing.ringEquivOfRingEquiv_symm, AlgEquiv.toRingEquiv_symm,
    invert_symm]

/-- `T ↦ T⁻¹` is an involution of a ring of fractions of `R[T;T⁻¹]`. -/
@[simp]
theorem laurentFractionInvert_laurentFractionInvert (x : K) :
    laurentFractionInvert R K (laurentFractionInvert R K x) = x := by
  simpa only [laurentFractionInvert_symm] using (laurentFractionInvert R K).symm_apply_apply x

/-- `T ↦ T⁻¹` is an involution of a ring of fractions of `R[T;T⁻¹]`, as a statement on functions. -/
theorem laurentFractionInvert_involutive : Function.Involutive (laurentFractionInvert R K) :=
  laurentFractionInvert_laurentFractionInvert R K

variable {R}

/-- The automorphism `T ↦ c T` of a ring of fractions `K` of `R[T;T⁻¹]`, for a unit `c` of `R`. -/
noncomputable def laurentFractionRescale (c : Rˣ) : K ≃+* K :=
  IsFractionRing.ringEquivOfRingEquiv (rescaleEquiv c).toRingEquiv

/-- On Laurent polynomials, the automorphism `T ↦ c T` of `K` is `LaurentPolynomial.rescale`. -/
@[simp]
theorem laurentFractionRescale_algebraMap (c : Rˣ) (p : R[T;T⁻¹]) :
    laurentFractionRescale K c (algebraMap R[T;T⁻¹] K p) =
      algebraMap R[T;T⁻¹] K (rescale R c p) := by
  rw [laurentFractionRescale, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    AlgEquiv.coe_toRingEquiv, rescaleEquiv_apply]

/-- The automorphism `T ↦ 1 T` of `K` is the identity. -/
@[simp]
theorem laurentFractionRescale_one : laurentFractionRescale K (1 : Rˣ) = RingEquiv.refl K := by
  refine RingEquiv.toRingHom_injective
    (IsLocalization.ringHom_ext (nonZeroDivisors R[T;T⁻¹]) (RingHom.ext fun p => ?_))
  simp

/-- The automorphism `T ↦ d T` of `K` followed by `T ↦ c T` is `T ↦ (c d) T`. -/
@[simp]
theorem laurentFractionRescale_laurentFractionRescale (c d : Rˣ) (x : K) :
    laurentFractionRescale K c (laurentFractionRescale K d x) =
      laurentFractionRescale K (c * d) x := by
  have h : (laurentFractionRescale K c : K →+* K).comp (laurentFractionRescale K d : K →+* K) =
      laurentFractionRescale K (c * d) :=
    IsLocalization.ringHom_ext (nonZeroDivisors R[T;T⁻¹]) (RingHom.ext fun p => by simp)
  exact DFunLike.congr_fun h x

/-- The inverse of the automorphism `T ↦ c T` of `K` is `T ↦ c⁻¹ T`. -/
@[simp]
theorem laurentFractionRescale_symm (c : Rˣ) :
    (laurentFractionRescale K c).symm = laurentFractionRescale K c⁻¹ := by
  rw [laurentFractionRescale, IsFractionRing.ringEquivOfRingEquiv_symm, AlgEquiv.toRingEquiv_symm,
    laurentFractionRescale, map_inv, AlgEquiv.aut_inv]

end TauCeti
