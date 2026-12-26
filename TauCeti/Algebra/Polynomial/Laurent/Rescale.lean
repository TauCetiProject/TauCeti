/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.Algebra.Polynomial.Laurent.Basic

import TauCeti.Algebra.Ring.NegOnePow

/-!
# Homomorphisms of Laurent polynomials whose values at `T` are proportional

Let `φ` and `ψ` be algebra homomorphisms out of `R[T;T⁻¹]` with `φ(T) = c ψ(T)` for a unit `c` of
`R`. Then `φ` is `ψ` after the rescaling `T ↦ c T`, `LaurentPolynomial.rescale R c`. For `c = -1`
this holds for ring homomorphisms out of `ℤ[T;T⁻¹]`.

The rescaling `T ↦ c T` extends to every ring of fractions of `R[T;T⁻¹]`.

## Main definitions

* `TauCeti.laurentFractionRescale`: the automorphism `T ↦ c T` of a ring of fractions of
  `R[T;T⁻¹]`.

## Main results

* `LaurentPolynomial.rescale_neg_one_T`: `T ↦ -T` multiplies `Tⁿ` by the sign `(-1)ⁿ`.
* `LaurentPolynomial.apply_eq_apply_rescale_of_map_T_eq_smul`,
  `LaurentPolynomial.apply_eq_apply_rescale_neg_one_of_map_T_eq_neg`: the comparison of two
  homomorphisms.
-/

public section

open TauCeti

namespace LaurentPolynomial

/-- The substitution `T ↦ -T` sends `Tⁿ` to `(-1)ⁿ Tⁿ`, with the sign as an integer. -/
theorem rescale_neg_one_T {R : Type*} [CommRing R] (n : ℤ) :
    rescale R (-1) (T n) = (n.negOnePow : ℤ) • T n := by
  rw [rescale_T, val_neg_one_zpow_eq_negOnePowCast, negOnePowCast_eq_intCast, ← smul_eq_C_mul,
    Int.cast_smul_eq_zsmul]

/-- Two algebra homomorphisms out of `R[T;T⁻¹]` whose values at `T` differ by a unit `c` of `R`
differ by the rescaling `T ↦ c T`. -/
theorem apply_eq_apply_rescale_of_map_T_eq_smul {R A : Type*} [CommSemiring R] [Semiring A]
    [Algebra R A] {φ ψ : R[T;T⁻¹] →ₐ[R] A} {c : Rˣ} (h : φ (T 1) = (c : R) • ψ (T 1))
    (a : R[T;T⁻¹]) :
    φ a = ψ (rescale R c a) := by
  refine DFunLike.congr_fun (LaurentPolynomial.algHom_ext (f := φ) (g := ψ.comp (rescale R c)) ?_) a
  rw [AlgHom.comp_apply, rescale_T, zpow_one, ← smul_eq_C_mul, map_smul, h]

/-- Two ring homomorphisms out of `ℤ[T;T⁻¹]` whose values at `T` differ by a sign differ by the
substitution `T ↦ -T`. -/
theorem apply_eq_apply_rescale_neg_one_of_map_T_eq_neg {A : Type*} [Ring A]
    {φ ψ : ℤ[T;T⁻¹] →+* A} (h : φ (T 1) = -ψ (T 1)) (a : ℤ[T;T⁻¹]) : φ a = ψ (rescale ℤ (-1) a) :=
  apply_eq_apply_rescale_of_map_T_eq_smul (φ := φ.toIntAlgHom) (ψ := ψ.toIntAlgHom) (c := -1)
    (by rw [Units.val_neg, Units.val_one, neg_one_smul]; exact h) a

end LaurentPolynomial

namespace TauCeti

open LaurentPolynomial

variable {R : Type*} [CommRing R] (K : Type*) [CommRing K] [Algebra R[T;T⁻¹] K]
  [IsFractionRing R[T;T⁻¹] K]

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

/-- The inverse of the automorphism `T ↦ c T` of `K` is `T ↦ c⁻¹ T`. -/
@[simp]
theorem laurentFractionRescale_symm (c : Rˣ) :
    (laurentFractionRescale K c).symm = laurentFractionRescale K c⁻¹ := by
  rw [laurentFractionRescale, IsFractionRing.ringEquivOfRingEquiv_symm, AlgEquiv.toRingEquiv_symm,
    laurentFractionRescale, map_inv, AlgEquiv.aut_inv]

end TauCeti
