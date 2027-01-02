/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.FractionRing
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic

/-!
# The parameter `v` in the field of fractions of `ℤ[v, v⁻¹]`

Let `K` be a field of fractions of `ℤ[v, v⁻¹]`, for instance `ℚ(v)`. The automorphism
`TauCeti.laurentFractionInvert ℤ K` inverts `TauCeti.laurentParameter K`, the image of `v` in `K`,
and it is the only ring endomorphism of `K` which does so.

## Main results

* `TauCeti.laurentFractionInvert_laurentParameter`: the automorphism inverts `v`.
  `TauCeti.toRingHom_laurentFractionInvert_laurentParameter` and
  `TauCeti.toRingHom_laurentFractionInvert_involutive` are this statement and the involutivity for
  the underlying ring homomorphism.
* `TauCeti.eq_laurentFractionInvert`: it is the only ring endomorphism of `K` which inverts `v`.
-/

public section

open LaurentPolynomial

namespace TauCeti

variable {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] [IsFractionRing ℤ[T;T⁻¹] K]

variable (K) in
/-- The automorphism `v ↦ v⁻¹` of the field of fractions `K` of `ℤ[v, v⁻¹]` inverts the image of
`v`. -/
@[simp]
theorem laurentFractionInvert_laurentParameter :
    laurentFractionInvert ℤ K (laurentParameter K) = (laurentParameter K)⁻¹ := by
  rw [laurentParameter_def, laurentFractionInvert_algebraMap, invert_T,
    algebraMap_T_eq_laurentParameter_zpow, zpow_neg_one, laurentParameter_def]

variable (K) in
/-- The value at `v` of `laurentFractionInvert ℤ K` as a ring homomorphism. This is the form of the
hypothesis on `σ` in statements about ring endomorphisms `σ` of `K` which invert `v`. -/
theorem toRingHom_laurentFractionInvert_laurentParameter :
    (laurentFractionInvert ℤ K : K →+* K) (laurentParameter K) = (laurentParameter K)⁻¹ := by
  rw [RingHom.coe_coe, laurentFractionInvert_laurentParameter]

variable (K) in
/-- As a ring homomorphism, `laurentFractionInvert ℤ K` is an involution. -/
theorem toRingHom_laurentFractionInvert_involutive :
    Function.Involutive (laurentFractionInvert ℤ K : K →+* K) := by
  rw [RingHom.coe_coe]
  exact laurentFractionInvert_involutive ℤ K

/-- A ring endomorphism of the field of fractions `K` of `ℤ[v, v⁻¹]` which inverts `v` is the
automorphism `laurentFractionInvert ℤ K`. -/
theorem eq_laurentFractionInvert {σ : K →+* K}
    (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹) :
    σ = (laurentFractionInvert ℤ K : K →+* K) :=
  IsLocalization.ringHom_ext (nonZeroDivisors ℤ[T;T⁻¹]) <| RingHom.ext fun a => by
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.coe_coe, laurentFractionInvert_algebraMap,
      map_algebraMap_laurentPolynomial_int hσ]

end TauCeti
