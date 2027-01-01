/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.FieldTheory.FinTrdeg
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# The function field of an affine curve

A domain `A` of finite type over a field `k` has Krull dimension the transcendence degree over `k`
of its fraction field `K`. So `K` is an algebraic function field of one variable over `k` exactly
when `A` has dimension one. If `A` is only known to have dimension at most one, it is enough that
`K` contains an element transcendental over `k`.

## Main results

* `TauCeti.isFunctionField_iff_ringKrullDim_eq_one`: the fraction field of a domain of finite type
  over `k` is a function field of one variable exactly when the domain has dimension one.
* `TauCeti.IsFunctionField.of_ringKrullDim_le_one`: dimension at most one is enough when the
  fraction field contains an element transcendental over `k`.
-/

public section

namespace TauCeti

/-- The fraction field `K` of a domain `A` of finite type over a field `k` is a function field of
one variable over `k` exactly when `A` has Krull dimension one. -/
theorem isFunctionField_iff_ringKrullDim_eq_one {k : Type*} (A : Type*) {K : Type*} [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K] [Algebra A K]
    [IsScalarTower k A K] [IsFractionRing A K] :
    IsFunctionField k K ↔ ringKrullDim A = 1 := by
  have : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType k K := .comp k A K
  rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A K, isFunctionField_iff_trdeg_eq_one,
    ← Cardinal.toNat_eq_one]
  norm_cast

/-- The fraction field `K` of a domain `A` of finite type over `k` and of dimension at most one is
an algebraic function field of one variable over `k`, as soon as it contains an element
transcendental over `k`. -/
theorem IsFunctionField.of_ringKrullDim_le_one {k : Type*} (A : Type*) {K : Type*} [Field k]
    [CommRing A] [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K] [Algebra A K]
    [IsScalarTower k A K] [IsFractionRing A K] (hA : ringKrullDim A ≤ 1) {x : K}
    (hx : Transcendental k x) : IsFunctionField k K := by
  have : Algebra.EssFiniteType A K := .of_isLocalization K (nonZeroDivisors A)
  have : Algebra.EssFiniteType k K := .comp k A K
  refine .of_algHom_of_trdeg_le_one (AlgHom.id k K) ?_ hx
  rw [ringKrullDim_eq_toNat_trdeg_of_isFractionRing k A K] at hA
  rw [← Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0 k K)]
  exact_mod_cast hA

end TauCeti
