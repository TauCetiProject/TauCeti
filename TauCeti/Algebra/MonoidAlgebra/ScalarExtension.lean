/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import TauCeti.Algebra.MonoidAlgebra.Basis
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi

/-!
# Scalar extension of a free module on a set

The coefficient map `R[X] → S[X]` exhibits the latter as scalar extension along `R → S`,
without requiring a multiplication on `X`. It preserves the coefficient sum, so it also
maps the sum-zero submodules used in permutation representations into one another. For a monoid
`X` it is the algebra map `MonoidAlgebra.mapAlgHom X (Algebra.ofId R S)`
(`TauCeti.isBaseChange_mapAlgHom_ofId`). In the other direction, for an arbitrary, possibly
noncommutative, monoid `X` the `S`-algebra map `S[X] → S ⊗[R] R[X]`, `x ↦ 1 ⊗ x`
(`TauCeti.monoidAlgebraToScalarTensor`) sends the image of `v ∈ R[X]` to `1 ⊗ v`; Mathlib's
`MonoidAlgebra.scalarTensorEquiv` covers only commutative monoids.

The construction uses Mathlib's `Finsupp.mapRange.linearMap` and `IsBaseChange.finsuppPow`.
-/

public noncomputable section

namespace TauCeti

section ScalarMap

variable (R S : Type*) [CommSemiring R] [Semiring S] [Algebra R S] (X : Type*)

/-- Extend every coefficient along `R → S` in the free module on `X`. -/
def monoidAlgebraScalarMap : MonoidAlgebra R X →ₗ[R] MonoidAlgebra S X :=
  (MonoidAlgebra.coeffLinearEquiv R).symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap (Algebra.linearMap R S) ∘ₗ
      (MonoidAlgebra.coeffLinearEquiv R).toLinearMap

/-- The coefficients of scalar extension are the images of the original coefficients. -/
@[simp]
theorem coeff_monoidAlgebraScalarMap (v : MonoidAlgebra R X) (x : X) :
    (monoidAlgebraScalarMap R S X v).coeff x = algebraMap R S (v.coeff x) := by
  simp [monoidAlgebraScalarMap]

/-- Scalar extension sends a basis vector to the same basis vector with extended coefficient. -/
@[simp]
theorem monoidAlgebraScalarMap_single (x : X) (r : R) :
    monoidAlgebraScalarMap R S X (MonoidAlgebra.single x r) =
      MonoidAlgebra.single x (algebraMap R S r) := by
  classical
  ext y
  by_cases h : x = y <;> simp [h]

/-- Scalar extension preserves augmentation, that is, the sum of all coefficients. -/
@[simp]
theorem sumCoords_monoidAlgebraScalarMap (v : MonoidAlgebra R X) :
    (MonoidAlgebra.basis X S).sumCoords (monoidAlgebraScalarMap R S X v) =
      algebraMap R S ((MonoidAlgebra.basis X R).sumCoords v) := by
  simp only [Module.Basis.coe_sumCoords, MonoidAlgebra.basis_repr]
  -- Unfold the coefficient equivalences and `Finsupp.mapRange.linearMap` in the scalar map
  -- definition to expose `mapRange`; the pointwise coefficient lemma does not rewrite the sum.
  change (Finsupp.mapRange (algebraMap R S) (map_zero _) v.coeff).sum (fun _ => id) =
    algebraMap R S (v.coeff.sum fun _ => id)
  rw [Finsupp.sum_mapRange_index (fun _ => rfl)]
  exact (map_finsuppSum (algebraMap R S) v.coeff (fun _ => id)).symm

end ScalarMap

variable (R S : Type*) [CommSemiring R] [CommSemiring S] [Algebra R S] (X : Type*)

/-- The free module on `X` commutes with extension of scalars. -/
theorem isBaseChange_monoidAlgebraScalarMap : IsBaseChange S (monoidAlgebraScalarMap R S X) := by
  have h := (IsBaseChange.linearMap R S).finsuppPow X
  exact (IsBaseChange.iff_of_equiv_comm
    (MonoidAlgebra.coeffLinearEquiv R).symm
    (MonoidAlgebra.coeffLinearEquiv S).symm
    (LinearMap.ext fun v => by simp [monoidAlgebraScalarMap])).mp h

/-- The coefficient map `R[M] → S[M]` of a monoid algebra, as an `R`-algebra map, exhibits `S[M]`
as the base change `S ⊗[R] R[M]`. -/
theorem isBaseChange_mapAlgHom_ofId [Monoid X] :
    IsBaseChange S (MonoidAlgebra.mapAlgHom X (Algebra.ofId R S)).toLinearMap := by
  convert isBaseChange_monoidAlgebraScalarMap R S X using 1
  ext
  simp

section ToScalarTensor

variable [Monoid X]

open TensorProduct in
/-- The `S`-algebra map `S[X] → S ⊗[R] R[X]` sending `x ∈ X` to `1 ⊗ x`, for an arbitrary,
possibly noncommutative, monoid `X`. On the image of the coefficient map `R[X] → S[X]` it is
`v ↦ 1 ⊗ v` (`TauCeti.monoidAlgebraToScalarTensor_mapRingHom`). -/
def monoidAlgebraToScalarTensor : MonoidAlgebra S X →ₐ[S] S ⊗[R] MonoidAlgebra R X :=
  MonoidAlgebra.lift S (S ⊗[R] MonoidAlgebra R X) X
    (Algebra.TensorProduct.includeRight.toMonoidHom.comp (MonoidAlgebra.of R X))

open TensorProduct in
/-- `monoidAlgebraToScalarTensor` sends the basis vector `x` with coefficient `s` to
`s ⊗ x`. -/
@[simp]
theorem monoidAlgebraToScalarTensor_single (x : X) (s : S) :
    monoidAlgebraToScalarTensor R S X (MonoidAlgebra.single x s) =
      s ⊗ₜ MonoidAlgebra.single x 1 := by
  simp [monoidAlgebraToScalarTensor, Algebra.smul_def]

open TensorProduct in
/-- `monoidAlgebraToScalarTensor` sends the image of `v ∈ R[X]` under the coefficient map
`R[X] → S[X]` to `1 ⊗ v`. -/
@[simp]
theorem monoidAlgebraToScalarTensor_mapRingHom (v : MonoidAlgebra R X) :
    monoidAlgebraToScalarTensor R S X (MonoidAlgebra.mapRingHom X (algebraMap R S) v) =
      1 ⊗ₜ v := by
  induction v using MonoidAlgebra.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, hv, hw, tmul_add]
  | single x r =>
    rw [MonoidAlgebra.mapRingHom_single, monoidAlgebraToScalarTensor_single,
      Algebra.algebraMap_eq_smul_one, smul_tmul, MonoidAlgebra.smul_single', mul_one]

end ToScalarTensor

end TauCeti
