/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.LinearAlgebra.TensorProduct.Prod

/-!
# Extension of scalars of a product of two Lie algebras

The comparison `A ⊗ (L × M) ≃ (A ⊗ L) × (A ⊗ M)` respects brackets. In particular the
complexification of a product of two real Lie algebras is the product of the complexifications.
The two Lie algebras may live in different universes; for a finite family in one universe see
`LieAlgebra.Pi.baseChangeEquiv`.

## Main definitions

* `LieAlgebra.Prod.baseChangeEquiv`: the isomorphism `A ⊗ (L × M) ≃ₗ⁅A⁆ (A ⊗ L) × (A ⊗ M)`.
-/

public noncomputable section

open scoped TensorProduct

namespace LieAlgebra.Prod

variable (R A L M : Type*) [CommRing R] [CommRing A] [Algebra R A]
  [LieRing L] [LieAlgebra R L] [LieRing M] [LieAlgebra R M]

private theorem prodRight_apply (x : A ⊗[R] (L × M)) :
    TensorProduct.prodRight R A A L M x =
      ((LieHom.fst R L M).baseChange A x, (LieHom.snd R L M).baseChange A x) := by
  have h := TensorProduct.prodRight_lTensor_prod A (LinearMap.fst R L M) (LinearMap.snd R L M) x
  rw [LinearMap.prod_fst_snd, LinearMap.lTensor_id, LinearMap.id_apply] at h
  simp only [← LieHom.coe_toLinearMap, LieHom.coe_baseChange, LinearMap.baseChange_eq_lTensor]
  -- The underlying linear maps of the projections of Lie algebras are the linear projections.
  exact h

/-- **Extension of scalars commutes with products of two Lie algebras.** -/
def baseChangeEquiv : A ⊗[R] (L × M) ≃ₗ⁅A⁆ (A ⊗[R] L) × (A ⊗[R] M) where
  __ := TensorProduct.prodRight R A A L M
  map_lie' {x y} := by simp [prodRight_apply]

@[simp]
theorem toLinearEquiv_baseChangeEquiv :
    (baseChangeEquiv R A L M).toLinearEquiv = TensorProduct.prodRight R A A L M :=
  (rfl)

@[simp]
theorem baseChangeEquiv_tmul (a : A) (x : L × M) :
    baseChangeEquiv R A L M (a ⊗ₜ[R] x) = (a ⊗ₜ[R] x.1, a ⊗ₜ[R] x.2) :=
  (rfl)

@[simp]
theorem baseChangeEquiv_symm_tmul (a : A) (x : L) (y : M) :
    (baseChangeEquiv R A L M).symm (a ⊗ₜ[R] x, a ⊗ₜ[R] y) = a ⊗ₜ[R] (x, y) := by
  rw [LieEquiv.symm_apply_eq, baseChangeEquiv_tmul]

/-- The components of the comparison are the extensions of the two projections. -/
@[simp]
theorem baseChangeEquiv_apply (x : A ⊗[R] (L × M)) :
    baseChangeEquiv R A L M x =
      ((LieHom.fst R L M).baseChange A x, (LieHom.snd R L M).baseChange A x) :=
  prodRight_apply R A L M x

/-- The inverse comparison is the sum of the extensions of the two inclusions. -/
theorem baseChangeEquiv_symm_apply (x : A ⊗[R] L) (y : A ⊗[R] M) :
    (baseChangeEquiv R A L M).symm (x, y) =
      (LieHom.inl R L M).baseChange A x + (LieHom.inr R L M).baseChange A y := by
  have h := TensorProduct.lTensor_coprod_prodRight_symm A (LinearMap.inl R L M)
    (LinearMap.inr R L M) x y
  rw [LinearMap.coprod_inl_inr, LinearMap.lTensor_id, LinearMap.id_apply] at h
  rw [LieEquiv.symm_apply_eq, ← LieEquiv.coe_toLinearEquiv, toLinearEquiv_baseChangeEquiv,
    ← LinearEquiv.symm_apply_eq]
  simp only [← LieHom.coe_toLinearMap, LieHom.coe_baseChange, LinearMap.baseChange_eq_lTensor]
  -- The underlying linear maps of the inclusions of Lie algebras are the linear inclusions.
  exact h

/-- The inverse comparison on the first factor is the extension of the inclusion of `L`. -/
@[simp]
theorem baseChangeEquiv_symm_inl (x : A ⊗[R] L) :
    (baseChangeEquiv R A L M).symm (x, 0) = (LieHom.inl R L M).baseChange A x := by
  rw [baseChangeEquiv_symm_apply, map_zero, add_zero]

/-- The inverse comparison on the second factor is the extension of the inclusion of `M`. -/
@[simp]
theorem baseChangeEquiv_symm_inr (y : A ⊗[R] M) :
    (baseChangeEquiv R A L M).symm (0, y) = (LieHom.inr R L M).baseChange A y := by
  rw [baseChangeEquiv_symm_apply, map_zero, zero_add]

end LieAlgebra.Prod
