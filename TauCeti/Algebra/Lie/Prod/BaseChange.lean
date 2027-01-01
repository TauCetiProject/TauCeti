/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import TauCeti.Algebra.Lie.BaseChange.Hom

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

/-- The comparison map for products is the pair of the extended projections. -/
theorem prodRight_apply (x : A ⊗[R] (L × M)) :
    TensorProduct.prodRight R A A L M x =
      ((LieHom.fst R L M).baseChange A x, (LieHom.snd R L M).baseChange A x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => simp only [map_add, hx, hy, Prod.mk_add_mk]

/-- **Extension of scalars commutes with products of two Lie algebras.** -/
def baseChangeEquiv : A ⊗[R] (L × M) ≃ₗ⁅A⁆ (A ⊗[R] L) × (A ⊗[R] M) where
  __ := TensorProduct.prodRight R A A L M
  map_lie' {x y} := by simp [prodRight_apply]

@[simp]
theorem toLinearEquiv_baseChangeEquiv :
    (baseChangeEquiv R A L M).toLinearEquiv = TensorProduct.prodRight R A A L M :=
  (rfl)

/-- The components of the comparison are the extensions of the two projections. -/
theorem baseChangeEquiv_apply (x : A ⊗[R] (L × M)) :
    baseChangeEquiv R A L M x =
      ((LieHom.fst R L M).baseChange A x, (LieHom.snd R L M).baseChange A x) :=
  prodRight_apply R A L M x

@[simp]
theorem baseChangeEquiv_tmul (a : A) (x : L × M) :
    baseChangeEquiv R A L M (a ⊗ₜ[R] x) = (a ⊗ₜ[R] x.1, a ⊗ₜ[R] x.2) :=
  (rfl)

/-- The inverse comparison on the first factor is the extension of the inclusion of `L`. -/
@[simp]
theorem baseChangeEquiv_symm_inl (x : A ⊗[R] L) :
    (baseChangeEquiv R A L M).symm (x, 0) = (LieHom.inl R L M).baseChange A x := by
  rw [LieEquiv.symm_apply_eq]
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy, Prod.mk_add_mk, add_zero]

/-- The inverse comparison on the second factor is the extension of the inclusion of `M`. -/
@[simp]
theorem baseChangeEquiv_symm_inr (x : A ⊗[R] M) :
    (baseChangeEquiv R A L M).symm (0, x) = (LieHom.inr R L M).baseChange A x := by
  rw [LieEquiv.symm_apply_eq]
  induction x using TensorProduct.inductionOn with
  | tmul a x => simp
  | add x y hx hy => rw [map_add, map_add, ← hx, ← hy, Prod.mk_add_mk, add_zero]

end LieAlgebra.Prod
