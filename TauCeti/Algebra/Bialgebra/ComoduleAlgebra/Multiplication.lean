/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule

/-!
# Multiplication of a comodule algebra as a morphism of comodules

The coaction of a comodule algebra `A` over a bialgebra `H` is multiplicative. Equivalently, the
multiplication `A ⊗ A → A` is a morphism of comodules from the tensor square of `A` with its
diagonal coaction. Neither `A` nor `H` has to be commutative.

## Main declarations

* `TauCeti.ComoduleAlgebra.mulHom`: the multiplication as a morphism of comodules. For `A = H` it
  is the multiplication of `H` as a morphism from the tensor square of the regular comodule.
* `TauCeti.IsRightComoduleAlgebra.mulHom`: the same for a coaction which is not bundled with `A`.
-/

public section

open scoped TensorProduct

namespace TauCeti.ComoduleAlgebra

attribute [local instance] Comodule.tensor

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A]
  [Algebra R A] [ComoduleAlgebra R H A]

variable (R H A) in
/-- Multiplication in a comodule algebra is a morphism of comodules from the tensor square with its
diagonal coaction. -/
noncomputable def mulHom : Comodule.Hom R H (A ⊗[R] A) A where
  toLinearMap := LinearMap.mul' R A
  map_coact := by
    have h : TensorProduct.lift (Algebra.lsmul R R A).toLinearMap = LinearMap.mul' R A :=
      TensorProduct.ext' fun a b ↦ by simp
    refine TensorProduct.ext' fun a b ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Comodule.tensor_coact, LinearMap.mul'_apply,
      ← smul_eq_mul, IsRelativeHopfModule.coact_smul, h, LinearMap.rTensor_def]

variable (R H A) in
/-- The underlying linear map of `mulHom` is the multiplication map. -/
@[simp]
theorem mulHom_toLinearMap : (mulHom R H A).toLinearMap = LinearMap.mul' R A := (rfl)

/-- `mulHom` sends a pure tensor to the product of its factors. -/
@[simp]
theorem mulHom_tmul (a b : A) : mulHom R H A (a ⊗ₜ[R] b) = a * b := by
  rw [← Comodule.Hom.coe_toLinearMap, mulHom_toLinearMap, LinearMap.mul'_apply]

end TauCeti.ComoduleAlgebra

namespace TauCeti.IsRightComoduleAlgebra

attribute [local instance] Comodule.tensor

variable {R H A : Type*} [CommSemiring R] [Semiring H] [Bialgebra R H] [Semiring A]
  [Algebra R A] {ρ : Comodule R H A}

/-- The multiplication as a morphism of comodules, for a coaction which makes `A` a comodule algebra
but is not bundled with `A`. See `TauCeti.ComoduleAlgebra.mulHom` for the bundled form. -/
noncomputable def mulHom (hA : IsRightComoduleAlgebra ρ) : Comodule.Hom R H (A ⊗[R] A) A where
  toLinearMap := LinearMap.mul' R A
  map_coact := by
    obtain ⟨_, rfl⟩ : ∃ c : ComoduleAlgebra R H A, c.toComodule = ρ :=
      ⟨_, hA.toComoduleAlgebra_toComodule⟩
    exact (ComoduleAlgebra.mulHom R H A).map_coact

/-- The underlying linear map of `mulHom` is the multiplication map. -/
@[simp]
theorem mulHom_toLinearMap (hA : IsRightComoduleAlgebra ρ) :
    hA.mulHom.toLinearMap = LinearMap.mul' R A := (rfl)

/-- `mulHom` sends a pure tensor to the product of its factors. -/
@[simp]
theorem mulHom_tmul (hA : IsRightComoduleAlgebra ρ) (a b : A) :
    hA.mulHom (a ⊗ₜ[R] b) = a * b := by
  rw [← Comodule.Hom.coe_toLinearMap, mulHom_toLinearMap, LinearMap.mul'_apply]

end TauCeti.IsRightComoduleAlgebra
