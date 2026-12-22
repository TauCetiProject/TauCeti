/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Regular
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule

/-!
# Multiplication of a comodule algebra as a morphism of comodules

The coaction of a comodule algebra `A` over a bialgebra `H` is multiplicative. Equivalently, the
multiplication `A ⊗ A → A` is a morphism of comodules from the tensor square of `A` with its
diagonal coaction. Neither `A` nor `H` has to be commutative.

## Main declarations

* `TauCeti.ComoduleAlgebra.mulHom`: the multiplication as a morphism of comodules.
* `TauCeti.ComoduleAlgebra.mulHom_self`: for the regular comodule algebra it is
  `TauCeti.Comodule.Hom.regularMul`.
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
theorem mulHom_toLinearMap : (mulHom R H A).toLinearMap = LinearMap.mul' R A := (rfl)

@[simp]
theorem mulHom_tmul (a b : A) : mulHom R H A (a ⊗ₜ[R] b) = a * b := (rfl)

variable (R H) in
/-- For a bialgebra as a comodule algebra over itself, `mulHom` is `Comodule.Hom.regularMul`. -/
theorem mulHom_self : mulHom R H H = Comodule.Hom.regularMul :=
  Comodule.Hom.ext fun t ↦ by
    induction t with
    | add s t hs ht => rw [map_add, map_add, hs, ht]
    | tmul a b => rw [mulHom_tmul, Comodule.Hom.regularMul_tmul]

end TauCeti.ComoduleAlgebra
