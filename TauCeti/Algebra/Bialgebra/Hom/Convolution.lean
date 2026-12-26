/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.TensorProduct
import TauCeti.Algebra.Coalgebra.Convolution.BaseChange

/-!
# Composition and the convolution product of bialgebra morphisms

Let `C` be a cocommutative bialgebra and `A` a commutative one. The bialgebra morphisms `C → A`
form a commutative monoid under convolution, which is pointwise multiplication of the monoid scheme
morphisms `Spec A → Spec C`. This file records that the operations on such morphisms are monoid
homomorphisms, so that they can be moved through finite products.

## Main definitions

* `BialgHom.convToAlgHom`: the algebra morphism underlying a bialgebra morphism.
* `BialgHom.convPostcomp`: composition with a bialgebra morphism `A → B`.
* `BialgHom.convPrecomp`: composition with a bialgebra morphism `D → C`.
* `BialgHom.convBaseChange`: scalar extension along `R → S`.
-/

public section

open WithConv
open scoped TensorProduct

namespace BialgHom

variable {R A B C D : Type*} [CommSemiring R]
  [CommSemiring A] [Bialgebra R A] [CommSemiring B] [Bialgebra R B]
  [Semiring C] [Bialgebra R C] [Coalgebra.IsCocomm R C]
  [Semiring D] [Bialgebra R D] [Coalgebra.IsCocomm R D]

variable (R C A) in
/-- Forgetting the coalgebra structure, as a homomorphism of convolution monoids. -/
def convToAlgHom : WithConv (C →ₐc[R] A) →* WithConv (C →ₐ[R] A) where
  toFun f := toConv f.ofConv.toAlgHom
  map_one' := toAlgHom_convOne
  map_mul' := toAlgHom_convMul

@[simp]
theorem convToAlgHom_apply (f : WithConv (C →ₐc[R] A)) :
    convToAlgHom R A C f = toConv f.ofConv.toAlgHom := (rfl)

theorem convToAlgHom_injective : Function.Injective (convToAlgHom R A C) := fun _ _ h ↦
  WithConv.ofConv_injective (coe_toAlgHom_injective (WithConv.toConv_injective h))

variable (C) in
/-- Composition with a fixed bialgebra morphism `g : A → B`, as a homomorphism of convolution
monoids. -/
def convPostcomp (g : A →ₐc[R] B) : WithConv (C →ₐc[R] A) →* WithConv (C →ₐc[R] B) where
  toFun f := toConv (g.comp f.ofConv)
  map_one' := by ext; simpa using AlgHomClass.commutes g _
  map_mul' f₁ f₂ := convToAlgHom_injective <| WithConv.ofConv_injective <| by
    rw [map_mul, convToAlgHom_apply, ofConv_toConv, ofConv_toConv, comp_toAlgHom,
      ← ofConv_toConv (f₁ * f₂).ofConv.toAlgHom, toAlgHom_convMul, AlgHom.comp_convMul_distrib]
    simp [comp_toAlgHom]

@[simp]
theorem convPostcomp_apply (g : A →ₐc[R] B) (f : WithConv (C →ₐc[R] A)) :
    convPostcomp C g f = toConv (g.comp f.ofConv) := (rfl)

variable (A) in
/-- Composition with a fixed bialgebra morphism `g : D → C`, as a homomorphism of convolution
monoids. -/
def convPrecomp (g : D →ₐc[R] C) : WithConv (C →ₐc[R] A) →* WithConv (D →ₐc[R] A) where
  toFun f := toConv (f.ofConv.comp g)
  map_one' := by ext; simp
  map_mul' f₁ f₂ := by
    have h (f : WithConv (C →ₐc[R] A)) : (f.ofConv.comp g).toAlgHom.toLinearMap =
        f.ofConv.toAlgHom.toLinearMap.comp g.toCoalgHom.toLinearMap := by ext; simp
    refine convToAlgHom_injective <| WithConv.ofConv_injective <|
      AlgHom.toLinearMap_injective <| WithConv.toConv_injective ?_
    rw [map_mul, AlgHom.toLinearMap_convMul]
    simp only [convToAlgHom_apply, ofConv_toConv, h]
    rw [← ofConv_toConv (f₁ * f₂).ofConv.toAlgHom, toAlgHom_convMul,
      ← ofConv_toConv (AlgHom.toLinearMap _), AlgHom.toLinearMap_convMul,
      LinearMap.convMul_comp_coalgHom_distrib]

@[simp]
theorem convPrecomp_apply (g : D →ₐc[R] C) (f : WithConv (C →ₐc[R] A)) :
    convPrecomp A g f = toConv (f.ofConv.comp g) := (rfl)

variable (A C) in
/-- Scalar extension along `R → S`, as a homomorphism of convolution monoids. -/
noncomputable def convBaseChange (S : Type*) [CommSemiring S] [Algebra R S] :
    WithConv (C →ₐc[R] A) →* WithConv (S ⊗[R] C →ₐc[S] S ⊗[R] A) where
  toFun f := toConv (Bialgebra.TensorProduct.map (BialgHom.id S S) f.ofConv)
  map_one' := convToAlgHom_injective <| WithConv.ofConv_injective <|
    Algebra.TensorProduct.ext_ring <| AlgHom.ext fun c ↦ by
      simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  map_mul' f g := by
    have h (f : WithConv (C →ₐc[R] A)) :
        (Bialgebra.TensorProduct.map (BialgHom.id S S) f.ofConv).toAlgHom.toLinearMap =
          f.ofConv.toAlgHom.toLinearMap.baseChange S := by ext; simp
    refine convToAlgHom_injective <| WithConv.ofConv_injective <|
      AlgHom.toLinearMap_injective <| WithConv.toConv_injective ?_
    rw [map_mul, AlgHom.toLinearMap_convMul]
    simp only [convToAlgHom_apply, ofConv_toConv, h]
    rw [← ofConv_toConv (f * g).ofConv.toAlgHom, toAlgHom_convMul,
      ← ofConv_toConv (AlgHom.toLinearMap _), AlgHom.toLinearMap_convMul,
      LinearMap.toConv_baseChange_convMul]

@[simp]
theorem convBaseChange_apply (S : Type*) [CommSemiring S] [Algebra R S]
    (f : WithConv (C →ₐc[R] A)) :
    convBaseChange A C S f =
      toConv (Bialgebra.TensorProduct.map (BialgHom.id S S) f.ofConv) := (rfl)

end BialgHom
