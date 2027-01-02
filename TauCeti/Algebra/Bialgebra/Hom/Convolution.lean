/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Bialgebra.Convolution
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.AlgebraicGroup.Hopf.Map
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
import TauCeti.Algebra.Bialgebra.Hom.Basic
import TauCeti.Algebra.Bialgebra.Tensor.Product
import TauCeti.Algebra.Coalgebra.Convolution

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

## Main results

* `BialgHom.toConv_eq_one_iff`: a bialgebra morphism is the convolution unit exactly when it factors
  through the counit.
* `BialgHom.mapDomain_id_pow`, `BialgHom.comp_id_pow`: the `n`-th convolution power of the identity
  of `C` is the coordinate map of the `n`-th power map of the commutative monoid scheme `Spec C`.
* `BialgHom.exists_toConv_toAlgHom_eq_mul`: for any bialgebra `C`, the product of two morphisms
  `Spec A → Spec C` whose images commute is a morphism of monoid schemes.
* `BialgHom.comp_tensorProduct_map_id_pow`: for a bialgebra morphism `f` on `S ⊗[R] C`, composition
  with the scalar extension of the `n`-th power map of `Spec C` is the `n`-th power of `f`.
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
  map_one' := by
    rw [convOne_def, convOne_def, ofConv_toConv, comp_unitBialgHom_comp_counitBialgHom]
  map_mul' f₁ f₂ := convToAlgHom_injective <| by
    have h (f : WithConv (C →ₐc[R] A)) : convToAlgHom R B C (toConv (g.comp f.ofConv)) =
        (AlgHom.mapValue g.toAlgHom).comp (convToAlgHom R A C) f := by simp [comp_toAlgHom]
    rw [map_mul, h, h, h, map_mul]

@[simp]
theorem convPostcomp_apply (g : A →ₐc[R] B) (f : WithConv (C →ₐc[R] A)) :
    convPostcomp C g f = toConv (g.comp f.ofConv) := (rfl)

omit [Coalgebra.IsCocomm R C] [Coalgebra.IsCocomm R D] in
/-- The composite of the convolution unit with a bialgebra morphism is the convolution unit. This is
`BialgHom.unitBialgHom_comp_counitBialgHom_comp` for the trivial morphism in the form `1`, in which
it occurs for instance as the trivial cocharacter. -/
@[simp]
theorem convOne_comp (g : D →ₐc[R] C) :
    (1 : WithConv (C →ₐc[R] A)).ofConv.comp g = (1 : WithConv (D →ₐc[R] A)).ofConv := by
  rw [convOne_def, convOne_def, ofConv_toConv, unitBialgHom_comp_counitBialgHom_comp]

omit [Coalgebra.IsCocomm R C] in
/-- A bialgebra morphism is the convolution unit exactly when it factors through the counit. -/
theorem toConv_eq_one_iff {f : C →ₐc[R] A} :
    toConv f = 1 ↔ ∀ c, f c = algebraMap R A (Coalgebra.counit c) := by
  rw [convOne_def, toConv_injective.eq_iff, BialgHom.ext_iff]
  simp

variable (A) in
/-- Composition with a fixed bialgebra morphism `g : D → C`, as a homomorphism of convolution
monoids. -/
def convPrecomp (g : D →ₐc[R] C) : WithConv (C →ₐc[R] A) →* WithConv (D →ₐc[R] A) where
  toFun f := toConv (f.ofConv.comp g)
  map_one' := by rw [convOne_comp, toConv_ofConv]
  map_mul' f₁ f₂ := convToAlgHom_injective <| by
    have h (f : WithConv (C →ₐc[R] A)) : convToAlgHom R A D (toConv (f.ofConv.comp g)) =
        (mapDomain g).comp (convToAlgHom R A C) f := by simp [comp_toAlgHom]
    rw [map_mul, h, h, h, map_mul]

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
  map_mul' f₁ f₂ := convToAlgHom_injective <| by
    have h (f : WithConv (C →ₐc[R] A)) : convToAlgHom S (S ⊗[R] A) (S ⊗[R] C)
        (toConv (Bialgebra.TensorProduct.map (BialgHom.id S S) f.ofConv)) =
          (TauCeti.AlgHom.pointsLTensor S).comp (convToAlgHom R A C) f := by
      ext; simp
    rw [map_mul, h, h, h, map_mul]

@[simp]
theorem convBaseChange_apply (S : Type*) [CommSemiring S] [Algebra R S]
    (f : WithConv (C →ₐc[R] A)) :
    convBaseChange A C S f =
      toConv (Bialgebra.TensorProduct.map (BialgHom.id S S) f.ofConv) := (rfl)

omit [Coalgebra.IsCocomm R C] in
/-- **The product of two homomorphisms with commuting images is a homomorphism.** Here `f` and `g`
present homomorphisms of monoid schemes `Spec A → Spec C`, where `C` need not be cocommutative, and
it is enough that `f y₂` and `g y₁` commute for the universal pair of points `(y₁, y₂)` of `Spec A`.
-/
theorem exists_toConv_toAlgHom_eq_mul {f g : C →ₐc[R] A}
    (h : Commute
      (AlgHom.mapValue (Algebra.TensorProduct.includeRight : A →ₐ[R] A ⊗[R] A) (toConv f.toAlgHom))
      (AlgHom.mapValue (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] A)
        (toConv g.toAlgHom))) :
    ∃ φ : C →ₐc[R] A, toConv φ.toAlgHom = toConv f.toAlgHom * toConv g.toAlgHom := by
  -- `BialgHom.ofAlgHom` does not change the underlying function.
  refine ⟨BialgHom.ofAlgHom (toConv f.toAlgHom * toConv g.toAlgHom).ofConv
    (toConv_injective ?_) (toConv_injective ?_), by ext x; rfl⟩
  · rw [← AlgHom.mapValue_apply, map_mul, mapValue_counitAlgHom, mapValue_counitAlgHom, one_mul,
      TauCeti.Bialgebra.toConv_counitAlgHom]
  · rw [AlgHom.toConv_comp_comulAlgHom, Algebra.TensorProduct.map_comp_includeLeft,
      Algebra.TensorProduct.map_comp_includeRight, ← AlgHom.mapValue_apply,
      ← AlgHom.mapValue_apply, ← AlgHom.mapValue_apply]
    simp only [map_mul, mapValue_comulAlgHom]
    exact h.symm.mul_mul_mul_comm _ _

section PowerMap

variable {C : Type*} [CommSemiring C] [Bialgebra R C] [Coalgebra.IsCocomm R C]

/-- The `n`-th convolution power of the identity of `C` is the coordinate map of the `n`-th power
map: on the points of the commutative monoid scheme `Spec C` it induces `z ↦ z ^ n`. -/
-- With plain `simp` this never applies, because `mapDomain_apply` rewrites the left side first.
@[simp↓]
theorem mapDomain_id_pow {S : Type*} [CommSemiring S] [Algebra R S] (n : ℕ)
    (z : WithConv (C →ₐ[R] S)) :
    mapDomain (toConv (BialgHom.id R C) ^ n).ofConv z = z ^ n := by
  refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
  rw [mapDomain_apply_apply, ← AlgHom.ofConv_convPow_id_apply, ← id_toAlgHom,
    ← ofConv_toConv (BialgHom.id R C), ← toAlgHom_convPow]
  simp

/-- Composition of a bialgebra morphism with the `n`-th convolution power of the identity is its
`n`-th convolution power. -/
@[simp]
theorem comp_id_pow (f : C →ₐc[R] A) (n : ℕ) :
    toConv (f.comp (toConv (BialgHom.id R C) ^ n).ofConv) = toConv f ^ n := by
  rw [← convPostcomp_apply, map_pow, convPostcomp_apply, ofConv_toConv, comp_id]

/-- Composition of a bialgebra morphism `f` on a scalar extension `S ⊗[R] C` with the scalar
extension of the `n`-th convolution power of the identity of `C` is the `n`-th convolution power of
`f`. -/
@[simp]
theorem comp_tensorProduct_map_id_pow {S B : Type*} [CommSemiring S] [Algebra R S] [CommSemiring B]
    [Bialgebra S B] (f : S ⊗[R] C →ₐc[S] B) (n : ℕ) :
    toConv (f.comp (Bialgebra.TensorProduct.map (.id S S) (toConv (BialgHom.id R C) ^ n).ofConv)) =
      toConv f ^ n := by
  -- Scalar extension is compatible with powers.
  have h := map_pow (convBaseChange C C S) (toConv (BialgHom.id R C)) n
  rw [convBaseChange_apply, convBaseChange_apply, ofConv_toConv,
    TauCeti.Bialgebra.TensorProduct.map_id] at h
  rw [← ofConv_toConv (Bialgebra.TensorProduct.map _ _), h, comp_id_pow]

end PowerMap

end BialgHom
