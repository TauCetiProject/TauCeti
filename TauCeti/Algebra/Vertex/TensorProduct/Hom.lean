/-
Copyright (c) 2026 Leonardo Rastelli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, jcguu95
-/
module

public import TauCeti.Algebra.Vertex.TensorProduct.Basic
public import TauCeti.Algebra.Vertex.Module.Pullback

/-!
# Factor morphisms of ordinary tensor-product vertex algebras

Tensoring a state with the other factor's vacuum preserves the vacuum and every mode.
The two canonical vertex-algebra morphisms therefore restrict full weak modules for the
tensor-product algebra to either factor. For the adjoint module, their fields are precisely
the two lifted factor fields.

The factor-field formulas follow Popov's formalization of Rastelli's mathematics in
`VOA/Core/TensorFieldLift.lean` at revision faedf8eb9e3fe275d3ac09e645aac694e496e965.
The morphisms and their module restrictions are derived extensions using the destination's
canonical tensor product, vertex morphisms and weak-module pullback.
-/

public section

noncomputable section

open scoped TensorProduct VertexOperator

namespace TauCeti.FormalVertexAxioms

variable {R V W : Type*} [CommRing R]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  (A : FormalVertexAxioms R V) (B : FormalVertexAxioms R W)
  [HasUniqueDiv (V ⊗[R] W)]

/-- Tensoring with the right vacuum is a morphism into the tensor-product vertex algebra. -/
@[expose]
def tensorProductHomLeft : A.Hom (A.tensorProduct B) where
  toLinearMap := (TensorProduct.mk R V W).flip B.vacuum
  map_vacuum' := (A.tensorProduct_vacuum B).symm
  map_ncoeff_field_apply' a b n := by
    change (((A.field a)[[n]]) b) ⊗ₜ[R] B.vacuum =
      (((A.tensorProduct B).field (a ⊗ₜ[R] B.vacuum))[[n]]) (b ⊗ₜ[R] B.vacuum)
    rw [tensorProduct_field_left, VertexOperator.ncoeff_rTensor, LinearMap.rTensor_tmul]

/-- Tensoring with the left vacuum is a morphism into the tensor-product vertex algebra. -/
@[expose]
def tensorProductHomRight : B.Hom (A.tensorProduct B) where
  toLinearMap := TensorProduct.mk R V W A.vacuum
  map_vacuum' := (A.tensorProduct_vacuum B).symm
  map_ncoeff_field_apply' a b n := by
    change A.vacuum ⊗ₜ[R] (((B.field a)[[n]]) b) =
      (((A.tensorProduct B).field (A.vacuum ⊗ₜ[R] a))[[n]]) (A.vacuum ⊗ₜ[R] b)
    rw [tensorProduct_field_right, VertexOperator.ncoeff_lTensor, LinearMap.lTensor_tmul]

/-- The first factor morphism tensors its argument with the right vacuum. -/
@[simp]
theorem tensorProductHomLeft_apply (a : V) :
    A.tensorProductHomLeft B a = a ⊗ₜ[R] B.vacuum := rfl

/-- The second factor morphism tensors its argument with the left vacuum. -/
@[simp]
theorem tensorProductHomRight_apply (b : W) :
    A.tensorProductHomRight B b = A.vacuum ⊗ₜ[R] b := rfl

/-- Restricting the tensor-product adjoint module to the left factor gives its lifted fields. -/
@[simp]
theorem adjointWeakModule_pullback_tensorProductHomLeft_field (a : V) :
    ((A.tensorProduct B).adjointWeakModule.pullback (A.tensorProductHomLeft B)).field a =
      (A.field a).rTensor W := by
  simpa only [WeakModule.pullback_field, LinearMap.comp_apply, Hom.coe_toLinearMap,
    adjointWeakModule_field, tensorProductHomLeft_apply] using A.tensorProduct_field_left B a

/-- Restricting the tensor-product adjoint module to the right factor gives its lifted fields. -/
@[simp]
theorem adjointWeakModule_pullback_tensorProductHomRight_field (b : W) :
    ((A.tensorProduct B).adjointWeakModule.pullback (A.tensorProductHomRight B)).field b =
      (B.field b).lTensor V := by
  simpa only [WeakModule.pullback_field, LinearMap.comp_apply, Hom.coe_toLinearMap,
    adjointWeakModule_field, tensorProductHomRight_apply] using A.tensorProduct_field_right B b

end TauCeti.FormalVertexAxioms
