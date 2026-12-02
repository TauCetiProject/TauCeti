/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.CommAlgCat.BaseChange

/-!
# Points of an affine Weil restriction

`WeilRestriction.functor` evaluates the affine point functor after `CommAlgCat.extendScalars`.
`WeilRestriction.functorMap` gives contravariance in the coordinate algebra. These constructions
do not require the scalar extension to be finite or projective. See Stacks Project, Tag 05Y8.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w z

namespace TauCeti.Algebra.WeilRestriction

variable (k : Type u) (K : Type v) [CommRing k] [CommRing K] [Algebra k K]
variable (A : Type z) [Semiring A] [Algebra K A]

/-- The functor sending a test algebra `R` to the `K`-algebra homomorphisms
from `A` to `K ⊗[k] R`. For commutative `A`, these are the `R`-points of
the affine Weil restriction of `Spec A` along `k → K`. -/
noncomputable abbrev functor : CommAlgCat.{w} k ⥤ Type (max v w z) where
  obj R := A →ₐ[K] K ⊗[k] R
  map f := TypeCat.ofHom fun x ↦ ((CommAlgCat.extendScalars k K).map f).hom.comp x
  map_id R := by
    apply ConcreteCategory.hom_ext
    intro x
    rw [TypeCat.ofHom_apply, (CommAlgCat.extendScalars k K).map_id, CommAlgCat.hom_id,
      AlgHom.id_comp, types_id_apply]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    rw [TypeCat.ofHom_apply, (CommAlgCat.extendScalars k K).map_comp, CommAlgCat.hom_comp]
    simp only [AlgHom.comp_assoc, types_comp_apply, TypeCat.ofHom_apply]

/-- The point type of `WeilRestriction.functor` at a test algebra `R`. -/
@[simp] theorem functor_obj {R : CommAlgCat.{w} k} :
    (functor k K A).obj R = (A →ₐ[K] K ⊗[k] R) := rfl

/-- A map of test algebras acts on Weil restriction points by postcomposition with its
scalar extension `Algebra.TensorProduct.lTensor`. -/
@[simp↓] theorem functor_map_apply {R S : CommAlgCat.{w} k} (f : R ⟶ S)
    (x : (functor k K A).obj R) :
    (functor k K A).map f x = (Algebra.TensorProduct.lTensor K f.hom).comp x := rfl

variable {K A} {B : Type z} [Semiring B] [Algebra K B]

/-- A coordinate algebra map `φ : B →ₐ[K] A` induces a map of affine Weil restriction
point functors in the opposite direction. -/
def functorMap (φ : B →ₐ[K] A) : functor.{u, v, w, z} k K A ⟶ functor k K B where
  app _ := TypeCat.ofHom fun x ↦ x.comp φ
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ by
    simp only [types_comp_apply, TypeCat.ofHom_apply, AlgHom.comp_assoc]

/-- The component of `WeilRestriction.functorMap` at `R` precomposes with `φ`. -/
@[simp↓] theorem functorMap_app (φ : B →ₐ[K] A) (R : CommAlgCat.{w} k)
    (x : (functor k K A).obj R) :
    (functorMap k φ).app R x = x.comp φ := by rfl

/-- The identity on a coordinate algebra induces the identity on its Weil restriction
point functor `WeilRestriction.functor`. -/
@[simp]
theorem functorMap_id : functorMap k (AlgHom.id K A) = 𝟙 (functor.{u, v, w, z} k K A) := by
  ext : 1
  funext R
  apply ConcreteCategory.hom_ext
  intro x
  have happ : (functorMap k (AlgHom.id K A)).app R x = x.comp (AlgHom.id K A) :=
    functorMap_app k (AlgHom.id K A) R x
  rw [happ, AlgHom.comp_id, NatTrans.id_app, types_id_apply]

end TauCeti.Algebra.WeilRestriction
