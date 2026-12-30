/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import TauCeti.AlgebraicGeometry.GroupAction.Linearization.Pullback
public import TauCeti.CategoryTheory.Inserter.Preadditive
public import TauCeti.CategoryTheory.Inserter.UniversalProperty

/-!
# Linearized modules form a preadditive category

Let `G` be a monoid scheme over `S` acting on `X`. A `G`-linearized module on `X` is a module with
an isomorphism from its pullback along the action to its pullback along the projection that
satisfies the cocycle and unit conditions. Morphisms are the morphisms of modules compatible with
these isomorphisms. So linearized modules embed fully faithfully in the inserter of the two
pullback functors (`TauCeti.SchemeAction.LinearizedModules.toInserter`). Both functors are
additive. Therefore `TauCeti.SchemeAction.LinearizedModules G X` is a preadditive category, in
which morphisms are added on the underlying modules, and the forgetful functor is additive.
Pullback along an invariant morphism is additive too. The full subcategories of quasi-coherent,
finite locally free and invertible linearized sheaves inherit all of this.
-/

public noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Scheme.Modules

universe u

namespace TauCeti.SchemeAction

namespace LinearizedModules

variable {S : Scheme.{u}} {G X : Over S} [MonObj G] [ModObj G X] {A B : LinearizedModules G X}

variable (G X) in
-- The body is exposed because the lemmas that `simps!` generates hold by unfolding it.
/-- Linearized modules as objects of the inserter of the pullback functors along the action and
the projection. This forgets that the structure morphism is an isomorphism and satisfies the
cocycle and unit conditions. -/
@[expose, simps! obj_obj obj_hom map_hom]
def toInserter : LinearizedModules G X ⥤
    Inserter (pullback γ[G,X].left) (pullback (snd G X).left) :=
  Inserter.lift _ _ (forget G X)
    { app A := A.linearization.iso.hom
      naturality _ _ f := f.comm.symm }

variable (G X) in
/-- The functor to the inserter followed by the projection to modules forgets the linearization. -/
lemma toInserter_comp_proj : toInserter G X ⋙ Inserter.proj _ _ = forget G X :=
  Inserter.lift_comp_proj _ _ _ _

variable (G X) in
/-- A morphism of linearized modules is the same as a morphism in the inserter. -/
def fullyFaithfulToInserter : (toInserter G X).FullyFaithful where
  preimage f := homMk f.hom f.comm.symm
  map_preimage _ := Inserter.hom_ext (homMk_hom _ _)
  preimage_map _ := hom_ext (homMk_hom _ _)

/-- The preimage of a morphism `f` of the inserter has the same underlying morphism as `f`. -/
@[simp]
lemma fullyFaithfulToInserter_preimage_hom (f : (toInserter G X).obj A ⟶ (toInserter G X).obj B) :
    ((fullyFaithfulToInserter G X).preimage f).hom = f.hom :=
  homMk_hom _ _

/-- The functor from linearized modules to the inserter is full. -/
instance : (toInserter G X).Full :=
  (fullyFaithfulToInserter G X).full

/-- The functor from linearized modules to the inserter is faithful. -/
instance : (toInserter G X).Faithful :=
  (fullyFaithfulToInserter G X).faithful

/-- Morphisms of linearized modules are added on the underlying modules. -/
instance instPreadditive : Preadditive (LinearizedModules G X) :=
  .ofFullyFaithful (fullyFaithfulToInserter G X)

/-- The functor from linearized modules to the inserter is additive. -/
instance : (toInserter G X).Additive :=
  (fullyFaithfulToInserter G X).additive_ofFullyFaithful

/-- The functor that forgets the linearization is additive. -/
instance : (forget G X).Additive := by
  rw [← toInserter_comp_proj]
  infer_instance

/-- The zero morphism has zero as underlying morphism. -/
@[simp]
lemma zero_hom : (0 : A ⟶ B).hom = 0 :=
  (forget G X).map_zero A B

/-- The underlying morphism of a sum is the sum of the underlying morphisms. -/
@[simp]
lemma add_hom (f g : A ⟶ B) : (f + g).hom = f.hom + g.hom :=
  (forget G X).map_add

/-- The underlying morphism of `-f` is the negative of that of `f`. -/
@[simp]
lemma neg_hom (f : A ⟶ B) : (-f).hom = -f.hom :=
  (forget G X).map_neg

/-- The underlying morphism of a difference is the difference of the underlying morphisms. -/
@[simp]
lemma sub_hom (f g : A ⟶ B) : (f - g).hom = f.hom - g.hom :=
  (forget G X).map_sub

/-- The underlying morphism of a natural multiple of `f` is that multiple of the one of `f`. -/
@[simp]
lemma nsmul_hom (n : ℕ) (f : A ⟶ B) : (n • f).hom = n • f.hom :=
  (forget G X).map_nsmul

/-- The underlying morphism of an integer multiple of `f` is that multiple of the one of `f`. -/
@[simp]
lemma zsmul_hom (n : ℤ) (f : A ⟶ B) : (n • f).hom = n • f.hom :=
  (forget G X).map_zsmul

/-- The underlying morphism of a finite sum is the sum of the underlying morphisms. -/
@[simp]
lemma sum_hom {I : Type*} (s : Finset I) (f : I → (A ⟶ B)) :
    (∑ i ∈ s, f i).hom = ∑ i ∈ s, (f i).hom :=
  (forget G X).map_sum f s

/-- Pullback along an invariant morphism, as a functor to linearized modules, is additive. -/
instance {Y : Scheme.{u}} (p : X.left ⟶ Y) (hp : γ[G,X].left ≫ p = (snd G X).left ≫ p) :
    (invariantPullback (G := G) p hp).Additive :=
  have := Functor.additive_of_iso (invariantPullbackCompForgetIso (G := G) p hp).symm
  Functor.additive_of_comp_faithful _ (forget G X)

end LinearizedModules

variable {S : Scheme.{u}} {G X : Over S} [MonObj G] [ModObj G X] {Y : Scheme.{u}}
  (p : X.left ⟶ Y) (hp : γ[G,X].left ≫ p = (snd G X).left ≫ p)

-- Typeclass search does not identify the category of modules underlying `QuasicoherentSheaf` with
-- `Scheme.Modules`, so Mathlib's instance for `ObjectProperty.lift` does not apply.

/-- The functor that forgets the linearization of a quasi-coherent sheaf is additive. -/
instance : (LinearizedQuasicoherentSheaf.forget G X).Additive where
  map_add := ObjectProperty.hom_ext _ (LinearizedModules.forget G X).map_add

/-- The functor that forgets the linearization of a finite locally free sheaf is additive. -/
instance : (LinearizedFiniteLocallyFreeSheaf.forget G X).Additive :=
  Functor.instAdditiveFullSubcategoryLift _ _ _

/-- The functor that forgets the linearization of an invertible sheaf is additive. -/
instance : (LinearizedInvertibleSheaf.forget G X).Additive :=
  Functor.instAdditiveFullSubcategoryLift _ _ _

/-- Pullback of quasi-coherent sheaves along an invariant morphism, as a functor to linearized
sheaves, is additive. -/
instance : (LinearizedQuasicoherentSheaf.invariantPullback (G := G) p hp).Additive where
  map_add := ObjectProperty.hom_ext _ (LinearizedModules.invariantPullback p hp).map_add

/-- Pullback of finite locally free sheaves along an invariant morphism, as a functor to linearized
sheaves, is additive. -/
instance : (LinearizedFiniteLocallyFreeSheaf.invariantPullback (G := G) p hp).Additive :=
  Functor.instAdditiveFullSubcategoryLift _ _ _

/-- Pullback of invertible sheaves along an invariant morphism, as a functor to linearized
sheaves, is additive. -/
instance : (LinearizedInvertibleSheaf.invariantPullback (G := G) p hp).Additive :=
  Functor.instAdditiveFullSubcategoryLift _ _ _

end TauCeti.SchemeAction
