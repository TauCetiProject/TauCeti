/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu (jcguu95@gmail.com)
-/
module
/- AI assistance: aided by Muse Spark and Codex. Claude also assisted. -/

public import Mathlib.Algebra.Module.Submodule.Equiv
public import Mathlib.CategoryTheory.Linear.LinearFunctor

/-!
# Morphism spaces along a fully faithful linear functor

A fully faithful additive functor into an `R`-linear category transfers the linear structure to
its source and becomes linear for that structure. Consequently, a fully faithful `R`-linear
functor identifies the morphism space `X ⟶ Y` with `F X ⟶ F Y` as `R`-modules. Mathlib supplies
the forward and inverse maps; this file records the additive equivalence of morphism groups along
a fully faithful additive functor, the transfer, and the resulting linear isomorphism. The
transfer follows `CategoryTheory.Preadditive.ofFullyFaithful` and
`Functor.FullyFaithful.additive_ofFullyFaithful` in
`Mathlib.CategoryTheory.Preadditive.Transfer` (Jakob von Raumer).
-/

public section

namespace CategoryTheory

universe v v' u u' t

namespace Functor.FullyFaithful

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [Preadditive C] [Preadditive D] {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful)

/-- A fully faithful additive functor is an additive equivalence on morphism groups, extending
`Functor.mapAddHom`. The forward map is `F.map` and the inverse is `hF.preimage`. Mathlib's
`Functor.FullyFaithful.homAddEquiv` is the different equivalence for morphisms into an additive
monoid object. -/
def mapAddEquiv (X Y : C) : (X ⟶ Y) ≃+ (F.obj X ⟶ F.obj Y) where
  toEquiv := hF.homEquiv
  map_add' f g := by simp

@[simp]
theorem mapAddEquiv_apply {X Y : C} (f : X ⟶ Y) : hF.mapAddEquiv X Y f = F.map f :=
  (rfl)

@[simp]
theorem mapAddEquiv_symm_apply {X Y : C} (f : F.obj X ⟶ F.obj Y) :
    (hF.mapAddEquiv X Y).symm f = hF.preimage f :=
  (rfl)

end Functor.FullyFaithful

namespace Linear

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [Preadditive C] [Preadditive D] (R : Type t) [Semiring R] [CategoryTheory.Linear R D]
  {F : C ⥤ D} [F.Additive] (hF : F.FullyFaithful)

private theorem fullyFaithful_map_smul {X Y : C} (r : R) (f : X ⟶ Y) :
    letI := (hF.mapAddEquiv X Y).module R
    F.map (r • f) = r • F.map f := by
  let _ : Module R (X ⟶ Y) := (hF.mapAddEquiv X Y).module R
  exact ((hF.mapAddEquiv X Y).linearEquiv R).map_smul r f

/-- An additive fully faithful functor into an `R`-linear category transfers the linear structure
to its source. -/
@[instance_reducible]
noncomputable def ofFullyFaithful : CategoryTheory.Linear R C where
  homModule X Y := (hF.mapAddEquiv X Y).module R
  smul_comp X Y Z r f g := by
    apply hF.map_injective
    rw [F.map_comp,
      fullyFaithful_map_smul R hF,
      fullyFaithful_map_smul R hF,
      F.map_comp,
      CategoryTheory.Linear.smul_comp]
  comp_smul X Y Z f r g := by
    apply hF.map_injective
    rw [F.map_comp,
      fullyFaithful_map_smul R hF,
      fullyFaithful_map_smul R hF,
      F.map_comp,
      CategoryTheory.Linear.comp_smul]

end Linear

namespace Functor.FullyFaithful

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  [Preadditive C] [Preadditive D] (R : Type t) [Semiring R] [CategoryTheory.Linear R D]
  {F : C ⥤ D} [hadd : F.Additive] (hF : F.FullyFaithful)

include hadd

/-- The transferred linear structure makes the fully faithful functor linear. -/
lemma linear_ofFullyFaithful :
    letI : CategoryTheory.Linear R C := Linear.ofFullyFaithful R hF
    F.Linear R := by
  let _ : CategoryTheory.Linear R C := Linear.ofFullyFaithful R hF
  exact ⟨fun f r ↦ Linear.fullyFaithful_map_smul R hF r f⟩

end Functor.FullyFaithful

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] [Preadditive C]
  [Preadditive D] (R : Type t) [Semiring R] [CategoryTheory.Linear R C]
  [CategoryTheory.Linear R D] (F : C ⥤ D) [F.Additive]
  [F.Linear R] [F.Full] [F.Faithful]

/-- **A fully faithful `R`-linear functor is an isomorphism on morphism spaces.** The forward
map is `F.map` and the inverse is `F.preimage`. -/
noncomputable def Functor.homLinearEquiv (X Y : C) : (X ⟶ Y) ≃ₗ[R] (F.obj X ⟶ F.obj Y) where
  toLinearMap := F.mapLinearMap R
  invFun := F.preimage
  left_inv := F.preimage_map
  right_inv := F.map_preimage

@[simp]
theorem Functor.homLinearEquiv_apply {X Y : C} (f : X ⟶ Y) :
    F.homLinearEquiv R X Y f = F.map f :=
  (rfl)

@[simp]
theorem Functor.homLinearEquiv_symm_apply {X Y : C} (f : F.obj X ⟶ F.obj Y) :
    (F.homLinearEquiv R X Y).symm f = F.preimage f :=
  (rfl)

end CategoryTheory
