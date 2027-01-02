/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Bicategory.Functor.Pi
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Functoriality
public import TauCeti.CategoryTheory.Sites.Descent.GroupoidObject.Quotient
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Composition

/-!
# Quotient stacks and relative gerbes

This file studies when strong transformations between quotient stacks of groupoid objects are
relative gerbes.

* If the presheaf of objects `X` has exactly one section over every object, then `[X/R]` is a
  relative gerbe over the terminal pseudofunctor.
* A morphism `F : (X, R) ⟶ (X', R')` of groupoid objects induces a strong transformation
  `[X/R] ⟶ [X'/R']`. It is locally essentially surjective if `X ⟶ X'` is locally surjective, and
  if it is a relative gerbe, so is the strong transformation induced by `F` between the
  prestacks.

## Main declarations

* `TauCeti.Stack.quotient.map J F`: the strong transformation `[X/R] ⟶ [X'/R']`, compatible with
  identities and composites (`TauCeti.Stack.quotient.mapId`, `TauCeti.Stack.quotient.mapComp`).
* `TauCeti.Stack.quotient.mapIsoOfHomotopy`: the 2-morphism `map J F ≅ map J F'` induced by a
  homotopy from `F` to `F'`.
* `TauCeti.Stack.quotient.isLocallyEssSurj_map`: `map J F` is locally essentially surjective if
  `X ⟶ X'` is locally surjective.
* `TauCeti.Stack.quotient.isRelativeGerbe_toPseudofunctorMap`: being a relative gerbe descends from
  the quotient stacks to the prestacks.
* `TauCeti.Stack.quotient.isRelativeGerbe_terminal_lift`: `[X/R]` is a relative gerbe over the
  terminal pseudofunctor if `X` has exactly one section over every object.

## References

* [Stacks Project, Section 78.20](https://stacks.math.columbia.edu/tag/044O)
* [Stacks Project, Section 8.11](https://stacks.math.columbia.edu/tag/06NY)
-/

public noncomputable section

universe w v u

open CategoryTheory Limits Opposite Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans
open TauCeti.CategoryTheory TauCeti.CategoryTheory.GroupoidObject

namespace TauCeti.Stack.quotient

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) [HasPullbacks C]

section Map

variable {G G' : GroupoidObject.{w} C} [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J]
  [(toPseudofunctor.{max (w + 1) u v} G').IsPrestack J] (F : Hom G G')

/-- The strong transformation `[X/R] ⟶ [X'/R']` induced by a morphism of groupoid objects. -/
def map : quotient J G ⟶ quotient J G' :=
  stackificationMap.{w} J F.toPseudofunctorMap

/-- The strong transformation `[X/R] ⟶ [X'/R']` is the stackification of the strong transformation
between the prestacks. -/
lemma map_def : map J F = stackificationMap.{w} J F.toPseudofunctorMap :=
  (rfl)

variable (G) in
/-- The strong transformation between quotient stacks induced by the identity is the identity. -/
def mapId : map J (Hom.id G) ≅ 𝟙 (quotient J G) :=
  (stackificationMapFunctor.{w} J _ _).mapIso (Hom.toPseudofunctorMapId G) ≪≫
    stackificationMapId.{w} J _

/-- The strong transformation between quotient stacks induced by a composite is the composite of the
induced strong transformations. -/
def mapComp {G'' : GroupoidObject.{w} C} [(toPseudofunctor.{max (w + 1) u v} G'').IsPrestack J]
    (F' : Hom G' G'') : map J (F.comp F') ≅ map J F ≫ map J F' :=
  (stackificationMapFunctor.{w} J _ _).mapIso (F.toPseudofunctorMapComp F') ≪≫
    stackificationMapComp.{w} J F.toPseudofunctorMap F'.toPseudofunctorMap

/-- The strong transformation between the quotient stacks extends the one between the prestacks. -/
def unitCompMapIso : unit J G ≫ map J F ≅ F.toPseudofunctorMap ≫ unit J G' :=
  toStackificationCompStackificationMapIso.{w, w, w} J F.toPseudofunctorMap

section Homotopy

variable {F} {F' : Hom G G'}

/-- The 2-morphism between the morphisms of quotient stacks `[X/R] ⟶ [X'/R']` induced by a
homotopy: the stackification of the modification between the prestacks. -/
def mapIsoOfHomotopy (η : Homotopy F F') : map J F ≅ map J F' :=
  (stackificationMapFunctor.{w} J _ _).mapIso η.toPseudofunctorMapIso

/-- The constant homotopy induces the identity 2-morphism. -/
@[simp]
lemma mapIsoOfHomotopy_refl (F : Hom G G') : mapIsoOfHomotopy J (Homotopy.refl F) = Iso.refl _ := by
  rw [mapIsoOfHomotopy, Homotopy.toPseudofunctorMapIso_refl, Functor.mapIso_refl]
  -- both sides agree, but the type of the equation is stated with `map J F`, which is
  -- `(stackificationMapFunctor J _ _).obj F.toPseudofunctorMap` by definition (`map_def`,
  -- `stackificationMapFunctor_obj`)
  rfl

/-- The inverse homotopy induces the inverse 2-morphism. -/
@[simp]
lemma mapIsoOfHomotopy_symm (η : Homotopy F F') :
    mapIsoOfHomotopy J η.symm = (mapIsoOfHomotopy J η).symm := by
  rw [mapIsoOfHomotopy, mapIsoOfHomotopy, Homotopy.toPseudofunctorMapIso_symm,
    Functor.mapIso_symm]
  -- the types of both sides unfold `map` as in `mapIsoOfHomotopy_refl`
  rfl

/-- The composite of two homotopies induces the composite of the 2-morphisms. -/
@[simp]
lemma mapIsoOfHomotopy_trans {F'' : Hom G G'} (η : Homotopy F F') (θ : Homotopy F' F'') :
    mapIsoOfHomotopy J (η.trans θ) = mapIsoOfHomotopy J η ≪≫ mapIsoOfHomotopy J θ := by
  rw [mapIsoOfHomotopy, mapIsoOfHomotopy, mapIsoOfHomotopy, Homotopy.toPseudofunctorMapIso_trans,
    Functor.mapIso_trans]
  -- the types of both sides unfold `map` as in `mapIsoOfHomotopy_refl`
  rfl

/-- The 2-morphism `mapIsoOfHomotopy J η` extends the modification between the prestacks given by
the homotopy `η`. -/
@[reassoc]
lemma precomp_map_mapIsoOfHomotopy_hom_comp_unitCompMapIso_hom (η : Homotopy F F') :
    (precomp _ (unit J G)).map (mapIsoOfHomotopy J η).hom ≫ (unitCompMapIso J F').hom =
      (unitCompMapIso J F).hom ≫ (postcomp _ (unit J G')).map η.toPseudofunctorMapIso.hom :=
  toStackificationCompStackificationMapIso_naturality.{w, w, w} J η.toPseudofunctorMapIso.hom

end Homotopy

/-- If `X ⟶ X'` is locally surjective, then `[X/R] ⟶ [X'/R']` is locally essentially surjective. -/
instance isLocallyEssSurj_map [Presheaf.IsLocallySurjective J F.homX] :
    (map J F).IsLocallyEssSurj J :=
  have := F.isLocallyEssSurj_toPseudofunctorMap.{max (w + 1) u v} J
  isLocallyEssSurj_stackificationMap.{w} J F.toPseudofunctorMap

/-- If `[X/R] ⟶ [X'/R']` is a relative gerbe, then the strong transformation between the prestacks
is a relative gerbe. -/
theorem isRelativeGerbe_toPseudofunctorMap [(map J F).IsRelativeGerbe J] :
    (F.toPseudofunctorMap : toPseudofunctor.{max (w + 1) u v} G ⟶ _).IsRelativeGerbe J :=
  have : (unit J G ≫ map J F).IsRelativeGerbe J := StrongTrans.isRelativeGerbe_comp _ _
  have := StrongTrans.isRelativeGerbe_of_iso (J := J) (unitCompMapIso J F)
  StrongTrans.isRelativeGerbe_of_comp _ (unit J G')
    fun U ↦ Stackification.Obj.fullyFaithfulToObjFunctor.{w} J _ U

end Map

section Terminal

variable (G : GroupoidObject.{w} C) [(toPseudofunctor.{max (w + 1) u v} G).IsPrestack J]

/-- If `X` has exactly one section over every object, then `[X/R]` is a relative gerbe over the
terminal pseudofunctor. -/
theorem isRelativeGerbe_terminal_lift [∀ U, Nonempty (G.X.obj U)] [∀ U, Subsingleton (G.X.obj U)] :
    (terminal.lift (quotient J G)).IsRelativeGerbe J :=
  StrongTrans.isRelativeGerbe_terminal_lift_of_isLocallyEssSurj (π J G)

end Terminal

end TauCeti.Stack.quotient
