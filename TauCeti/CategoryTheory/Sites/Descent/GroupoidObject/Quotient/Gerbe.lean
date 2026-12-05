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
* `TauCeti.Stack.quotient.isLocallyEssSurj_map`: it is locally essentially surjective if `X ⟶ X'` is
  locally surjective.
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

/-- If `X ⟶ X'` is locally surjective, then `[X/R] ⟶ [X'/R']` is locally essentially surjective. -/
instance isLocallyEssSurj_map [Presheaf.IsLocallySurjective J F.homX] :
    (map J F).IsLocallyEssSurj J :=
  have := F.isLocallyEssSurj_toPseudofunctorMap.{max (w + 1) u v} J
  isLocallyEssSurj_stackificationMap.{w} J F.toPseudofunctorMap

/-- The canonical strong transformation from the prestack of `G` to `[X/R]` is a relative gerbe. -/
instance isRelativeGerbe_unit : (unit J G).IsRelativeGerbe J :=
  have : (unit J G).IsLocallyEssSurj J := isLocallyEssSurj_toStackification.{w, w, w} J _
  StrongTrans.isRelativeGerbe_of_fullyFaithful _
    fun U ↦ Stackification.Obj.fullyFaithfulToObjFunctor.{w} J _ U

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
    (terminal.lift (quotient J G)).IsRelativeGerbe J where
  exists_covering_lift {U} z := ⟨⊤, J.top_mem U, fun V f _ ↦
    ⟨((unit J G).app _).toFunctor.obj ⟨Classical.arbitrary _⟩,
      ⟨eqToIso (Subsingleton.elim _ _)⟩⟩⟩
  exists_covering_liftIso {U} x x' b := by
    obtain ⟨R, hR, h⟩ := (isLocallyEssSurj_π J G).exists_covering_lift x
    obtain ⟨S, hS, h'⟩ := (isLocallyEssSurj_π J G).exists_covering_lift x'
    refine ⟨R ⊓ S, J.intersection_covering hR hS, fun V f hf ↦ ?_⟩
    obtain ⟨y, ⟨e⟩⟩ := h f hf.1
    obtain ⟨y', ⟨e'⟩⟩ := h' f hf.2
    have hy : y = y' := (ofPresheaf.objEquiv (op V)).injective (Subsingleton.elim _ _)
    exact ⟨e.symm ≪≫ eqToIso (congrArg ((π J G).app (.mk (op V))).toFunctor.obj hy) ≪≫ e',
      Subsingleton.elim _ _⟩

end Terminal

end TauCeti.Stack.quotient
