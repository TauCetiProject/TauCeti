/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Core
public import TauCeti.CategoryTheory.Comma.Groupoid
import TauCeti.CategoryTheory.Core

/-!
# Objects with an isomorphism from their image to a fixed object

Let `F : C ⥤ D` be a functor and `Y` an object of `D`. The pairs `(X, φ)` of an object `X` of `C`
and an isomorphism `φ : F X ≅ Y` form a groupoid, in which a morphism `(X, φ) ⟶ (X', φ')` is an
isomorphism `e : X ≅ X'` with `F e ≫ φ' = φ`. It is the category
`CostructuredArrow F.core (Core.mk Y)`, and instance search finds from
`CategoryTheory.CostructuredArrow.isGroupoid` that it is a groupoid.

This file passes between this category and the pairs in `C` and `D` themselves. Examples are bundles
with a trivialization of their restriction to a closed subscheme.

## Main declarations

* `CategoryTheory.CostructuredArrow.coreMk`, `CategoryTheory.CostructuredArrow.coreHomMk`,
  `CategoryTheory.CostructuredArrow.coreIsoMk`, `CategoryTheory.CostructuredArrow.coreNatIsoMk`:
  objects, morphisms, isomorphisms and natural isomorphisms;
* `CategoryTheory.CostructuredArrow.coreMap₂`: the functor induced by functors `H : C ⥤ C'` and
  `G : D ⥤ D'` with `H ⋙ F' ≅ F ⋙ G`. It is an equivalence if `H` is one and `G` is fully faithful
  (`CategoryTheory.CostructuredArrow.isEquivalence_coreMap₂`).
-/

public section

namespace CategoryTheory.CostructuredArrow

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  {F : C ⥤ D} {Y : Core D}

/-- The object `X` of `C` with the isomorphism `φ : F X ≅ Y`. -/
abbrev coreMk (X : C) (φ : F.obj X ≅ Y.of) : CostructuredArrow F.core Y :=
  mk (Y := Core.mk X) ⟨φ⟩

/-- The isomorphism underlying a morphism is compatible with the isomorphisms to `Y`. -/
@[reassoc (attr := simp)]
theorem map_left_iso_hom_comp_hom_iso_hom {A B : CostructuredArrow F.core Y} (g : A ⟶ B) :
    F.map g.left.iso.hom ≫ B.hom.iso.hom = A.hom.iso.hom := by
  rw [← w g, coreCategory_comp_iso, Iso.trans_hom, Functor.core_map_iso_hom]

/-- An isomorphism of `C` that is compatible with the isomorphisms to `Y` is a morphism. -/
def coreHomMk {A B : CostructuredArrow F.core Y} (e : A.left.of ≅ B.left.of)
    (h : F.map e.hom ≫ B.hom.iso.hom = A.hom.iso.hom) : A ⟶ B :=
  homMk ⟨e⟩ (Core.hom_ext (by simpa using h))

@[simp]
theorem coreHomMk_left_iso {A B : CostructuredArrow F.core Y} (e : A.left.of ≅ B.left.of)
    (h : F.map e.hom ≫ B.hom.iso.hom = A.hom.iso.hom) : (coreHomMk e h).left.iso = e := (rfl)

/-- A morphism is determined by the underlying morphism of `C`. -/
theorem core_hom_ext {A B : CostructuredArrow F.core Y} {g g' : A ⟶ B}
    (h : g.left.iso.hom = g'.left.iso.hom) : g = g' :=
  hom_ext _ _ (Core.hom_ext h)

/-- An isomorphism of `C` that is compatible with the isomorphisms to `Y` is an isomorphism. -/
def coreIsoMk {A B : CostructuredArrow F.core Y} (e : A.left.of ≅ B.left.of)
    (h : F.map e.hom ≫ B.hom.iso.hom = A.hom.iso.hom) : A ≅ B :=
  isoMk (Core.isoMk e) (Core.hom_ext (by simpa using h))

@[simp]
theorem coreIsoMk_hom_left_iso {A B : CostructuredArrow F.core Y} (e : A.left.of ≅ B.left.of)
    (h : F.map e.hom ≫ B.hom.iso.hom = A.hom.iso.hom) : (coreIsoMk e h).hom.left.iso = e := (rfl)

@[simp]
theorem coreIsoMk_inv_left_iso {A B : CostructuredArrow F.core Y} (e : A.left.of ≅ B.left.of)
    (h : F.map e.hom ≫ B.hom.iso.hom = A.hom.iso.hom) :
    (coreIsoMk e h).inv.left.iso = e.symm := (rfl)

/-- A natural isomorphism between functors to this category, from isomorphisms of `C` that are
compatible with the isomorphisms to `Y` and natural in `C`. -/
def coreNatIsoMk {J : Type*} [Category* J] {P Q : J ⥤ CostructuredArrow F.core Y}
    (e : ∀ j, (P.obj j).left.of ≅ (Q.obj j).left.of)
    (h : ∀ j, F.map (e j).hom ≫ (Q.obj j).hom.iso.hom = (P.obj j).hom.iso.hom)
    (naturality : ∀ ⦃i j : J⦄ (u : i ⟶ j), (P.map u).left.iso.hom ≫ (e j).hom =
      (e i).hom ≫ (Q.map u).left.iso.hom) : P ≅ Q :=
  NatIso.ofComponents (fun j ↦ coreIsoMk (e j) (h j)) fun u ↦ core_hom_ext (by
    simpa using naturality u)

section NatIso

variable {J : Type*} [Category* J] {P Q : J ⥤ CostructuredArrow F.core Y}
  (e : ∀ j, (P.obj j).left.of ≅ (Q.obj j).left.of)
  (h : ∀ j, F.map (e j).hom ≫ (Q.obj j).hom.iso.hom = (P.obj j).hom.iso.hom)
  (naturality : ∀ ⦃i j : J⦄ (u : i ⟶ j), (P.map u).left.iso.hom ≫ (e j).hom =
    (e i).hom ≫ (Q.map u).left.iso.hom) (j : J)

@[simp]
theorem coreNatIsoMk_hom_app_left_iso :
    ((coreNatIsoMk e h naturality).hom.app j).left.iso = e j := (rfl)

@[simp]
theorem coreNatIsoMk_inv_app_left_iso :
    ((coreNatIsoMk e h naturality).inv.app j).left.iso = (e j).symm := (rfl)

end NatIso

section Map

variable {F' : C' ⥤ D'} {Y' : Core D'} {H : C ⥤ C'} {G : D ⥤ D'}

/-- Functors `H : C ⥤ C'` and `G : D ⥤ D'` with isomorphisms `α : H ⋙ F' ≅ F ⋙ G` and
`β : G Y ≅ Y'` send a pair `(X, φ)` to `H X` with the isomorphism `F' (H X) ≅ G (F X) ≅ G Y ≅ Y'`.
This is `CategoryTheory.CostructuredArrow.map₂` for the functors on the cores. -/
-- Exposed, since the object underlying a value of this functor occurs in the type of its
-- isomorphism to `Y'`.
@[expose]
def coreMap₂ (α : H ⋙ F' ≅ F ⋙ G) (β : G.obj Y.of ≅ Y'.of) :
    CostructuredArrow F.core Y ⥤ CostructuredArrow F'.core Y' :=
  map₂ (F := H.core) (G := G.core) α.core.hom (Core.isoMk (x := G.core.obj Y) β).hom

variable (α : H ⋙ F' ≅ F ⋙ G) (β : G.obj Y.of ≅ Y'.of)

@[simp]
theorem coreMap₂_obj_left_of (A : CostructuredArrow F.core Y) :
    ((coreMap₂ α β).obj A).left.of = H.obj A.left.of := rfl

@[simp]
theorem coreMap₂_obj_hom_iso (A : CostructuredArrow F.core Y) :
    ((coreMap₂ α β).obj A).hom.iso = α.app A.left.of ≪≫ G.mapIso A.hom.iso ≪≫ β :=
  Iso.ext (by simp [coreMap₂])

@[simp]
theorem coreMap₂_map_left_iso {A B : CostructuredArrow F.core Y} (g : A ⟶ B) :
    ((coreMap₂ α β).map g).left.iso = H.mapIso g.left.iso := (rfl)

/-- The functor induced by an equivalence `H` and a fully faithful functor `G` is an equivalence. -/
instance isEquivalence_coreMap₂ [H.IsEquivalence] [G.Full] [G.Faithful] :
    (coreMap₂ α β).IsEquivalence := by
  have : H.core.IsEquivalence := H.asEquivalence.core.isEquivalence_functor
  exact isEquivalenceMap₂ _ _

end Map

end CategoryTheory.CostructuredArrow
