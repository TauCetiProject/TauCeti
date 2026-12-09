/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Bicategory

/-!
# Boundary changes and parallel pasting

Horizontal globular cells and isomorphisms can act on the top or bottom boundaries of a
horizontal pasting. Pasting the two globular cells gives the action on the composite boundary.
These formulas allow iterated pastings with arbitrary or represented boundaries to be flattened
before applying associativity. Transposition supplies the corresponding vertical formulas.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)
  {a b c d e f : O}
  {p p' : Edge H a b} {q q' : Edge H b c}
  {r r' : Edge H d e} {t t' : Edge H e f}
  {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}

/-- Paste two invertible horizontal globular cells. The result has the composite edges
as its explicit boundary, so it can act on arbitrary cells without unfolding a functor. -/
def hCompIso (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    D.HorizontalIso (edgeComp H p q) (edgeComp H p' q') :=
  { D.hCompFunctor.mapIso (ep.prod eq) with
    hom := ⟨D.hComp ep.hom.cell eq.hom.cell⟩
    inv := ⟨D.hComp ep.inv.cell eq.inv.cell⟩ }

/-- Globular isomorphism pasting is the action of the composition bifunctor. -/
theorem hCompIso_def (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    D.hCompIso ep eq = D.hCompFunctor.mapIso (ep.prod eq) := (rfl)

@[simp]
theorem hCompIso_hom_cell (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).hom.cell = D.hComp ep.hom.cell eq.hom.cell := (rfl)

@[simp]
theorem hCompIso_inv_cell (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).inv.cell = D.hComp ep.inv.cell eq.inv.cell := (rfl)

/-- Pasting with an identity is right whiskering of globular isomorphisms. -/
@[simp]
theorem hCompIso_refl_right (ep : D.HorizontalIso p p') (q : Edge H b c) :
    D.hCompIso ep (Iso.refl (⟨q⟩ : D.HorizontalGlobular b c)) =
      (D.hWhiskerRight q).mapIso ep := by
  rw [hCompIso_def]
  rfl

/-- Pasting with an identity on the left is left whiskering of globular isomorphisms. -/
@[simp]
theorem hCompIso_refl_left (p : Edge H a b) (eq : D.HorizontalIso q q') :
    D.hCompIso (Iso.refl (⟨p⟩ : D.HorizontalGlobular a b)) eq =
      (D.hWhiskerLeft p).mapIso eq := by
  rw [hCompIso_def]
  rfl

/-- Pasting two globular isomorphisms decomposes as right whiskering followed by left
whiskering in `D.HorizontalBicategory`. -/
theorem hCompIso_hom_eq_whiskerRight_comp_whiskerLeft (ep : D.HorizontalIso p p')
    (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).hom =
      @CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk p') ep.hom (HorizontalGlobular.mk q) ≫
        @CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p') (HorizontalGlobular.mk q)
          (HorizontalGlobular.mk q') eq.hom := by
  apply HorizontalGlobular.hom_ext
  rw [hCompIso_hom_cell, HorizontalBicategory.hComp_cell]

/-- Pasting two globular isomorphisms decomposes as left whiskering followed by right
whiskering in `D.HorizontalBicategory`. -/
theorem hCompIso_hom_eq_whiskerLeft_comp_whiskerRight (ep : D.HorizontalIso p p')
    (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).hom =
      @CategoryTheory.Bicategory.whiskerLeft D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk q) (HorizontalGlobular.mk q') eq.hom ≫
        @CategoryTheory.Bicategory.whiskerRight D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
          (HorizontalGlobular.mk p) (HorizontalGlobular.mk p') ep.hom
          (HorizontalGlobular.mk q') :=
  (D.hCompIso_hom_eq_whiskerRight_comp_whiskerLeft ep eq).trans
    (@CategoryTheory.Bicategory.whisker_exchange D.HorizontalBicategory _ ⟨a⟩ ⟨b⟩ ⟨c⟩
      (HorizontalGlobular.mk p) (HorizontalGlobular.mk p')
      (HorizontalGlobular.mk q) (HorizontalGlobular.mk q') ep.hom eq.hom).symm

/-- Pasting respects composition of globular isomorphisms in both arguments. -/
@[simp]
theorem hCompIso_trans {p'' : Edge H a b} {q'' : Edge H b c}
    (ep : D.HorizontalIso p p') (ep' : D.HorizontalIso p' p'')
    (eq : D.HorizontalIso q q') (eq' : D.HorizontalIso q' q'') :
    D.hCompIso (ep ≪≫ ep') (eq ≪≫ eq') = D.hCompIso ep eq ≪≫ D.hCompIso ep' eq' := by
  simp only [hCompIso_def]
  exact D.hCompFunctor.mapIso_trans (ep.prod eq) (ep'.prod eq')

/-- Pasting with an identity edge contributes only the right-unit boundary transports. -/
theorem hCompIso_id_right (ep : D.HorizontalIso p p') :
    D.hCompIso ep (Iso.refl (⟨edgeId H b⟩ : D.HorizontalGlobular b b)) =
      eqToIso (congrArg HorizontalGlobular.mk (Category.comp_id (self := H) p)) ≪≫ ep ≪≫
        eqToIso (congrArg HorizontalGlobular.mk (Category.comp_id (self := H) p').symm) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  simp only [hCompIso_hom_cell, Iso.refl_hom, HorizontalGlobular.id_cell, ← D.hId_id]
  exact D.hComp_hId ep.hom.cell

/-- Horizontal pasting of globular isomorphisms is associative up to boundary transports. -/
theorem hCompIso_assoc {g : O} {u u' : Edge H c g}
    (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') (eu : D.HorizontalIso u u') :
    D.hCompIso (D.hCompIso ep eq) eu =
      eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := H) p q u)) ≪≫
        D.hCompIso ep (D.hCompIso eq eu) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := H) p' q' u').symm) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  simp only [hCompIso_hom_cell]
  exact D.hComp_assoc ep.hom.cell eq.hom.cell eu.hom.cell

/-- Prepending on both top boundaries commutes with horizontal pasting. -/
theorem hComp_prependTop_prependTop (σp : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (σq : (⟨q'⟩ : D.HorizontalGlobular b c) ⟶ ⟨q⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.prependTop σp α) (D.prependTop σq β) =
      D.prependTop (D.hCompFunctor.map (Prod.mkHom σp σq)) (D.hComp α β) := by
  dsimp only [hCompFunctor]
  simp only [prependTop_def, hComp_cast_cast, D.interchange]

/-- Appending on both bottom boundaries commutes with horizontal pasting. -/
theorem hComp_appendBottom_appendBottom (σr : (⟨r⟩ : D.HorizontalGlobular d e) ⟶ ⟨r'⟩)
    (σt : (⟨t⟩ : D.HorizontalGlobular e f) ⟶ ⟨t'⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.appendBottom σr α) (D.appendBottom σt β) =
      D.appendBottom (D.hCompFunctor.map (Prod.mkHom σr σt)) (D.hComp α β) := by
  dsimp only [hCompFunctor]
  simp only [appendBottom_def, hComp_cast_cast, D.interchange]

/-- Prepending on the top boundary of the left factor prepends the right-whiskered globular
cell onto the pasted cell. -/
theorem hComp_prependTop_left (σp : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.prependTop σp α) β =
      D.prependTop ((D.hWhiskerRight q).map σp) (D.hComp α β) := by
  dsimp only [hWhiskerRight, Functor.comp_map, Prod.sectL]
  simpa only [D.prependTop_id] using D.hComp_prependTop_prependTop σp (𝟙 _) α β

/-- Prepending on the top boundary of the right factor prepends the left-whiskered globular
cell onto the pasted cell. -/
theorem hComp_prependTop_right (σq : (⟨q'⟩ : D.HorizontalGlobular b c) ⟶ ⟨q⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (D.prependTop σq β) =
      D.prependTop ((D.hWhiskerLeft p).map σq) (D.hComp α β) := by
  dsimp only [hWhiskerLeft, Functor.comp_map, Prod.sectR]
  simpa only [D.prependTop_id] using D.hComp_prependTop_prependTop (𝟙 _) σq α β

/-- Appending on the bottom boundary of the left factor appends the right-whiskered globular
cell onto the pasted cell. -/
theorem hComp_appendBottom_left (σr : (⟨r⟩ : D.HorizontalGlobular d e) ⟶ ⟨r'⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.appendBottom σr α) β =
      D.appendBottom ((D.hWhiskerRight t).map σr) (D.hComp α β) := by
  dsimp only [hWhiskerRight, Functor.comp_map, Prod.sectL]
  simpa only [D.appendBottom_id] using D.hComp_appendBottom_appendBottom σr (𝟙 _) α β

/-- Appending on the bottom boundary of the right factor appends the left-whiskered globular
cell onto the pasted cell. -/
theorem hComp_appendBottom_right (σt : (⟨t⟩ : D.HorizontalGlobular e f) ⟶ ⟨t'⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (D.appendBottom σt β) =
      D.appendBottom ((D.hWhiskerLeft r).map σt) (D.hComp α β) := by
  dsimp only [hWhiskerLeft, Functor.comp_map, Prod.sectR]
  simpa only [D.appendBottom_id] using D.hComp_appendBottom_appendBottom (𝟙 _) σt α β

/-- Changing both top boundaries commutes with horizontal pasting. -/
theorem hComp_changeTop_changeTop (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.changeTop ep α) (D.changeTop eq β) =
      D.changeTop (D.hCompIso ep eq) (D.hComp α β) := by
  rw [changeTop_eq_prependTop, changeTop_eq_prependTop, changeTop_eq_prependTop]
  exact D.hComp_prependTop_prependTop ep.inv eq.inv α β

/-- Changing both bottom boundaries commutes with horizontal pasting. -/
theorem hComp_changeBottom_changeBottom (er : D.HorizontalIso r r') (et : D.HorizontalIso t t')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.changeBottom er α) (D.changeBottom et β) =
      D.changeBottom (D.hCompIso er et) (D.hComp α β) := by
  rw [changeBottom_eq_appendBottom, changeBottom_eq_appendBottom, changeBottom_eq_appendBottom]
  exact D.hComp_appendBottom_appendBottom er.hom et.hom α β

/-- A change of the top boundary of the left factor changes the pasted top by pasting
its comparison with an identity. -/
theorem hComp_changeTop_left (ep : D.HorizontalIso p p')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.changeTop ep α) β =
      D.changeTop (D.hCompIso ep (Iso.refl _)) (D.hComp α β) := by
  simpa only [D.changeTop_refl] using D.hComp_changeTop_changeTop ep (Iso.refl _) α β

/-- A change of the top boundary of the right factor changes the pasted top by pasting
an identity with its comparison. -/
theorem hComp_changeTop_right (eq : D.HorizontalIso q q')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (D.changeTop eq β) =
      D.changeTop (D.hCompIso (Iso.refl _) eq) (D.hComp α β) := by
  simpa only [D.changeTop_refl] using D.hComp_changeTop_changeTop (Iso.refl _) eq α β

/-- A change of the bottom boundary of the left factor changes the pasted bottom by
pasting its comparison with an identity. -/
theorem hComp_changeBottom_left (er : D.HorizontalIso r r')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.changeBottom er α) β =
      D.changeBottom (D.hCompIso er (Iso.refl _)) (D.hComp α β) := by
  simpa only [D.changeBottom_refl] using D.hComp_changeBottom_changeBottom er (Iso.refl _) α β

/-- A change of the bottom boundary of the right factor changes the pasted bottom by
pasting an identity with its comparison. -/
theorem hComp_changeBottom_right (et : D.HorizontalIso t t')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (D.changeBottom et β) =
      D.changeBottom (D.hCompIso (Iso.refl _) et) (D.hComp α β) := by
  simpa only [D.changeBottom_refl] using D.hComp_changeBottom_changeBottom (Iso.refl _) et α β

end TauCeti.StrictDoubleCategory
