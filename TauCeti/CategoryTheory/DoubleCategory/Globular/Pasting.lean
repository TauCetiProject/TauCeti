/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Globular.Basic

/-!
# Boundary changes and parallel pasting

Horizontal globular cells (both arbitrary and invertible) can act on the top or bottom
boundaries of a horizontal pasting. Pasting the two boundary cells gives the action on the
composite boundary. These formulas allow iterated pastings with represented boundaries to be
flattened before applying associativity. Transposition supplies the corresponding vertical
formulas.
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

/-- Paste two horizontal globular cells. The result has the composite edges as its explicit
boundary, so it can act on arbitrary cells without unfolding a functor. -/
def hCompHom (σp : (⟨p⟩ : D.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    (⟨edgeComp H p q⟩ : D.HorizontalGlobular a c) ⟶ ⟨edgeComp H p' q'⟩ :=
  ⟨D.hComp σp.cell σq.cell⟩

/-- Globular cell pasting is the action of the composition bifunctor. -/
theorem hCompHom_def (σp : (⟨p⟩ : D.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    D.hCompHom σp σq = D.hCompFunctor.map ((σp, σq) : (⟨p⟩, ⟨q⟩) ⟶ (⟨p'⟩, ⟨q'⟩)) := (rfl)

@[simp]
theorem hCompHom_cell (σp : (⟨p⟩ : D.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σq : (⟨q⟩ : D.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    (D.hCompHom σp σq).cell = D.hComp σp.cell σq.cell := (rfl)

theorem id_hCompHom_id (p : Edge H a b) (q : Edge H b c) :
    D.hCompHom (𝟙 (⟨p⟩ : D.HorizontalGlobular a b)) (𝟙 (⟨q⟩ : D.HorizontalGlobular b c)) =
      𝟙 (⟨edgeComp H p q⟩ : D.HorizontalGlobular a c) :=
  D.hCompFunctor.map_id (⟨p⟩, ⟨q⟩)

@[simp]
theorem hCompHom_comp {p'' : Edge H a b} {q'' : Edge H b c}
    (σp : (⟨p⟩ : D.HorizontalGlobular a b) ⟶ ⟨p'⟩)
    (σp' : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p''⟩)
    (σq : (⟨q⟩ : D.HorizontalGlobular b c) ⟶ ⟨q'⟩)
    (σq' : (⟨q'⟩ : D.HorizontalGlobular b c) ⟶ ⟨q''⟩) :
    D.hCompHom (σp ≫ σp') (σq ≫ σq') = D.hCompHom σp σq ≫ D.hCompHom σp' σq' := by
  apply HorizontalGlobular.hom_ext
  simp [D.interchange]

/-- Pasting with an identity on the right is right whiskering of horizontal globular cells. -/
@[simp]
theorem hCompHom_id (σp : (⟨p⟩ : D.HorizontalGlobular a b) ⟶ ⟨p'⟩) (q : Edge H b c) :
    D.hCompHom σp (𝟙 (⟨q⟩ : D.HorizontalGlobular b c)) = (D.hWhiskerRight q).map σp := by
  apply HorizontalGlobular.hom_ext
  simp

/-- Pasting with an identity on the left is left whiskering of horizontal globular cells. -/
@[simp]
theorem id_hCompHom (p : Edge H a b) (σq : (⟨q⟩ : D.HorizontalGlobular b c) ⟶ ⟨q'⟩) :
    D.hCompHom (𝟙 (⟨p⟩ : D.HorizontalGlobular a b)) σq = (D.hWhiskerLeft p).map σq := by
  apply HorizontalGlobular.hom_ext
  simp

/-- Paste two invertible horizontal globular cells. The result has the composite edges
as its explicit boundary, so it can act on arbitrary cells without unfolding a functor. -/
def hCompIso (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    D.HorizontalIso (edgeComp H p q) (edgeComp H p' q') :=
  { D.hCompFunctor.mapIso (ep.prod eq) with
    hom := D.hCompHom ep.hom eq.hom
    inv := D.hCompHom ep.inv eq.inv }

/-- Globular isomorphism pasting is the action of the composition bifunctor. -/
theorem hCompIso_def (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    D.hCompIso ep eq = D.hCompFunctor.mapIso (ep.prod eq) := (rfl)

@[simp]
theorem hCompIso_hom (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).hom = D.hCompHom ep.hom eq.hom := (rfl)

@[simp]
theorem hCompIso_inv (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).inv = D.hCompHom ep.inv eq.inv := (rfl)

theorem hCompIso_hom_cell (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).hom.cell = D.hComp ep.hom.cell eq.hom.cell := (rfl)

theorem hCompIso_inv_cell (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).inv.cell = D.hComp ep.inv.cell eq.inv.cell := (rfl)

/-- Pasting with an identity on the left is left whiskering of globular isomorphisms. -/
@[simp]
theorem hCompIso_refl_left (p : Edge H a b) (eq : D.HorizontalIso q q') :
    D.hCompIso (Iso.refl (⟨p⟩ : D.HorizontalGlobular a b)) eq =
      (D.hWhiskerLeft p).mapIso eq := by
  apply Iso.ext
  exact D.id_hCompHom p eq.hom

/-- Pasting with an identity is right whiskering of globular isomorphisms. -/
@[simp]
theorem hCompIso_refl_right (ep : D.HorizontalIso p p') (q : Edge H b c) :
    D.hCompIso ep (Iso.refl (⟨q⟩ : D.HorizontalGlobular b c)) =
      (D.hWhiskerRight q).mapIso ep := by
  rw [hCompIso_def]
  rfl

/-- Inverting a horizontal pasting of globular isomorphisms pastes the inverses. -/
@[simp]
theorem hCompIso_symm (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') :
    (D.hCompIso ep eq).symm = D.hCompIso ep.symm eq.symm :=
  Iso.ext (by simp only [Iso.symm_hom, hCompIso_inv, hCompIso_hom])

/-- Pasting equality globular isomorphisms yields the equality isomorphism on the composite
edges. -/
@[simp]
theorem hCompIso_eqToIso (hp : p = p') (hq : q = q') :
    D.hCompIso (eqToIso (congrArg HorizontalGlobular.mk hp))
        (eqToIso (congrArg HorizontalGlobular.mk hq)) =
      eqToIso (congrArg HorizontalGlobular.mk (congrArg₂ (edgeComp H) hp hq)) := by
  subst hp hq
  simp

/-- Pasting respects composition of globular isomorphisms in both arguments. -/
@[simp]
theorem hCompIso_trans {p'' : Edge H a b} {q'' : Edge H b c}
    (ep : D.HorizontalIso p p') (ep' : D.HorizontalIso p' p'')
    (eq : D.HorizontalIso q q') (eq' : D.HorizontalIso q' q'') :
    D.hCompIso (ep ≪≫ ep') (eq ≪≫ eq') = D.hCompIso ep eq ≪≫ D.hCompIso ep' eq' := by
  simp only [hCompIso_def]
  exact D.hCompFunctor.mapIso_trans (ep.prod eq) (ep'.prod eq')

/-- Pasting respects composition of globular isomorphisms in both arguments,
reassociated with a trailing isomorphism. -/
theorem hCompIso_trans_assoc {p'' : Edge H a b} {q'' : Edge H b c} {s : Edge H a c}
    (ep : D.HorizontalIso p p') (ep' : D.HorizontalIso p' p'')
    (eq : D.HorizontalIso q q') (eq' : D.HorizontalIso q' q'')
    (es : D.HorizontalIso (edgeComp H p'' q'') s) :
    D.hCompIso (ep ≪≫ ep') (eq ≪≫ eq') ≪≫ es =
      D.hCompIso ep eq ≪≫ D.hCompIso ep' eq' ≪≫ es := by
  rw [D.hCompIso_trans, Iso.trans_assoc]

/-- Pasting a composite isomorphism on the left splits into pasting with the first factor
followed by pasting the second factor with an identity. -/
theorem hCompIso_trans_left {p'' : Edge H a b}
    (ep : D.HorizontalIso p p') (ep' : D.HorizontalIso p' p'')
    (eq : D.HorizontalIso q q') :
    D.hCompIso (ep ≪≫ ep') eq =
      D.hCompIso ep eq ≪≫ D.hCompIso ep' (Iso.refl _) := by
  rw [← D.hCompIso_trans, Iso.trans_refl]

/-- Pasting a composite isomorphism on the right splits into pasting with the first factor
followed by pasting an identity with the second factor. -/
theorem hCompIso_trans_right {q'' : Edge H b c}
    (ep : D.HorizontalIso p p')
    (eq : D.HorizontalIso q q') (eq' : D.HorizontalIso q' q'') :
    D.hCompIso ep (eq ≪≫ eq') =
      D.hCompIso ep eq ≪≫ D.hCompIso (Iso.refl _) eq' := by
  rw [← D.hCompIso_trans, Iso.trans_refl]

/-- Pasting an isomorphism on the left with an identity cancels its inverse pasted on the left
with the same identity. -/
theorem hCompIso_self_symm_left (ep : D.HorizontalIso p p') (q : Edge H b c) :
    D.hCompIso ep (Iso.refl (⟨q⟩ : D.HorizontalGlobular b c)) ≪≫
      D.hCompIso ep.symm (Iso.refl (⟨q⟩ : D.HorizontalGlobular b c)) =
        Iso.refl _ := by
  apply Iso.ext
  simp only [Iso.trans_hom, hCompIso_hom, Iso.symm_hom, Iso.refl_hom, ← D.hCompHom_comp,
    Iso.hom_inv_id, Category.id_comp, D.id_hCompHom_id]

/-- Reassociated form of `hCompIso_self_symm_left`. -/
theorem hCompIso_self_symm_left_assoc {s : Edge H a c}
    (ep : D.HorizontalIso p p') (q : Edge H b c)
    (es : D.HorizontalIso (edgeComp H p q) s) :
    D.hCompIso ep (Iso.refl (⟨q⟩ : D.HorizontalGlobular b c)) ≪≫
      D.hCompIso ep.symm (Iso.refl (⟨q⟩ : D.HorizontalGlobular b c)) ≪≫ es = es := by
  rw [← Iso.trans_assoc, D.hCompIso_self_symm_left, Iso.refl_trans]

/-- Pasting an isomorphism on the right with an identity cancels its inverse pasted on the
right with the same identity. -/
theorem hCompIso_self_symm_right (p : Edge H a b) (eq : D.HorizontalIso q q') :
    D.hCompIso (Iso.refl (⟨p⟩ : D.HorizontalGlobular a b)) eq ≪≫
      D.hCompIso (Iso.refl (⟨p⟩ : D.HorizontalGlobular a b)) eq.symm =
        Iso.refl _ := by
  apply Iso.ext
  simp only [Iso.trans_hom, hCompIso_hom, Iso.symm_hom, Iso.refl_hom, ← D.hCompHom_comp,
    Iso.hom_inv_id, Category.id_comp, D.id_hCompHom_id]

/-- Reassociated form of `hCompIso_self_symm_right`. -/
theorem hCompIso_self_symm_right_assoc {s : Edge H a c}
    (p : Edge H a b) (eq : D.HorizontalIso q q')
    (es : D.HorizontalIso (edgeComp H p q) s) :
    D.hCompIso (Iso.refl (⟨p⟩ : D.HorizontalGlobular a b)) eq ≪≫
      D.hCompIso (Iso.refl (⟨p⟩ : D.HorizontalGlobular a b)) eq.symm ≪≫ es = es := by
  rw [← Iso.trans_assoc, D.hCompIso_self_symm_right, Iso.refl_trans]

/-- Pasting with an identity edge on the left contributes only the left-unit boundary
transports. -/
theorem hCompIso_id_left (eq : D.HorizontalIso q q') :
    D.hCompIso (Iso.refl (⟨edgeId H b⟩ : D.HorizontalGlobular b b)) eq =
      eqToIso (congrArg HorizontalGlobular.mk (Category.id_comp (self := H) q)) ≪≫ eq ≪≫
        eqToIso (congrArg HorizontalGlobular.mk (Category.id_comp (self := H) q').symm) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  simp only [hCompIso_hom_cell, Iso.refl_hom, HorizontalGlobular.id_cell, ← D.hId_id]
  exact D.hId_hComp eq.hom.cell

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

/-- Pasting of horizontal globular isomorphisms is associative up to edge-associativity
transports. -/
theorem hCompIso_assoc {d' : O} {s s' : Edge H c d'}
    (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q') (es : D.HorizontalIso s s') :
    D.hCompIso (D.hCompIso ep eq) es =
      eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := H) p q s)) ≪≫
        D.hCompIso ep (D.hCompIso eq es) ≪≫
        eqToIso (congrArg HorizontalGlobular.mk (Category.assoc (self := H) p' q' s').symm) := by
  apply Iso.ext
  apply HorizontalGlobular.hom_ext
  simp only [Iso.trans_hom, eqToIso.hom]
  rw [HorizontalGlobular.eqToHom_comp_eqToHom_cell]
  simp only [hCompIso_hom_cell]
  exact D.hComp_assoc ep.hom.cell eq.hom.cell es.hom.cell

/-- Prepending on both top boundaries commutes with horizontal pasting. -/
theorem hComp_prependTop_prependTop
    (σp : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (σq : (⟨q'⟩ : D.HorizontalGlobular b c) ⟶ ⟨q⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.prependTop σp α) (D.prependTop σq β) =
      D.prependTop (D.hCompHom σp σq) (D.hComp α β) := by
  simp only [prependTop_def, hCompHom_cell, hComp_cast_cast, D.interchange]

/-- Appending on both bottom boundaries commutes with horizontal pasting. -/
theorem hComp_appendBottom_appendBottom
    (σr : (⟨r⟩ : D.HorizontalGlobular d e) ⟶ ⟨r'⟩)
    (σt : (⟨t⟩ : D.HorizontalGlobular e f) ⟶ ⟨t'⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.appendBottom σr α) (D.appendBottom σt β) =
      D.appendBottom (D.hCompHom σr σt) (D.hComp α β) := by
  simp only [appendBottom_def, hCompHom_cell, hComp_cast_cast, D.interchange]

/-- Prepending on the top boundary of the left factor prepends the right-whiskered globular
cell onto the horizontal pasting. -/
theorem hComp_prependTop_left (σp : (⟨p'⟩ : D.HorizontalGlobular a b) ⟶ ⟨p⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.prependTop σp α) β =
      D.prependTop ((D.hWhiskerRight q).map σp) (D.hComp α β) := by
  have h := D.hComp_prependTop_prependTop σp (𝟙 (⟨q⟩ : D.HorizontalGlobular b c)) α β
  rw [D.prependTop_id, D.hCompHom_id] at h
  exact h

/-- Prepending on the top boundary of the right factor prepends the left-whiskered globular
cell onto the horizontal pasting. -/
theorem hComp_prependTop_right (σq : (⟨q'⟩ : D.HorizontalGlobular b c) ⟶ ⟨q⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (D.prependTop σq β) =
      D.prependTop ((D.hWhiskerLeft p).map σq) (D.hComp α β) := by
  have h := D.hComp_prependTop_prependTop (𝟙 (⟨p⟩ : D.HorizontalGlobular a b)) σq α β
  rw [D.prependTop_id, D.id_hCompHom] at h
  exact h

/-- Appending on the bottom boundary of the left factor appends the right-whiskered globular
cell onto the horizontal pasting. -/
theorem hComp_appendBottom_left (σr : (⟨r⟩ : D.HorizontalGlobular d e) ⟶ ⟨r'⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.appendBottom σr α) β =
      D.appendBottom ((D.hWhiskerRight t).map σr) (D.hComp α β) := by
  have h := D.hComp_appendBottom_appendBottom σr (𝟙 (⟨t⟩ : D.HorizontalGlobular e f)) α β
  rw [D.appendBottom_id, D.hCompHom_id] at h
  exact h

/-- Appending on the bottom boundary of the right factor appends the left-whiskered globular
cell onto the horizontal pasting. -/
theorem hComp_appendBottom_right (σt : (⟨t⟩ : D.HorizontalGlobular e f) ⟶ ⟨t'⟩)
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp α (D.appendBottom σt β) =
      D.appendBottom ((D.hWhiskerLeft r).map σt) (D.hComp α β) := by
  have h := D.hComp_appendBottom_appendBottom (𝟙 (⟨r⟩ : D.HorizontalGlobular d e)) σt α β
  rw [D.appendBottom_id, D.id_hCompHom] at h
  exact h

/-- Changing both top boundaries commutes with horizontal pasting. -/
theorem hComp_changeTop_changeTop (ep : D.HorizontalIso p p') (eq : D.HorizontalIso q q')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.changeTop ep α) (D.changeTop eq β) =
      D.changeTop (D.hCompIso ep eq) (D.hComp α β) := by
  rw [D.changeTop_eq_prependTop, D.changeTop_eq_prependTop, D.changeTop_eq_prependTop]
  exact D.hComp_prependTop_prependTop ep.inv eq.inv α β

/-- Changing both bottom boundaries commutes with horizontal pasting. -/
theorem hComp_changeBottom_changeBottom (er : D.HorizontalIso r r') (et : D.HorizontalIso t t')
    (α : D.Cell p r l m) (β : D.Cell q t m n) :
    D.hComp (D.changeBottom er α) (D.changeBottom et β) =
      D.changeBottom (D.hCompIso er et) (D.hComp α β) := by
  rw [D.changeBottom_eq_appendBottom, D.changeBottom_eq_appendBottom,
    D.changeBottom_eq_appendBottom]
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
