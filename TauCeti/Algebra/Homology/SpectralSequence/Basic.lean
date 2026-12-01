/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.SpectralSequence.Basic

/-!
# Morphisms, isomorphisms, and rebasing of spectral sequences

The components of an isomorphism `e : E ≅ E'` of spectral sequences at each position of each page
are inverse to each other (`CategoryTheory.SpectralSequence.hom_inv_id_hom_f`,
`CategoryTheory.SpectralSequence.inv_hom_id_hom_f`). Any isomorphism of spectral sequences
induces isomorphisms on every page (`CategoryTheory.SpectralSequence.isIso_hom_of_isIso`), and a
morphism of spectral sequences commutes with the inverses of the isomorphisms between the
homology of a page and the next page (`CategoryTheory.SpectralSequence.Hom.hom_f_comp_iso_inv`).
Isomorphic spectral sequences have the same vanishing differentials on every page
(`CategoryTheory.SpectralSequence.page_d_eq_zero_iff_of_iso`).

This file also defines rebasing a spectral sequence to start at a later page `s ≥ r₀`
(`CategoryTheory.SpectralSequence.fromPage`, `CategoryTheory.SpectralSequence.Hom.fromPage`,
`CategoryTheory.SpectralSequence.fromPageFunctor`).
-/

public section

namespace CategoryTheory.SpectralSequence

open Limits

universe v u

variable {C κ : Type*} [Category* C] [Abelian C] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  {E E' : SpectralSequence C c r₀}

/-- The component of `e.hom` at `pq` on the page `r` followed by that of `e.inv` is the
identity. -/
@[reassoc (attr := simp)]
lemma hom_inv_id_hom_f (e : E ≅ E') (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    (e.hom.hom r hr).f pq ≫ (e.inv.hom r hr).f pq = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, ← comp_hom _ _ r hr, e.hom_inv_id, id_hom,
    HomologicalComplex.id_f]

/-- The component of `e.inv` at `pq` on the page `r` followed by that of `e.hom` is the
identity. -/
@[reassoc (attr := simp)]
lemma inv_hom_id_hom_f (e : E ≅ E') (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    (e.inv.hom r hr).f pq ≫ (e.hom.hom r hr).f pq = 𝟙 _ := by
  rw [← HomologicalComplex.comp_f, ← comp_hom _ _ r hr, e.inv_hom_id, id_hom,
    HomologicalComplex.id_f]

/-- An isomorphism of spectral sequences induces an isomorphism on every page. -/
instance isIso_hom_of_isIso (f : E ⟶ E') [IsIso f] (r : ℤ) (hr : r₀ ≤ r) :
    IsIso (f.hom r hr) :=
  Functor.map_isIso (pageFunctor C c r₀ r hr) f

/-- A morphism of spectral sequences commutes with the inverses of the isomorphisms between the
homology of a page and the next page: this is the inverse form of `Hom.comm`. -/
@[reassoc]
lemma Hom.hom_f_comp_iso_inv (f : E ⟶ E') (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r' := by lia)
    (hr : r₀ ≤ r := by lia) :
    (f.hom r').f pq ≫ (E'.iso r r' pq hrr' hr).inv =
      (E.iso r r' pq hrr' hr).inv ≫ HomologicalComplex.homologyMap (f.hom r hr) pq := by
  rw [Iso.comp_inv_eq, Category.assoc, f.comm r r' pq hrr' hr, Iso.inv_hom_id_assoc]

/-- Isomorphic spectral sequences have the same vanishing differentials on every page. -/
lemma page_d_eq_zero_iff_of_iso (e : E ≅ E') (r : ℤ) (hr : r₀ ≤ r) (i j : κ) :
    (E.page r hr).d i j = 0 ↔ (E'.page r hr).d i j = 0 := by
  have hcomm := (e.hom.hom r hr).comm i j
  exact ⟨fun h ↦ (cancel_epi ((e.hom.hom r hr).f i)).mp (by rw [comp_zero, hcomm, h, zero_comp]),
    fun h ↦ (cancel_mono ((e.hom.hom r hr).f j)).mp (by rw [zero_comp, ← hcomm, h, comp_zero])⟩

section FromPage

variable (E : SpectralSequence C c r₀)

/-- Rebase a spectral sequence `E` starting at page `r₀` to start at a later page `s ≥ r₀`. -/
abbrev fromPage (s : ℤ) (hs : r₀ ≤ s := by lia) : SpectralSequence C c s where
  page r hr := E.page r (hs.trans hr)
  iso r r' pq hrr' hr := E.iso r r' pq hrr' (hs.trans hr)

@[simp]
lemma fromPage_page (s : ℤ) (hs : r₀ ≤ s) (r : ℤ) (hr : s ≤ r) :
    (E.fromPage s hs).page r hr = E.page r (hs.trans hr) := rfl

@[simp]
lemma fromPage_iso (s : ℤ) (hs : r₀ ≤ s) (r r' : ℤ) (pq : κ) (hrr' : r + 1 = r') (hr : s ≤ r) :
    (E.fromPage s hs).iso r r' pq hrr' hr = E.iso r r' pq hrr' (hs.trans hr) := rfl

/-- Restrict a morphism of spectral sequences to start at a later page `s ≥ r₀`. -/
def Hom.fromPage {E E' : SpectralSequence C c r₀} (f : E ⟶ E') (s : ℤ)
    (hs : r₀ ≤ s := by lia) : E.fromPage s hs ⟶ E'.fromPage s hs where
  hom r hr := f.hom r (hs.trans hr)
  comm r r' pq hrr' hr := f.comm r r' pq hrr' (hs.trans hr)

@[simp]
lemma Hom.fromPage_hom {E E' : SpectralSequence C c r₀} (f : E ⟶ E') (s : ℤ) (hs : r₀ ≤ s)
    (r : ℤ) (hr : s ≤ r) : (f.fromPage s hs).hom r hr = f.hom r (hs.trans hr) := (rfl)

@[simp]
lemma Hom.fromPage_id (E : SpectralSequence C c r₀) (s : ℤ) (hs : r₀ ≤ s) :
    (𝟙 E : E ⟶ E).fromPage s hs = 𝟙 (E.fromPage s hs) :=
  (rfl)

@[simp]
lemma Hom.fromPage_comp {E E' E'' : SpectralSequence C c r₀} (f : E ⟶ E') (g : E' ⟶ E'')
    (s : ℤ) (hs : r₀ ≤ s) :
    (f ≫ g).fromPage s hs = f.fromPage s hs ≫ g.fromPage s hs :=
  (rfl)

@[simp]
lemma Hom.fromPage_self {E E' : SpectralSequence C c r₀} (f : E ⟶ E') :
    f.fromPage r₀ le_rfl = f :=
  (rfl)

@[simp]
lemma Hom.fromPage_fromPage {E E' : SpectralSequence C c r₀} {s t : ℤ}
    (hs : r₀ ≤ s) (hst : s ≤ t) (f : E ⟶ E') :
    (f.fromPage s hs).fromPage t hst = f.fromPage t (hs.trans hst) :=
  (rfl)

/-- Rebasing spectral sequences from page `r₀` to page `s ≥ r₀`, as a functor. -/
def fromPageFunctor (C : Type u) [Category.{v} C] [Abelian C] {κ : Type*}
    (c : ℤ → ComplexShape κ) (r₀ s : ℤ) (hs : r₀ ≤ s := by lia) :
    SpectralSequence C c r₀ ⥤ SpectralSequence C c s where
  obj E := E.fromPage s hs
  map f := f.fromPage s hs

@[simp]
lemma fromPageFunctor_obj {s : ℤ} {hs : r₀ ≤ s} (E : SpectralSequence C c r₀) :
    (fromPageFunctor C c r₀ s hs).obj E = E.fromPage s hs :=
  (rfl)

@[simp]
lemma fromPageFunctor_map {s : ℤ} {hs : r₀ ≤ s} {E E' : SpectralSequence C c r₀} (f : E ⟶ E') :
    (fromPageFunctor C c r₀ s hs).map f =
      eqToHom (fromPageFunctor_obj E) ≫ f.fromPage s hs ≫
        eqToHom (fromPageFunctor_obj E').symm := by
  change f.fromPage s hs = eqToHom rfl ≫ f.fromPage s hs ≫ eqToHom rfl
  simp

@[simp]
lemma fromPage_self : E.fromPage r₀ le_rfl = E := rfl

lemma fromPage_fromPage (s t : ℤ) (hs : r₀ ≤ s) (hst : s ≤ t) :
    (E.fromPage s hs).fromPage t hst = E.fromPage t (hs.trans hst) := rfl

@[simp]
lemma fromPageFunctor_self :
    fromPageFunctor C c r₀ r₀ le_rfl = 𝟭 (SpectralSequence C c r₀) :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    -- `eqToHom` endpoints are only definitionally equal after unfolding `fromPageFunctor`.
    change f.fromPage r₀ le_rfl = eqToHom rfl ≫ f ≫ eqToHom rfl
    simp)

@[simp]
lemma fromPageFunctor_comp_fromPageFunctor {s t : ℤ} (hs : r₀ ≤ s) (hst : s ≤ t) :
    fromPageFunctor C c r₀ s hs ⋙ fromPageFunctor C c s t hst =
      fromPageFunctor C c r₀ t (hs.trans hst) :=
  Functor.ext (fun _ ↦ rfl) (fun _ _ f ↦ by
    -- `eqToHom` endpoints are only definitionally equal after unfolding `fromPageFunctor`.
    change (f.fromPage s hs).fromPage t hst =
      eqToHom rfl ≫ f.fromPage t (hs.trans hst) ≫ eqToHom rfl
    simp)

end FromPage

end CategoryTheory.SpectralSequence
