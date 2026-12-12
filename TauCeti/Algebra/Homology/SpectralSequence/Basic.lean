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
`CategoryTheory.SpectralSequence.fromPageFunctor`), and the zero spectral sequence
(`CategoryTheory.SpectralSequence.zero`), every page of which is the zero complex
(`CategoryTheory.SpectralSequence.isZero_zero_page`) and which is a zero object
(`CategoryTheory.SpectralSequence.isZero_zero`).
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

/-- Rebasing spectral sequences from page `r₀` to page `s ≥ r₀`, as a functor. -/
@[expose, simps]
def fromPageFunctor (C : Type u) [Category.{v} C] [Abelian C] {κ : Type*}
    (c : ℤ → ComplexShape κ) (r₀ s : ℤ) (hs : r₀ ≤ s := by lia) :
    SpectralSequence C c r₀ ⥤ SpectralSequence C c s where
  obj E := E.fromPage s hs
  map f := f.fromPage s hs

lemma fromPage_fromPage (s t : ℤ) (hs : r₀ ≤ s) (hst : s ≤ t) :
    (E.fromPage s hs).fromPage t hst = E.fromPage t (hs.trans hst) := rfl

end FromPage

section Zero

variable (C c r₀) in
/-- The **zero spectral sequence**: every page is the zero complex. -/
noncomputable def zero : SpectralSequence C c r₀ where
  page _ _ := HomologicalComplex.zero
  iso r _ pq _ _ :=
    ((HomologicalComplex.homologyFunctor C (c r) pq).map_isZero
      HomologicalComplex.isZero_zero).iso (Limits.isZero_zero C)

/-- Every page of the zero spectral sequence is a zero object. -/
theorem isZero_zero_page (r : ℤ) (hr : r₀ ≤ r) : IsZero ((zero C c r₀).page r hr) :=
  HomologicalComplex.isZero_zero

/-- Every object of every page of the zero spectral sequence is zero. -/
theorem isZero_zero_page_X (r : ℤ) (hr : r₀ ≤ r) (pq : κ) :
    IsZero (((zero C c r₀).page r hr).X pq) :=
  Limits.isZero_zero C

variable (C c r₀) in
/-- The zero spectral sequence is a zero object of the category of spectral sequences. -/
theorem isZero_zero : IsZero (zero C c r₀) := by
  refine ⟨fun E ↦ ⟨⟨⟨⟨fun r hr ↦ (isZero_zero_page r hr).to_ (E.page r hr), fun r _ pq _ _ ↦
    (HomologicalComplex.homologyFunctor C (c r) pq).map_isZero
      (isZero_zero_page r _) |>.eq_of_src _ _⟩⟩, fun f ↦ ?_⟩⟩,
    fun E ↦ ⟨⟨⟨⟨fun r hr ↦ (isZero_zero_page r hr).from_ (E.page r hr), fun r r' pq _ _ ↦
    (isZero_zero_page_X r' _ pq).eq_of_tgt _ _⟩⟩, fun f ↦ ?_⟩⟩⟩
  · ext r hr : 1
    exact (isZero_zero_page r hr).eq_of_src _ _
  · ext r hr : 1
    exact (isZero_zero_page r hr).eq_of_tgt _ _

end Zero

end CategoryTheory.SpectralSequence
