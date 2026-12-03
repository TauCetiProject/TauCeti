/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.RepresentedFunctor
public import TauCeti.CategoryTheory.DoubleCategory.Extraction.Functor

/-!
# Naturality of extraction after expansion

The comparison from extraction of an expanded strict double category to the original
double category commutes with every strict double functor. Both the comparison and its
inverse give commuting squares as equalities of full double functors. In particular,
expanding and extracting a double isomorphism recovers it after conjugation by the
comparison isomorphisms.

The cell formulas retain arbitrary boundaries and allow independent object, edge and
cell universes for the source and target double categories.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Corollary 3.14.
-/

public section

universe s₁ s₂ u₁ u₂ h₁ h₂ v₁ v₂

namespace TauCeti

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O₁ : Type u₁} {H₁ : Category.{h₁} O₁} {V₁ : Category.{v₁} O₁}
  {O₂ : Type u₂} {H₂ : Category.{h₂} O₂} {V₂ : Category.{v₂} O₂}
  {D₁ : StrictDoubleCategory.{s₁} O₁ H₁ V₁}
  {D₂ : StrictDoubleCategory.{s₂} O₂ H₂ V₂}

namespace StrictDoubleFunctor

/-- Evaluating singleton boundaries commutes with the expanded square map. -/
@[simp]
theorem expandSquareEquiv_mapSquare (F : StrictDoubleFunctor D₁ D₂)
    {a b c d : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {l : Edge V₁ a c} {r : Edge V₁ b d} (α : D₁.expand.Square p q l r) :
    D₂.expandSquareEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r)
        (F.expand.mapSquare α) = F.map (D₁.expandSquareEquiv p q l r α) := by
  -- Expanded generator maps reduce to the original edge maps under semireducible rewriting.
  erw [D₂.expandSquareEquiv_apply, ImplicitDoubleFunctor.mapSquare_def]
  erw [D₂.expand_cast, F.expand_map, Cell.cast_cast, Cell.cast_cast]
  erw [D₁.expandSquareEquiv_apply, F.map_cast]

/-- Restoring singleton boundaries commutes with the original cell map. -/
@[simp]
theorem expand_mapSquare_expandSquareEquiv_symm (F : StrictDoubleFunctor D₁ D₂)
    {a b c d : O₁} {p : Edge H₁ a b} {q : Edge H₁ c d}
    {l : Edge V₁ a c} {r : Edge V₁ b d} (α : D₁.Cell p q l r) :
    F.expand.mapSquare ((D₁.expandSquareEquiv p q l r).symm α) =
      (D₂.expandSquareEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r)).symm
        (F.map α) := by
  apply (D₂.expandSquareEquiv (F.hMap p) (F.hMap q) (F.vMap l) (F.vMap r)).injective
  simp only [expandSquareEquiv_mapSquare, Equiv.apply_symm_apply]

/-- The comparison from extraction after expansion is natural in strict double functors.
This is equality of double functors, including both boundary maps and the cell map. -/
theorem extractExpandIso_hom_naturality (F : StrictDoubleFunctor D₁ D₂) :
    F.expandRepresented.extract.comp D₂.extractExpandIso.hom =
      D₁.extractExpandIso.hom.comp F := by
  refine hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl) ?_
  intro a b c d p q l r α
  apply heq_of_eq
  -- Extracted cells are singleton squares; semireducible rewriting identifies the two APIs.
  erw [comp_map, comp_map, extractExpandIso_hom_map, extractExpandIso_hom_map,
    RepresentedImplicitDoubleFunctor.extract_map]
  dsimp only [expandRepresented]
  exact F.expandSquareEquiv_mapSquare α

/-- The inverse comparison is natural as an equality of strict double functors. -/
theorem extractExpandIso_inv_naturality (F : StrictDoubleFunctor D₁ D₂) :
    D₁.extractExpandIso.inv.comp F.expandRepresented.extract =
      F.comp D₂.extractExpandIso.inv := by
  have h := congrArg (fun G ↦ (D₁.extractExpandIso.inv.comp G).comp D₂.extractExpandIso.inv)
    F.extractExpandIso_hom_naturality
  simp only [← comp_assoc] at h
  rw [D₁.extractExpandIso.inv_hom_id, id_comp] at h
  rwa [comp_assoc, D₂.extractExpandIso.hom_inv_id, comp_id] at h

end StrictDoubleFunctor

namespace StrictDoubleIso

/-- Expansion followed by extraction commutes with the comparison double isomorphisms. -/
theorem extractExpandIso_naturality (e : StrictDoubleIso D₁ D₂) :
    e.expandRepresented.extract.trans D₂.extractExpandIso = D₁.extractExpandIso.trans e := by
  apply ext
  simpa only [trans_hom, RepresentedImplicitDoubleIso.extract_hom, expandRepresented_hom]
    using e.hom.extractExpandIso_hom_naturality

/-- Conjugating the expanded and extracted isomorphism by the comparisons recovers
the original double isomorphism, including its inverse functor. -/
@[simp]
theorem extractExpandIso_symm_trans_expandRepresented_extract_trans
    (e : StrictDoubleIso D₁ D₂) :
    D₁.extractExpandIso.symm.trans (e.expandRepresented.extract.trans D₂.extractExpandIso) = e := by
  rw [extractExpandIso_naturality, ← trans_assoc, symm_trans_self, refl_trans]

end StrictDoubleIso

end TauCeti
