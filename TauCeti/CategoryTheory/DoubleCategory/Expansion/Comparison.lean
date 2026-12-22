/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Strict
public import TauCeti.CategoryTheory.DoubleCategory.Extraction.Basic

/-!
# Extraction after expansion

Expanding a strict double category and then extracting singleton-boundary squares recovers
the original strict double category up to a strict double isomorphism. The comparison fixes
objects and both kinds of edges. On cells it evaluates the four singleton paths, transporting
along the singleton evaluation equalities. In particular it preserves the original square
pastings, rather than just identifying their carriers.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12 and Corollary 3.14.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- Evaluate the singleton boundaries of a square in the expansion. -/
def expandSquareEquiv {a b c d : O} (p : Edge H a b) (q : Edge H c d)
    (l : Edge V a c) (r : Edge V b d) : D.expand.Square p q l r ≃ D.Cell p q l r :=
  Equiv.cast (by
    rw [ImplicitDoubleCategory.Square, D.expand_Cell]
    simp only [composePath_toPath])

/-- The square comparison is precisely transport along singleton evaluation. -/
theorem expandSquareEquiv_apply {a b c d : O} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α : D.expand.Square p q l r) :
    D.expandSquareEquiv p q l r α = Cell.cast (D := D.toDoubleCategoryStruct)
      (composePath_toPath p) (composePath_toPath q)
      (composePath_toPath l) (composePath_toPath r) α := by
  apply (Equiv.cast_eq_iff_heq _).2
  exact (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ α).symm

/-- The inverse comparison restores the four singleton boundaries. -/
theorem expandSquareEquiv_symm_apply {a b c d : O} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α : D.Cell p q l r) :
    (D.expandSquareEquiv p q l r).symm α = Cell.cast (D := D.toDoubleCategoryStruct)
      (composePath_toPath p).symm (composePath_toPath q).symm
      (composePath_toPath l).symm (composePath_toPath r).symm α := by
  rw [expandSquareEquiv, ← Equiv.cast_symm]
  apply (Equiv.cast_eq_iff_heq _).2
  exact (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ α).symm

/-- Singleton evaluation sends the represented horizontal identity to the original one. -/
@[simp]
theorem expandSquareEquiv_hId {a b : O} (l : Edge V a b) :
    D.expandSquareEquiv _ _ l l (D.expandRepresentation.hId l) = D.hId l := by
  rw [expandSquareEquiv_apply]
  dsimp only [expandRepresentation]
  rw [ImplicitDoubleCategory.Representation.hId_def]
  erw [expandHorizontalRepresentation_unitIso, expandHorizontalRepresentation_unitIso,
    D.expand_changeBottom, D.expand_changeTop, D.expand_hId]
  apply eq_of_heq
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  exact congr_arg_heq (fun f ↦ D.hId f) (composePath_toPath l)

/-- Singleton evaluation preserves horizontal square pasting. -/
@[simp]
theorem expandSquareEquiv_hComp {a b c d e f : O}
    {p : Edge H a b} {q : Edge H b c} {r : Edge H d e} {t : Edge H e f}
    {l : Edge V a d} {m : Edge V b e} {n : Edge V c f}
    (α : D.expand.Square p r l m) (β : D.expand.Square q t m n) :
    D.expandSquareEquiv _ _ l n (D.expandRepresentation.hComp α β) =
      D.hComp (D.expandSquareEquiv p r l m α) (D.expandSquareEquiv q t m n β) := by
  rw [expandSquareEquiv_apply]
  dsimp only [expandRepresentation]
  rw [ImplicitDoubleCategory.Representation.hComp_def]
  erw [expandHorizontalRepresentation_mulIso, expandHorizontalRepresentation_mulIso,
    D.expand_changeBottom, D.expand_changeTop, D.expand_hComp]
  apply eq_of_heq
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  refine (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans ?_
  symm
  erw [expandSquareEquiv_apply, expandSquareEquiv_apply]
  exact (heq_of_eq (D.hComp_cast_cast (composePath_toPath p) (composePath_toPath q)
    (composePath_toPath r) (composePath_toPath t) (composePath_toPath l)
    (composePath_toPath m) (composePath_toPath n) α β)).trans (Cell.cast_heq _ _ _ _ _)

/-- Evaluating singleton squares commutes with transposition. -/
-- Used explicitly: simp normalizes the transposed cell type before matching this formula.
theorem expandSquareEquiv_transpose {a b c d : O} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α : D.expand.Square p q l r) :
    D.transpose.expandSquareEquiv l r p q α = D.expandSquareEquiv p q l r α := by
  exact (D.transpose.expandSquareEquiv_apply (p := l) (q := r) (l := p) (r := q) α).trans
    ((DoubleCategoryStruct.transpose_cast _ _ _ _ _ _).trans (D.expandSquareEquiv_apply α).symm)

/-- Singleton evaluation sends the represented vertical identity to the original one. -/
@[simp]
theorem expandSquareEquiv_vId {a b : O} (p : Edge H a b) :
    D.expandSquareEquiv p p _ _ (D.expandRepresentation.vId p) = D.vId p := by
  have hR := congr_arg_heq
    (fun (R : D.transpose.expand.Representation) ↦
      D.transpose.expandSquareEquiv (R.horizontal.unit a) (R.horizontal.unit b) p p (R.hId p))
    D.expandRepresentation_transpose.symm
  have h := D.transpose.expandSquareEquiv_hId p
  apply eq_of_heq
  apply HEq.trans _ (hR.trans (heq_of_eq h))
  apply heq_of_eq
  erw [expandSquareEquiv_transpose, D.expandRepresentation.transpose_hId]
  exact (D.expandSquareEquiv_transpose _).symm

/-- Singleton evaluation preserves vertical square pasting. -/
@[simp]
theorem expandSquareEquiv_vComp {a b c d e f : O}
    {p : Edge H a b} {q : Edge H c d} {r : Edge H e f}
    {l : Edge V a c} {m : Edge V b d} {n : Edge V c e} {t : Edge V d f}
    (α : D.expand.Square p q l m) (β : D.expand.Square q r n t) :
    D.expandSquareEquiv p r _ _ (D.expandRepresentation.vComp α β) =
      D.vComp (D.expandSquareEquiv p q l m α) (D.expandSquareEquiv q r n t β) := by
  have hR := congr_arg_heq
    (fun (R : D.transpose.expand.Representation) ↦
      D.transpose.expandSquareEquiv (R.horizontal.mul l n) (R.horizontal.mul m t) p r
        (R.hComp α β)) D.expandRepresentation_transpose.symm
  have h := D.transpose.expandSquareEquiv_hComp α β
  erw [D.expandSquareEquiv_transpose α, D.expandSquareEquiv_transpose β] at h
  apply eq_of_heq
  apply HEq.trans _ (hR.trans (heq_of_eq h))
  apply heq_of_eq
  erw [expandSquareEquiv_transpose, D.expandRepresentation.transpose_hComp]
  exact (D.expandSquareEquiv_transpose _).symm

/-- Extraction of the canonical expansion is strictly double isomorphic to the original
double category. The comparison fixes objects and edges and evaluates singleton squares. -/
@[expose, simps! -isSimp]
def extractExpandIso : StrictDoubleIso D.expandRepresentation.extract D :=
  StrictDoubleIso.ofCellEquiv (fun {_ _ _ _ p q l r} ↦ D.expandSquareEquiv p q l r)
    (D.expandSquareEquiv_hId) (D.expandSquareEquiv_vId)
    (D.expandSquareEquiv_hComp) (D.expandSquareEquiv_vComp)

attribute [simp] extractExpandIso_hom_obj extractExpandIso_hom_hMap extractExpandIso_hom_vMap
  extractExpandIso_inv_obj extractExpandIso_inv_hMap extractExpandIso_inv_vMap

-- The cell-map projection lemmas are deliberately not simp lemmas: rewriting the inner
-- cell map first can hide the shape of the inverse cancellation rules below.

/-- The inverse comparison recovers every extracted square on its original boundary. -/
@[simp]
theorem extractExpandIso_inv_map_hom_map {a b c d : O} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α : D.expandRepresentation.extract.Cell p q l r) :
    D.extractExpandIso.inv.map (D.extractExpandIso.hom.map α) = α :=
  (D.expandSquareEquiv p q l r).symm_apply_apply α

/-- The comparison after its inverse recovers every original square, including squares
with nonidentity boundaries. -/
@[simp]
theorem extractExpandIso_hom_map_inv_map {a b c d : O} {p : Edge H a b} {q : Edge H c d}
    {l : Edge V a c} {r : Edge V b d} (α : D.Cell p q l r) :
    D.extractExpandIso.hom.map (D.extractExpandIso.inv.map α) = α :=
  (D.expandSquareEquiv p q l r).apply_symm_apply α

end TauCeti.StrictDoubleCategory
