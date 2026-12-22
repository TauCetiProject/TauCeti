/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Adjunction.Strict
public import TauCeti.CategoryTheory.DoubleCategory.Extraction.Functor

/-!
# Extracting the double isomorphism of mates

In a strict bicategory, extract the represented double isomorphism of mates to the
ordinary double categories on singleton boundaries. Its object and edge maps are
identities, its square map is Mathlib's mate equivalence, and its inverse is the
inverse mate. The strict double functor structure includes preservation of both
identity squares and both pastings, with strict two-sided inverse laws.

Expanding this extracted isomorphism recovers the represented isomorphism after
conjugation by the expansion/extraction comparisons. This equality includes the
chosen representations and the maps on cells with arbitrary path boundaries.

## References

* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420** (1974), Proposition 2.2. Our vertical edges point
  along left adjoints, whereas their displayed vertical arrows point along right adjoints.
* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Example 3.10 and Corollary 3.14.

The cell correspondence reuses Yuma Mizuno and Joël Riou's Mathlib mate equivalence.
-/

public section

universe w v u

namespace TauCeti.Bicategory

open CategoryTheory CategoryTheory.Bicategory Quiver StrictDoubleCategory

variable (B : Type u) [CategoryTheory.Bicategory.{w, v} B] [Bicategory.Strict B]

namespace representedMatesDoubleIso.extract

variable {B} {a b c d : B}

@[simp]
theorem hom_hMap (p : a ⟶ b) : (representedMatesDoubleIso B).extract.hom.hMap p = p := (rfl)

@[simp]
theorem inv_hMap (p : a ⟶ b) : (representedMatesDoubleIso B).extract.inv.hMap p = p := (rfl)

@[simp]
theorem hom_vMap (l : Adj.Hom a b) : (representedMatesDoubleIso B).extract.hom.vMap l = l := (rfl)

@[simp]
theorem inv_vMap (l : Adj.Hom a b) : (representedMatesDoubleIso B).extract.inv.vMap l = l := (rfl)

variable {p : a ⟶ b} {q : c ⟶ d} {l : Adj.Hom a c} {r : Adj.Hom b d}

/-- On an extracted square, mates is the original bicategorical mate equivalence,
without path comparison factors. -/
theorem hom_map
    (α : (leftAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    (representedMatesDoubleIso B).extract.hom.map α =
      mateEquiv l.adj r.adj (leftAdjointDoubleCategory.pathCellEquiv
        p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r) α) := by
  dsimp only [RepresentedImplicitDoubleIso.extract]
  -- The extracted edge categories have smaller hom universes than the path categories.
  -- Use erw to match extract_map and mapSquare_def across these category wrappers;
  -- the four singleton-boundary casts are reflexive because mates fixes generators.
  erw [RepresentedImplicitDoubleFunctor.extract_map, ImplicitDoubleFunctor.mapSquare_def,
    DoubleCategoryStruct.Cell.cast_rfl]
  -- Evaluate the represented/underlying isomorphism equality on the singleton square.
  -- HEq permits its dependent cell family to vary with the boundary maps.
  have h := congr_arg_heq
    (fun F : StrictDoubleIso (leftAdjointDoubleCategory B) (rightAdjointDoubleCategory B) ↦
      F.hom.map α) (representedMatesDoubleIso_toStrictDoubleIso B)
  exact (eq_of_heq h).trans (rightAdjointDoubleCategory.mates_map_singletons p q l r α)

/-- The extracted inverse takes the inverse bicategorical mate. Evaluating the resulting
left square removes its singleton path carrier. -/
theorem pathCellEquiv_inv_map
    (β : (rightAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    leftAdjointDoubleCategory.pathCellEquiv p.toPath q.toPath
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ l)
        (@Quiver.Hom.toPath B (adjunctionQuiver B) _ _ r)
        ((representedMatesDoubleIso B).extract.inv.map β) =
      (mateEquiv l.adj r.adj).symm β := by
  apply (mateEquiv l.adj r.adj).injective
  exact (hom_map (B := B) (p := p) (q := q) (l := l) (r := r) _).symm.trans
    ((eq_of_heq ((representedMatesDoubleIso B).extract.hom_map_inv_map_heq β)).trans
      ((mateEquiv l.adj r.adj).apply_symm_apply β).symm)

/-- Inverse extraction after mates fixes each square on its original boundary. -/
@[simp]
theorem inv_map_hom_map
    (α : (leftAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    (representedMatesDoubleIso B).extract.inv.map
      ((representedMatesDoubleIso B).extract.hom.map α) = α :=
  eq_of_heq ((representedMatesDoubleIso B).extract.inv_map_hom_map_heq α)

/-- Mates after its extracted inverse fixes each right-adjoint square. -/
@[simp]
theorem hom_map_inv_map
    (β : (rightAdjointDoubleCategory.representation B).extract.Cell p q l r) :
    (representedMatesDoubleIso B).extract.hom.map
      ((representedMatesDoubleIso B).extract.inv.map β) = β :=
  eq_of_heq ((representedMatesDoubleIso B).extract.hom_map_inv_map_heq β)

/-- Extracted mates preserves horizontal identity squares without boundary casts. -/
@[simp↓]
theorem hom_map_hId (l : Adj.Hom a b) :
    (representedMatesDoubleIso B).extract.hom.map
        ((leftAdjointDoubleCategory.representation B).extract.hId l) =
      (rightAdjointDoubleCategory.representation B).extract.hId l :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.hom.map_hId l)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- Extracted mates preserves vertical identity squares without boundary casts. -/
@[simp↓]
theorem hom_map_vId (p : a ⟶ b) :
    (representedMatesDoubleIso B).extract.hom.map
        ((leftAdjointDoubleCategory.representation B).extract.vId p) =
      (rightAdjointDoubleCategory.representation B).extract.vId p :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.hom.map_vId p)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- Extracted mates preserves horizontal pasting without boundary casts. -/
@[simp↓]
theorem hom_map_hComp {e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (leftAdjointDoubleCategory.representation B).extract.Cell p r l m)
    (β : (leftAdjointDoubleCategory.representation B).extract.Cell q t m n) :
    (representedMatesDoubleIso B).extract.hom.map
        ((leftAdjointDoubleCategory.representation B).extract.hComp α β) =
      (rightAdjointDoubleCategory.representation B).extract.hComp
        ((representedMatesDoubleIso B).extract.hom.map α)
        ((representedMatesDoubleIso B).extract.hom.map β) :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.hom.map_hComp α β)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- Extracted mates preserves vertical pasting without boundary casts. -/
@[simp↓]
theorem hom_map_vComp {e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (leftAdjointDoubleCategory.representation B).extract.Cell p q l m)
    (β : (leftAdjointDoubleCategory.representation B).extract.Cell q r n t) :
    (representedMatesDoubleIso B).extract.hom.map
        ((leftAdjointDoubleCategory.representation B).extract.vComp α β) =
      (rightAdjointDoubleCategory.representation B).extract.vComp
        ((representedMatesDoubleIso B).extract.hom.map α)
        ((representedMatesDoubleIso B).extract.hom.map β) :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.hom.map_vComp α β)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The extracted inverse preserves horizontal identity squares without boundary casts. -/
@[simp↓]
theorem inv_map_hId (l : Adj.Hom a b) :
    (representedMatesDoubleIso B).extract.inv.map
        ((rightAdjointDoubleCategory.representation B).extract.hId l) =
      (leftAdjointDoubleCategory.representation B).extract.hId l :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.inv.map_hId l)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The extracted inverse preserves vertical identity squares without boundary casts. -/
@[simp↓]
theorem inv_map_vId (p : a ⟶ b) :
    (representedMatesDoubleIso B).extract.inv.map
        ((rightAdjointDoubleCategory.representation B).extract.vId p) =
      (leftAdjointDoubleCategory.representation B).extract.vId p :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.inv.map_vId p)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The extracted inverse preserves horizontal pasting without boundary casts. -/
@[simp↓]
theorem inv_map_hComp {e f : B} {p : a ⟶ b} {q : b ⟶ c}
    {r : d ⟶ e} {t : e ⟶ f} {l : Adj.Hom a d} {m : Adj.Hom b e} {n : Adj.Hom c f}
    (α : (rightAdjointDoubleCategory.representation B).extract.Cell p r l m)
    (β : (rightAdjointDoubleCategory.representation B).extract.Cell q t m n) :
    (representedMatesDoubleIso B).extract.inv.map
        ((rightAdjointDoubleCategory.representation B).extract.hComp α β) =
      (leftAdjointDoubleCategory.representation B).extract.hComp
        ((representedMatesDoubleIso B).extract.inv.map α)
        ((representedMatesDoubleIso B).extract.inv.map β) :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.inv.map_hComp α β)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

/-- The extracted inverse preserves vertical pasting without boundary casts. -/
@[simp↓]
theorem inv_map_vComp {e f : B} {p : a ⟶ b} {q : c ⟶ d} {r : e ⟶ f}
    {l : Adj.Hom a c} {m : Adj.Hom b d} {n : Adj.Hom c e} {t : Adj.Hom d f}
    (α : (rightAdjointDoubleCategory.representation B).extract.Cell p q l m)
    (β : (rightAdjointDoubleCategory.representation B).extract.Cell q r n t) :
    (representedMatesDoubleIso B).extract.inv.map
        ((rightAdjointDoubleCategory.representation B).extract.vComp α β) =
      (leftAdjointDoubleCategory.representation B).extract.vComp
        ((representedMatesDoubleIso B).extract.inv.map α)
        ((representedMatesDoubleIso B).extract.inv.map β) :=
  eq_of_heq ((heq_of_eq ((representedMatesDoubleIso B).extract.inv.map_vComp α β)).trans
    (DoubleCategoryStruct.Cell.cast_heq ..))

end representedMatesDoubleIso.extract

end TauCeti.Bicategory
