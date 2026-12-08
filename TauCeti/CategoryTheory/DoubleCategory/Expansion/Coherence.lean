/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Extraction
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.RepresentedFunctor

/-!
# Triangle coherence for expansion and extraction

For the expansion of an ordinary strict double category `D`, the derived path reduction on
`D.expand` evaluates to equality transport along path evaluation, so
`D.expandRepresentation.expandExtractIso` acts simply by `D.expandSquareEquiv`. Consequently,
composing it with the represented expansion of `D.extractExpandIso` gives the identity represented
double isomorphism on `D.expandRepresentation`. In particular, both comparisons agree on cells with
empty boundaries.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12, Proposition 3.13, and Corollary 3.14.
-/

public section

universe s u h v

namespace TauCeti.StrictDoubleCategory

open CategoryTheory DoubleCategoryStruct

variable {O : Type u} {H : Category.{h} O} {V : Category.{v} O}
  (D : StrictDoubleCategory.{s} O H V)

/-- Reducing all four path boundaries of an expanded cell evaluates to equality transport
identifying each path composite with its chosen representative. -/
theorem expandRepresentation_reduceCellEquiv_apply {a b c d : O}
    {p : Edge (pathCategory O H.toQuiver) a b} {q : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c} {r : Edge (pathCategory O V.toQuiver) b d}
    (α : D.expand.Cell p q l r) :
    D.expandRepresentation.reduceCellEquiv p q l r α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        ((D.expandHorizontalRepresentation_rep p).symm.trans (composePath_toPath _).symm)
        ((D.expandHorizontalRepresentation_rep q).symm.trans (composePath_toPath _).symm)
        ((D.expandRepresentation_vertical_rep l).symm.trans (composePath_toPath _).symm)
        ((D.expandRepresentation_vertical_rep r).symm.trans (composePath_toPath _).symm)
        α := by
  rw [ImplicitDoubleCategory.Representation.reduceCellEquiv_apply]
  -- Unfold `expandRepresentation.horizontal` to match `expandHorizontalRepresentation_repIso`
  -- and `expand_change*`.
  erw [D.expandRepresentation_vertical_repIso l, D.expandRepresentation_vertical_repIso r,
    D.expandHorizontalRepresentation_repIso p, D.expandHorizontalRepresentation_repIso q,
    D.expand_changeBottom, D.expand_changeTop, D.expand_changeRight, D.expand_changeLeft]
  -- Compose the four transports using the existing cast-composition law.
  erw [Cell.cast_cast, Cell.cast_cast, Cell.cast_cast]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- On the expansion of `D`, the expansion-after-extraction comparison acts on arbitrary
path cells by restoring singleton boundaries via `D.expandSquareEquiv`. -/
theorem expandRepresentation_expandExtractIso_hom_map {a b c d : O}
    {p : Edge (pathCategory O H.toQuiver) a b} {q : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c} {r : Edge (pathCategory O V.toQuiver) b d}
    (α : D.expand.Cell p q l r) :
    D.expandRepresentation.expandExtractIso.hom.map α =
      (D.expandSquareEquiv (@composePath O H _ _ p) (@composePath O H _ _ q)
        (@composePath O V _ _ l) (@composePath O V _ _ r)).symm α := by
  -- Unfold `expand.Cell` and the represented edge categories when applying `expandSquareEquiv`.
  erw [ImplicitDoubleCategory.Representation.expandExtractIso_hom_map,
    ImplicitDoubleCategory.Representation.expandExtractCellEquiv_apply,
    D.expandRepresentation_reduceCellEquiv_apply, D.expandSquareEquiv_symm_apply]
  -- `expand_cast` moves the path-indexed transport into the original cell family.
  erw [D.expand_cast]
  erw [Cell.cast_cast]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- On the expansion of `D`, the inverse of `expandExtractIso` acts by evaluating the four
singleton square boundaries via `D.expandSquareEquiv`. -/
theorem expandRepresentation_expandExtractIso_inv_map {a b c d : O}
    {p : Edge (pathCategory O H.toQuiver) a b} {q : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c} {r : Edge (pathCategory O V.toQuiver) b d}
    (α : D.expandRepresentation.extract.expand.Cell p q l r) :
    D.expandRepresentation.expandExtractIso.inv.map α =
      D.expandSquareEquiv (@composePath O H _ _ p) (@composePath O H _ _ q)
        (@composePath O V _ _ l) (@composePath O V _ _ r) α := by
  apply (D.expandRepresentation.expandExtractCellEquiv p q l r).injective
  -- Unfold `expand.Cell` and the represented edge categories around `expandExtractIso`.
  erw [← ImplicitDoubleCategory.Representation.expandExtractIso_hom_map,
    ImplicitDoubleCategory.Representation.expandExtractIso_hom_map_inv_map]
  symm
  erw [← ImplicitDoubleCategory.Representation.expandExtractIso_hom_map,
    D.expandRepresentation_expandExtractIso_hom_map, Equiv.symm_apply_apply]

/-- Triangle coherence on the expansion side: applying `expandExtractIso` to `D.expand` and
then the represented expansion of `extractExpandIso` recovers the identity represented double
isomorphism on `D.expandRepresentation`. -/
theorem expandExtractIso_trans_extractExpandIso_expandRepresented :
    D.expandRepresentation.expandExtractIso.trans D.extractExpandIso.expandRepresented =
      RepresentedImplicitDoubleIso.refl D.expandRepresentation := by
  apply RepresentedImplicitDoubleIso.ext
  apply RepresentedImplicitDoubleFunctor.ext
  apply ImplicitDoubleFunctor.ext
  rw [RepresentedImplicitDoubleIso.trans_hom, RepresentedImplicitDoubleIso.refl_hom,
    RepresentedImplicitDoubleFunctor.comp_toImplicitDoubleFunctor,
    StrictDoubleIso.expandRepresented_hom,
    StrictDoubleFunctor.expandRepresented_toImplicitDoubleFunctor,
    ImplicitDoubleFunctor.comp_toStrictDoubleFunctor,
    RepresentedImplicitDoubleFunctor.id_toImplicitDoubleFunctor,
    ImplicitDoubleFunctor.id_toStrictDoubleFunctor]
  refine StrictDoubleFunctor.hext (fun _ ↦ rfl) ?_ ?_ ?_
  · intro a b p
    exact heq_of_eq (@Prefunctor.mapPath_id O H.toQuiver _ _ p)
  · intro a b l
    exact heq_of_eq (@Prefunctor.mapPath_id O V.toQuiver _ _ l)
  · intro a b c d p q l r α
    -- Unfold `expand.Cell` when applying `expandExtractIso_hom_map` and `extractExpandIso_hom_map`.
    erw [StrictDoubleFunctor.comp_map, StrictDoubleFunctor.id_map,
      D.expandRepresentation_expandExtractIso_hom_map,
      D.extractExpandIso_hom_map, Equiv.apply_symm_apply]
    exact Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ α

/-- `expandExtractIso` on `D.expandRepresentation` is the inverse of the represented expansion
of `extractExpandIso`. -/
theorem expandExtractIso_eq_extractExpandIso_expandRepresented_symm :
    D.expandRepresentation.expandExtractIso = D.extractExpandIso.expandRepresented.symm := by
  have h := congrArg (fun e ↦ e.trans D.extractExpandIso.expandRepresented.symm)
    D.expandExtractIso_trans_extractExpandIso_expandRepresented
  simpa only [RepresentedImplicitDoubleIso.trans_assoc,
    RepresentedImplicitDoubleIso.self_trans_symm, RepresentedImplicitDoubleIso.trans_refl,
    RepresentedImplicitDoubleIso.refl_trans] using h

/-- On a cell of `D.expand` with four empty path boundaries, applying `expandExtractIso` and
then `extractExpandIso` recovers the original cell with no boundary casts. -/
theorem extractExpandIso_hom_map_expandExtractIso_hom_map_nil {a : O}
    (α : D.expand.Cell (@Quiver.Path.nil O H.toQuiver a) (@Quiver.Path.nil O H.toQuiver a)
      (@Quiver.Path.nil O V.toQuiver a) (@Quiver.Path.nil O V.toQuiver a)) :
    D.extractExpandIso.hom.map (D.expandRepresentation.expandExtractIso.hom.map α) = α := by
  -- Unfold `expand.Cell` on empty paths before cancelling `expandSquareEquiv`.
  erw [D.expandRepresentation_expandExtractIso_hom_map, D.extractExpandIso_hom_map,
    Equiv.apply_symm_apply]

/-- On an identity-boundary cell of `D`, the inverse of `extractExpandIso` agrees with
`expandExtractIso` on the four empty path boundaries, with no boundary casts. -/
theorem extractExpandIso_inv_map_eq_expandExtractIso_hom_map_nil {a : O}
    (α : D.Cell (edgeId H a) (edgeId H a) (edgeId V a) (edgeId V a)) :
    D.extractExpandIso.inv.map α =
      D.expandRepresentation.expandExtractIso.hom.map
        (p := @Quiver.Path.nil O H.toQuiver a) (q := @Quiver.Path.nil O H.toQuiver a)
        (l := @Quiver.Path.nil O V.toQuiver a) (r := @Quiver.Path.nil O V.toQuiver a) α := by
  -- Unfold `expand.Cell` and the represented edge categories on empty paths.
  erw [D.extractExpandIso_inv_map, D.expandRepresentation_expandExtractIso_hom_map]
  rfl

end TauCeti.StrictDoubleCategory
