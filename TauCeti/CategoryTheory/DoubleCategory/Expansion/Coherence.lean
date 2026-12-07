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
# Boundary formulas and triangle coherence for expansion and extraction

On empty paths, the expansion-after-extraction isomorphism conjugates a cell by the four chosen
nullary comparisons; its inverse restores the empty boundaries by the four inverse nullary
comparisons. On a length-three horizontal boundary, it factors through the whiskered first
binary comparison followed by the outer binary comparison.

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

namespace TauCeti.ImplicitDoubleCategory.Representation

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

variable {O : Type u} {H : Quiver.{h} O} {V : Quiver.{v} O}
  {D : ImplicitDoubleCategory.{s} O H V} (R : D.Representation)
  [Bicategory.Strict R.horizontal.GeneratorBicategory]
  [Bicategory.Strict R.vertical.GeneratorBicategory]

/-- On a cell with four empty path boundaries, expansion after extraction pastes the four
chosen nullary comparisons. -/
theorem expandExtractIso_hom_map_nil {a : O}
    (α : D.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H a)
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V a)) :
    R.expandExtractIso.hom.map α =
      D.changeBottom (R.horizontal.unitIso a)
        (D.changeTop (R.horizontal.unitIso a)
          (D.changeRight (R.vertical.unitIso a)
            (D.changeLeft (R.vertical.unitIso a) α))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans (heq_of_eq (R.reduceCellEquiv_nil α))

/-- On a square whose four boundaries are chosen identity generators, the inverse comparison
restores empty path boundaries via the four inverse nullary comparisons. -/
theorem expandExtractIso_inv_map_nil {a : O}
    (α : R.extract.expand.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H a)
      (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V a)) :
    R.expandExtractIso.inv.map α =
      D.changeLeft (R.vertical.unitIso a).symm
        (D.changeRight (R.vertical.unitIso a).symm
          (D.changeTop (R.horizontal.unitIso a).symm
            (D.changeBottom (R.horizontal.unitIso a).symm α))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  have hcast : Cell.cast (D := D.toDoubleCategoryStruct)
      (congrArg (@Quiver.Hom.toPath O H a a)
        (R.horizontal.rep_eq_composePath (@Quiver.Path.nil O H a)).symm)
      (congrArg (@Quiver.Hom.toPath O H a a)
        (R.horizontal.rep_eq_composePath (@Quiver.Path.nil O H a)).symm)
      (congrArg (@Quiver.Hom.toPath O V a a)
        (R.vertical.rep_eq_composePath (@Quiver.Path.nil O V a)).symm)
      (congrArg (@Quiver.Hom.toPath O V a a)
        (R.vertical.rep_eq_composePath (@Quiver.Path.nil O V a)).symm)
      α = α :=
    eq_of_heq (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ α)
  -- Unfold `extract.expand.Cell` to match the square type expected by `reduceCellEquiv_symm_nil`.
  erw [hcast, R.reduceCellEquiv_symm_nil]

/-- On a horizontal globular cell, expansion after extraction pastes the two vertical nullary
comparisons on the left and right boundaries, transporting the horizontal representatives. -/
theorem expandExtractIso_hom_map_nil_vertical {a b : O}
    {p q : @Quiver.Path O H a b}
    (α : D.Cell p q (@Quiver.Path.nil O V a) (@Quiver.Path.nil O V b)) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p))
        (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath q)) rfl rfl
        (D.changeBottom (R.horizontal.repIso q)
          (D.changeTop (R.horizontal.repIso p)
            (D.changeRight (R.vertical.unitIso b)
              (D.changeLeft (R.vertical.unitIso a) α)))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply, R.reduceCellEquiv_nil_vertical]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans (Cell.cast_heq _ _ _ _ _).symm

/-- On a vertical globular cell, expansion after extraction pastes the two horizontal nullary
comparisons on the top and bottom boundaries, transporting the vertical representatives. -/
theorem expandExtractIso_hom_map_nil_horizontal {a c : O}
    {l r : @Quiver.Path O V a c}
    (α : D.Cell (@Quiver.Path.nil O H a) (@Quiver.Path.nil O H c) l r) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct) rfl rfl
        (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l))
        (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath r))
        (D.changeBottom (R.horizontal.unitIso c)
          (D.changeTop (R.horizontal.unitIso a)
            (D.changeRight (R.vertical.repIso r)
              (D.changeLeft (R.vertical.repIso l) α)))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply, R.reduceCellEquiv_nil_horizontal]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans (Cell.cast_heq _ _ _ _ _).symm

/-- On a cell with a length-three top path, expansion after extraction factors the top reduction
into the whiskered first binary comparison followed by the outer binary comparison. -/
theorem expandExtractIso_hom_map_top_triple {a b c d e g : O}
    (f : @Quiver.Hom O H a b) (s : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e g} {l : @Quiver.Path O V a e} {r : @Quiver.Path O V d g}
    (α : D.Cell (@Quiver.Path.cons O H a c d
      (@Quiver.Path.cons O H a b c (@Quiver.Path.cons O H a a b (@Quiver.Path.nil O H a) f) s) h)
      q l r) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a d) (R.horizontal.rep_eq_composePath _))
        (congrArg (@Quiver.Hom.toPath O H e g) (R.horizontal.rep_eq_composePath q))
        (congrArg (@Quiver.Hom.toPath O V a e) (R.vertical.rep_eq_composePath l))
        (congrArg (@Quiver.Hom.toPath O V d g) (R.vertical.rep_eq_composePath r))
        (D.changeBottom (R.horizontal.repIso q)
          (D.changeTop (R.horizontal.mulIso (R.horizontal.mul f s) h)
            (D.changeTop ((D.hWhiskerRight (@Quiver.Hom.toPath O H c d h)).mapIso
                (R.horizontal.mulIso f s))
              (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α))))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply,
    R.reduceCellEquiv_top_triple f s h α]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans (Cell.cast_heq _ _ _ _ _).symm

/-- On an expanded extracted cell with a length-three top boundary, the inverse comparison
restores the length-three path via the inverse outer and whiskered binary comparisons. -/
theorem expandExtractIso_inv_map_top_triple {a b c d e g : O}
    (f : @Quiver.Hom O H a b) (s : @Quiver.Hom O H b c) (h : @Quiver.Hom O H c d)
    {q : @Quiver.Path O H e g} {l : @Quiver.Path O V a e} {r : @Quiver.Path O V d g}
    (α : R.extract.expand.Cell (@Quiver.Path.cons O H a c d
      (@Quiver.Path.cons O H a b c (@Quiver.Path.cons O H a a b (@Quiver.Path.nil O H a) f) s) h)
      q l r) :
    R.expandExtractIso.inv.map α =
      D.changeLeft (R.vertical.repIso l).symm
        (D.changeRight (R.vertical.repIso r).symm
          (D.changeTop ((D.hWhiskerRight (@Quiver.Hom.toPath O H c d h)).mapIso
              (R.horizontal.mulIso f s)).symm
            (D.changeTop (R.horizontal.mulIso (R.horizontal.mul f s) h).symm
              (D.changeBottom (R.horizontal.repIso q).symm
                (Cell.cast (D := D.toDoubleCategoryStruct)
                  (congrArg (@Quiver.Hom.toPath O H a d) (R.horizontal.rep_eq_composePath _).symm)
                  (congrArg (@Quiver.Hom.toPath O H e g) (R.horizontal.rep_eq_composePath q).symm)
                  (congrArg (@Quiver.Hom.toPath O V a e) (R.vertical.rep_eq_composePath l).symm)
                  (congrArg (@Quiver.Hom.toPath O V d g) (R.vertical.rep_eq_composePath r).symm)
                  α))))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  -- Unfold `extract.expand.Cell` when rewriting the transported square boundaries.
  erw [R.reduceCellEquiv_symm_top_triple f s h]
  rfl

/-- On a cell with a length-three bottom path, expansion after extraction factors the bottom
reduction into the whiskered first binary comparison followed by the outer binary comparison. -/
theorem expandExtractIso_hom_map_bottom_triple {a b c d e g : O}
    {p : @Quiver.Path O H a b}
    (f : @Quiver.Hom O H c d) (s : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e g)
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b g}
    (α : D.Cell p (@Quiver.Path.cons O H c e g
      (@Quiver.Path.cons O H c d e (@Quiver.Path.cons O H c c d (@Quiver.Path.nil O H c) f) s) h)
      l r) :
    R.expandExtractIso.hom.map α =
      Cell.cast (D := D.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p))
        (congrArg (@Quiver.Hom.toPath O H c g) (R.horizontal.rep_eq_composePath _))
        (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l))
        (congrArg (@Quiver.Hom.toPath O V b g) (R.vertical.rep_eq_composePath r))
        (D.changeBottom (R.horizontal.mulIso (R.horizontal.mul f s) h)
          (D.changeBottom ((D.hWhiskerRight (@Quiver.Hom.toPath O H e g h)).mapIso
              (R.horizontal.mulIso f s))
            (D.changeTop (R.horizontal.repIso p)
              (D.changeRight (R.vertical.repIso r) (D.changeLeft (R.vertical.repIso l) α))))) := by
  rw [expandExtractIso_hom_map, expandExtractCellEquiv_apply,
    R.reduceCellEquiv_bottom_triple f s h α]
  apply eq_of_heq
  exact (Cell.cast_heq _ _ _ _ _).trans (Cell.cast_heq _ _ _ _ _).symm

/-- On an expanded extracted cell with a length-three bottom boundary, the inverse comparison
restores the length-three path via the inverse outer and whiskered binary comparisons. -/
theorem expandExtractIso_inv_map_bottom_triple {a b c d e g : O}
    {p : @Quiver.Path O H a b}
    (f : @Quiver.Hom O H c d) (s : @Quiver.Hom O H d e) (h : @Quiver.Hom O H e g)
    {l : @Quiver.Path O V a c} {r : @Quiver.Path O V b g}
    (α : R.extract.expand.Cell p (@Quiver.Path.cons O H c e g
      (@Quiver.Path.cons O H c d e (@Quiver.Path.cons O H c c d (@Quiver.Path.nil O H c) f) s) h)
      l r) :
    R.expandExtractIso.inv.map α =
      D.changeLeft (R.vertical.repIso l).symm
        (D.changeRight (R.vertical.repIso r).symm
          (D.changeTop (R.horizontal.repIso p).symm
            (D.changeBottom ((D.hWhiskerRight (@Quiver.Hom.toPath O H e g h)).mapIso
                (R.horizontal.mulIso f s)).symm
              (D.changeBottom (R.horizontal.mulIso (R.horizontal.mul f s) h).symm
                (Cell.cast (D := D.toDoubleCategoryStruct)
                  (congrArg (@Quiver.Hom.toPath O H a b) (R.horizontal.rep_eq_composePath p).symm)
                  (congrArg (@Quiver.Hom.toPath O H c g) (R.horizontal.rep_eq_composePath _).symm)
                  (congrArg (@Quiver.Hom.toPath O V a c) (R.vertical.rep_eq_composePath l).symm)
                  (congrArg (@Quiver.Hom.toPath O V b g) (R.vertical.rep_eq_composePath r).symm)
                  α))))) := by
  rw [expandExtractIso_inv_map, expandExtractCellEquiv_symm_apply]
  -- Unfold `extract.expand.Cell` when rewriting the transported square boundaries.
  erw [R.reduceCellEquiv_symm_bottom_triple f s h]
  rfl

end TauCeti.ImplicitDoubleCategory.Representation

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
  apply eq_of_heq
  exact (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans
    ((Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans
      ((Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans
        ((Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans
          (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).symm)))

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
  apply eq_of_heq
  exact (Cell.cast_heq (D := D.expand.toDoubleCategoryStruct) _ _ _ _ _).trans
    ((Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).trans
      (Cell.cast_heq (D := D.toDoubleCategoryStruct) _ _ _ _ _).symm)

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

/-- The reverse composition of the two comparison isomorphisms on `D.expandRepresentation`
recovers the identity represented double isomorphism on the extracted expansion. -/
theorem extractExpandIso_expandRepresented_trans_expandExtractIso :
    D.extractExpandIso.expandRepresented.trans D.expandRepresentation.expandExtractIso =
      RepresentedImplicitDoubleIso.refl D.expandRepresentation.extract.expandRepresentation := by
  have h := congrArg
    (fun e ↦ D.extractExpandIso.expandRepresented.trans
      (e.trans D.extractExpandIso.expandRepresented.symm))
    D.expandExtractIso_trans_extractExpandIso_expandRepresented
  simpa only [RepresentedImplicitDoubleIso.refl_trans, RepresentedImplicitDoubleIso.trans_assoc,
    RepresentedImplicitDoubleIso.self_trans_symm, RepresentedImplicitDoubleIso.trans_refl] using h

/-- `expandExtractIso` on `D.expandRepresentation` is the inverse of the represented expansion
of `extractExpandIso`. -/
theorem expandExtractIso_eq_extractExpandIso_expandRepresented_symm :
    D.expandRepresentation.expandExtractIso = D.extractExpandIso.expandRepresented.symm := by
  have h := congrArg (fun e ↦ e.trans D.extractExpandIso.expandRepresented.symm)
    D.expandExtractIso_trans_extractExpandIso_expandRepresented
  simpa only [RepresentedImplicitDoubleIso.trans_assoc,
    RepresentedImplicitDoubleIso.self_trans_symm, RepresentedImplicitDoubleIso.trans_refl,
    RepresentedImplicitDoubleIso.refl_trans] using h

/-- The represented expansion of `extractExpandIso` is the inverse of `expandExtractIso` on
`D.expandRepresentation`. -/
theorem extractExpandIso_expandRepresented_eq_expandExtractIso_symm :
    D.extractExpandIso.expandRepresented = D.expandRepresentation.expandExtractIso.symm := by
  rw [D.expandExtractIso_eq_extractExpandIso_expandRepresented_symm,
    RepresentedImplicitDoubleIso.symm_symm]

/-- On an arbitrary path cell of `D.expand`, `extractExpandIso.expandRepresented` cancels
`expandExtractIso` up to the path-identity boundary identification. -/
theorem extractExpandIso_expandRepresented_hom_map_expandExtractIso_hom_map_heq {a b c d : O}
    {p : Edge (pathCategory O H.toQuiver) a b} {q : Edge (pathCategory O H.toQuiver) c d}
    {l : Edge (pathCategory O V.toQuiver) a c} {r : Edge (pathCategory O V.toQuiver) b d}
    (α : D.expand.Cell p q l r) :
    D.extractExpandIso.expandRepresented.hom.map
      (D.expandRepresentation.expandExtractIso.hom.map α) ≍ α := by
  rw [D.extractExpandIso_expandRepresented_eq_expandExtractIso_symm,
    RepresentedImplicitDoubleIso.symm_hom]
  exact heq_of_eq (D.expandRepresentation.expandExtractIso_inv_map_hom_map α)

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
