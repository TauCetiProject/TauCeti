/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.CategoryTheory.DoubleCategory.Quintet.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Coherence

/-!
# Empty and length-three boundary comparisons on quintet squares

Using endofunctors on the one-object category `SingleObj ℕ`, this module tests both
double-category comparisons on cells with empty path boundaries, and `expandExtractIso` and
its inverse on cells with length-three path boundaries.

For empty boundaries, a scalar natural transformation on the identity endofunctor gives a
scalar cell with component `n` on four empty paths whose expansion-after-extraction image
pastes the four chosen nullary comparisons, whose inverse cancels them, and on which both
comparisons agree strictly with no boundary casts. The instance with `n = 6` is nontrivial.

For length-three boundaries, pasting three scalar squares on the cubing endofunctor
horizontally or vertically gives nontrivial cells with component `69120` whose boundaries
have length three. Applying the expansion-after-extraction isomorphism factors each
length-three reduction through the whiskered binary comparison followed by the outer binary
comparison, and its inverse cancels both steps back to the original expanded cell.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied Categorical
  Structures **34** (2026), article 26; Definition 3.12, Proposition 3.13, and
  Corollary 3.14.
-/

public section

namespace TauCeti.Examples.Quintet

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

/-! ### Empty-boundary cells -/

/-- A quintet square whose four boundaries are the identity functor on
`natCategory`, with constant natural transformation component `n`. -/
noncomputable def emptyScalarSquare (n : ℕ) :
    (quintet Cat).Cell (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory) :=
  (quintet.cellEquiv (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory)).symm
    ((SingleObj.natTrans
      (F := Cat.Hom.toFunctor (𝟙 natCategory) ⋙ Cat.Hom.toFunctor (𝟙 natCategory))
      (G := Cat.Hom.toFunctor (𝟙 natCategory) ⋙ Cat.Hom.toFunctor (𝟙 natCategory))
      n (by intro _; exact Nat.mul_comm _ _)).toCatHom₂)

/-- Every component of `emptyScalarSquare n` is `n`. -/
@[simp]
theorem emptyScalarSquare_component (n : ℕ) (x : natCategory) :
    (quintet.cellEquiv (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory)
      (emptyScalarSquare n)).toNatTrans.app x = n := by
  dsimp only [emptyScalarSquare]
  erw [Equiv.apply_symm_apply]
  rfl

/-- `emptyScalarSquare 6` is not the identity 2-cell on `𝟙 natCategory ≫ 𝟙 natCategory`. -/
theorem emptyScalarSquare_six_ne_id :
    quintet.cellEquiv (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory)
      (emptyScalarSquare 6) ≠ 𝟙 (𝟙 natCategory ≫ 𝟙 natCategory) := by
  intro h
  have hh := congrArg (fun α : 𝟙 natCategory ≫ 𝟙 natCategory ⟶ 𝟙 natCategory ≫ 𝟙 natCategory ↦
    α.toNatTrans.app (SingleObj.star ℕ)) h
  rw [emptyScalarSquare_component] at hh
  -- The component type is the endomorphism monoid ℕ, whose identity is 1.
  change (6 : ℕ) = 1 at hh
  norm_num at hh

/-- View `emptyScalarSquare n` as a cell in `(quintet Cat).expand` with four empty path
boundaries. -/
noncomputable def expandedEmptySquare (n : ℕ) :
    (quintet Cat).expand.Cell (@Quiver.Path.nil Cat _ natCategory)
      (@Quiver.Path.nil Cat _ natCategory) (@Quiver.Path.nil Cat _ natCategory)
      (@Quiver.Path.nil Cat _ natCategory) :=
  emptyScalarSquare n

/-- On four empty paths, `expandExtractIso` conjugates `expandedEmptySquare n` by the four
chosen nullary comparisons. -/
theorem expandExtractIso_hom_map_expandedEmptySquare (n : ℕ) :
    (quintet Cat).expandRepresentation.expandExtractIso.hom.map (expandedEmptySquare n) =
      (quintet Cat).expand.changeBottom
          ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
        ((quintet Cat).expand.changeTop
            ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
          ((quintet Cat).expand.changeRight
              ((quintet Cat).expandRepresentation.vertical.unitIso natCategory)
            ((quintet Cat).expand.changeLeft
                ((quintet Cat).expandRepresentation.vertical.unitIso natCategory)
              (expandedEmptySquare n)))) :=
  ImplicitDoubleCategory.Representation.expandExtractIso_hom_map_nil
    (quintet Cat).expandRepresentation (expandedEmptySquare n)

/-- Applying the inverse nullary comparisons recovers `expandedEmptySquare n` on its four
empty path boundaries. -/
theorem changeLeft_changeRight_changeTop_changeBottom_expandExtractIso_hom_map_expandedEmptySquare
    (n : ℕ) :
    (quintet Cat).expand.changeLeft
        ((quintet Cat).expandRepresentation.vertical.unitIso natCategory).symm
      ((quintet Cat).expand.changeRight
          ((quintet Cat).expandRepresentation.vertical.unitIso natCategory).symm
        ((quintet Cat).expand.changeTop
            ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).symm
          ((quintet Cat).expand.changeBottom
              ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).symm
            ((quintet Cat).expandRepresentation.expandExtractIso.hom.map
              (expandedEmptySquare n))))) =
      expandedEmptySquare n := by
  rw [← ImplicitDoubleCategory.Representation.expandExtractIso_inv_map_nil]
  exact ImplicitDoubleCategory.Representation.expandExtractIso_inv_map_hom_map
    (quintet Cat).expandRepresentation (expandedEmptySquare n)

/-- Both comparisons compose to the identity on `expandedEmptySquare n` with no boundary
casts. -/
theorem extractExpandIso_hom_map_expandExtractIso_hom_map_expandedEmptySquare (n : ℕ) :
    (quintet Cat).extractExpandIso.hom.map
        ((quintet Cat).expandRepresentation.expandExtractIso.hom.map (expandedEmptySquare n)) =
      expandedEmptySquare n :=
  (quintet Cat).extractExpandIso_hom_map_expandExtractIso_hom_map_nil (expandedEmptySquare n)

/-- The inverse of `extractExpandIso` agrees with `expandExtractIso` on `emptyScalarSquare n`
with no boundary casts. -/
theorem extractExpandIso_inv_map_emptyScalarSquare (n : ℕ) :
    (quintet Cat).extractExpandIso.inv.map (emptyScalarSquare n) =
      (quintet Cat).expandRepresentation.expandExtractIso.hom.map (expandedEmptySquare n) :=
  (quintet Cat).extractExpandIso_inv_map_eq_expandExtractIso_hom_map_nil (emptyScalarSquare n)

/-- The scalar round-trip cell on empty boundaries retains its component `n`. -/
theorem extractExpandIso_hom_map_expandExtractIso_hom_map_expandedEmptySquare_component (n : ℕ) :
    (quintet.cellEquiv (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory) (𝟙 natCategory)
      ((quintet Cat).extractExpandIso.hom.map
        ((quintet Cat).expandRepresentation.expandExtractIso.hom.map
          (expandedEmptySquare n)))).toNatTrans.app (SingleObj.star ℕ) = n := by
  -- Unfold `expandedEmptySquare` to identify the empty-path cell with `emptyScalarSquare`.
  erw [extractExpandIso_hom_map_expandExtractIso_hom_map_expandedEmptySquare]
  exact emptyScalarSquare_component n (SingleObj.star ℕ)

/-- Triangle coherence on `expandedEmptySquare n`: composing `expandExtractIso` with the
represented expansion of `extractExpandIso` fixes the empty-boundary cell. -/
theorem expandExtractIso_trans_extractExpandIso_expandRepresented_hom_map_expandedEmptySquare
      (n : ℕ) :
    ((quintet Cat).expandRepresentation.expandExtractIso.trans
      (quintet Cat).extractExpandIso.expandRepresented).hom.map (expandedEmptySquare n) ≍
      expandedEmptySquare n := by
  rw [(quintet Cat).expandExtractIso_trans_extractExpandIso_expandRepresented,
    RepresentedImplicitDoubleIso.refl_hom,
    RepresentedImplicitDoubleFunctor.id_toImplicitDoubleFunctor,
    ImplicitDoubleFunctor.id_toStrictDoubleFunctor, StrictDoubleFunctor.id_map]
  rfl

/-! ### Length-three horizontal and vertical cells -/

/-- The endofunctor induced by cubing natural numbers in `SingleObj ℕ`. -/
def cubing : natCategory ⟶ natCategory := (powMonoidHom (α := ℕ) 3).toFunctor.toCatHom

/-- Cubing acts on every morphism of the one-object category by its third power. -/
@[simp]
theorem cubing_map {x y : natCategory} (n : ℕ) :
    cubing.toFunctor.map (X := x) (Y := y) n = (n ^ 3 : ℕ) := (rfl)

/-- Singleton path on `cubing` in `Cat`. -/
def cubingPath : Quiver.Path natCategory natCategory := cubing.toPath

/-- A path of three cubing functors in `Cat`. -/
abbrev cubingTriplePath : Quiver.Path natCategory natCategory :=
  ((Quiver.Path.nil.cons cubing).cons cubing).cons cubing

/-- `cubingTriplePath` has length three. -/
theorem cubingTriplePath_length : cubingTriplePath.length = 3 := rfl

/-- A quintet square on `cubing` whose natural transformation has constant component `n`. -/
noncomputable def cubingSquare (n : ℕ) :
    (quintet Cat).Cell cubing cubing cubing cubing :=
  (quintet.cellEquiv cubing cubing cubing cubing).symm
    ((SingleObj.natTrans (F := cubing.toFunctor ⋙ cubing.toFunctor)
      (G := cubing.toFunctor ⋙ cubing.toFunctor)
      n (by intro _; exact Nat.mul_comm _ _)).toCatHom₂)

/-- Every component of `cubingSquare n` is `n`. -/
@[simp]
theorem cubingSquare_component (n : ℕ) (x : natCategory) :
    (quintet.cellEquiv cubing cubing cubing cubing (cubingSquare n)).toNatTrans.app x = n := by
  dsimp only [cubingSquare]
  erw [Equiv.apply_symm_apply]
  rfl

/-- An expanded cubing square with singleton path boundaries. -/
noncomputable def expandedCubingSquare (n : ℕ) :
    (quintet Cat).expand.Cell cubingPath cubingPath cubingPath cubingPath :=
  ((quintet Cat).expandSquareEquiv cubing cubing cubing cubing).symm (cubingSquare n)

/-- Paste three cubing squares horizontally with components `2`, `3`, and `5`. -/
noncomputable def tripleRow :
    (quintet Cat).Cell ((cubing ≫ cubing) ≫ cubing) ((cubing ≫ cubing) ≫ cubing)
      cubing cubing :=
  (quintet Cat).hComp ((quintet Cat).hComp (cubingSquare 2) (cubingSquare 3)) (cubingSquare 5)

/-- The triple horizontal composite has component `(2³ * 3)³ * 5 = 69120`. -/
theorem tripleRow_component :
    (quintet.cellEquiv ((cubing ≫ cubing) ≫ cubing) ((cubing ≫ cubing) ≫ cubing)
      cubing cubing tripleRow).toNatTrans.app (SingleObj.star ℕ) = (69120 : ℕ) := by
  dsimp only [tripleRow]
  erw [quintet.cellEquiv_hComp, quintet.cellEquiv_hComp]
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, cubingSquare_component]
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, eqToHom_refl,
    Category.id_comp, Category.comp_id]
  -- Match the bundled category composition with multiplication on its morphisms.
  repeat erw [SingleObj.comp_as_mul]
  simp only [cubing_map]
  -- Specify ℕ explicitly because the component type is still a bundled category hom.
  exact (show ((3 * 2 ^ 3) ^ 3 * 5 : ℕ) = 69120 by norm_num)

/-- Paste the three expanded cubing squares horizontally on length-three top and bottom
paths. -/
noncomputable def expandedTripleRow :
    (quintet Cat).expand.Cell cubingTriplePath cubingTriplePath cubingPath cubingPath :=
  (quintet Cat).expand.hComp
    ((quintet Cat).expand.hComp (expandedCubingSquare 2) (expandedCubingSquare 3))
    (expandedCubingSquare 5)

/-- Evaluating the boundaries of `expandedTripleRow` recovers `tripleRow`. -/
theorem cast_expandedTripleRow :
    Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
      (by simp) (by simp)
      (by simp [cubingPath]) (by simp [cubingPath]) expandedTripleRow = tripleRow := by
  dsimp only [expandedTripleRow, expandedCubingSquare, tripleRow]
  -- Expanded cells are indexed by paths; these formulas use their evaluated boundaries.
  erw [(quintet Cat).expand_hComp, (quintet Cat).expand_hComp]
  simp only [expandSquareEquiv_symm_apply]
  -- The casts live in the original cell family, behind the expanded path indexing.
  erw [hComp_cast_cast, hComp_cast_cast, Cell.cast_cast, Cell.cast_rfl]

/-- `expandedTripleRow` retains the nontrivial component `69120` after evaluation. -/
theorem expandedTripleRow_component :
    (quintet.cellEquiv ((cubing ≫ cubing) ≫ cubing) ((cubing ≫ cubing) ≫ cubing)
      cubing cubing
      (Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (by simp) (by simp)
        (by simp [cubingPath]) (by simp [cubingPath]) expandedTripleRow)).toNatTrans.app
        (SingleObj.star ℕ) = (69120 : ℕ) := by
  rw [cast_expandedTripleRow]
  exact tripleRow_component

/-- On `expandedTripleRow`, `expandExtractIso` reduces the length-three top and bottom
paths via the whiskered inner binary comparison followed by the outer binary comparison. -/
theorem expandExtractIso_hom_map_expandedTripleRow :
    (quintet Cat).expandRepresentation.expandExtractIso.hom.map expandedTripleRow =
      Cell.cast (D := (quintet Cat).expand.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.horizontal.rep_eq_composePath cubingTriplePath))
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.horizontal.rep_eq_composePath cubingTriplePath))
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.vertical.rep_eq_composePath cubingPath))
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.vertical.rep_eq_composePath cubingPath))
        ((quintet Cat).expand.changeBottom
            ((quintet Cat).expandRepresentation.horizontal.mulIso
              ((quintet Cat).expandRepresentation.horizontal.mul cubing cubing) cubing)
          ((quintet Cat).expand.changeBottom
              (((quintet Cat).expand.hWhiskerRight cubing.toPath).mapIso
                ((quintet Cat).expandRepresentation.horizontal.mulIso cubing cubing))
            ((quintet Cat).expand.changeTop
                ((quintet Cat).expandRepresentation.horizontal.mulIso
                  ((quintet Cat).expandRepresentation.horizontal.mul cubing cubing) cubing)
              ((quintet Cat).expand.changeTop
                  (((quintet Cat).expand.hWhiskerRight cubing.toPath).mapIso
                    ((quintet Cat).expandRepresentation.horizontal.mulIso cubing cubing))
                ((quintet Cat).expand.changeRight
                    ((quintet Cat).expandRepresentation.vertical.repIso cubingPath)
                  ((quintet Cat).expand.changeLeft
                      ((quintet Cat).expandRepresentation.vertical.repIso cubingPath)
                    expandedTripleRow)))))) := by
  rw [ImplicitDoubleCategory.Representation.expandExtractIso_hom_map_bottom_cons_cons]
  -- Reduce the two-edge prefix before expanding the remaining length-three boundary.
  erw [HorizontalRepresentation.repIso_cons_cons_nil]
  -- The top reduction is the same prefix recursion inside the bottom boundary changes.
  erw [HorizontalRepresentation.repIso_cons_cons,
    HorizontalRepresentation.repIso_cons_cons_nil, (quintet Cat).expand.changeTop_trans]
  -- Singleton notation and the expanded cell family compute to the same boundary casts.
  rfl

/-- Conjugating back by the inverse two-step comparisons cancels and recovers
`expandedTripleRow`. -/
theorem
  changeLeft_changeRight_changeTop_changeBottom_cast_expandExtractIso_hom_map_expandedTripleRow :
    (quintet Cat).expand.changeLeft
        ((quintet Cat).expandRepresentation.vertical.repIso cubingPath).symm
      ((quintet Cat).expand.changeRight
          ((quintet Cat).expandRepresentation.vertical.repIso cubingPath).symm
        ((quintet Cat).expand.changeTop
            (((quintet Cat).expand.hWhiskerRight cubing.toPath).mapIso
              ((quintet Cat).expandRepresentation.horizontal.mulIso cubing cubing)).symm
          ((quintet Cat).expand.changeTop
              ((quintet Cat).expandRepresentation.horizontal.mulIso
                ((quintet Cat).expandRepresentation.horizontal.mul cubing cubing) cubing).symm
            ((quintet Cat).expand.changeBottom
                (((quintet Cat).expand.hWhiskerRight cubing.toPath).mapIso
                  ((quintet Cat).expandRepresentation.horizontal.mulIso cubing cubing)).symm
              ((quintet Cat).expand.changeBottom
                  ((quintet Cat).expandRepresentation.horizontal.mulIso
                    ((quintet Cat).expandRepresentation.horizontal.mul cubing cubing)
                    cubing).symm
                (Cell.cast (D := (quintet Cat).expand.toDoubleCategoryStruct)
                  (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
                    ((congrArg composePath
                        (ImplicitDoubleCategory.Representation.expandExtractIso_hom_hMap
                          (quintet Cat).expandRepresentation cubingTriplePath)).trans
                      ((quintet Cat).expandRepresentation.horizontal.rep_eq_composePath
                        cubingTriplePath).symm))
                  (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
                    ((congrArg composePath
                        (ImplicitDoubleCategory.Representation.expandExtractIso_hom_hMap
                          (quintet Cat).expandRepresentation cubingTriplePath)).trans
                      ((quintet Cat).expandRepresentation.horizontal.rep_eq_composePath
                        cubingTriplePath).symm))
                  (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
                    ((congrArg composePath
                        (ImplicitDoubleCategory.Representation.expandExtractIso_hom_vMap
                          (quintet Cat).expandRepresentation cubingPath)).trans
                      ((quintet Cat).expandRepresentation.vertical.rep_eq_composePath
                        cubingPath).symm))
                  (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
                    ((congrArg composePath
                        (ImplicitDoubleCategory.Representation.expandExtractIso_hom_vMap
                          (quintet Cat).expandRepresentation cubingPath)).trans
                      ((quintet Cat).expandRepresentation.vertical.rep_eq_composePath
                        cubingPath).symm))
                  ((quintet Cat).expandRepresentation.expandExtractIso.hom.map
                    expandedTripleRow))))))) =
      expandedTripleRow := by
  have h := ImplicitDoubleCategory.Representation.expandExtractIso_inv_map_hom_map
    (quintet Cat).expandRepresentation expandedTripleRow
  rw [ImplicitDoubleCategory.Representation.expandExtractIso_inv_map_top_cons_cons] at h
  -- The prefix is a two-edge path; unfold it and the bottom comparison into binary steps.
  erw [HorizontalRepresentation.repIso_cons_cons_nil] at h
  erw [HorizontalRepresentation.repIso_cons_cons, HorizontalRepresentation.repIso_cons_cons_nil,
    Iso.trans_symm, (quintet Cat).expand.changeBottom_trans] at h
  exact h

/-- Paste three cubing squares vertically with components `2`, `3`, and `5`. -/
noncomputable def tripleCol :
    (quintet Cat).Cell cubing cubing
      ((cubing ≫ cubing) ≫ cubing) ((cubing ≫ cubing) ≫ cubing) :=
  (quintet Cat).vComp ((quintet Cat).vComp (cubingSquare 2) (cubingSquare 3)) (cubingSquare 5)

/-- The triple vertical composite has component `(2³ * 3)³ * 5 = 69120`. -/
theorem tripleCol_component :
    (quintet.cellEquiv cubing cubing
      ((cubing ≫ cubing) ≫ cubing) ((cubing ≫ cubing) ≫ cubing)
      tripleCol).toNatTrans.app (SingleObj.star ℕ) = (69120 : ℕ) := by
  dsimp only [tripleCol]
  erw [quintet.cellEquiv_vComp, quintet.cellEquiv_vComp]
  simp only [Cat.Hom₂.comp_app, Cat.whiskerLeft_app, Cat.whiskerRight_app,
    Cat.associator_hom_app, Cat.associator_inv_app, cubingSquare_component]
  simp only [Cat.Hom.comp_toFunctor, Functor.comp_obj, eqToHom_refl,
    Category.id_comp]
  -- Match the bundled category composition with multiplication on its morphisms.
  repeat erw [SingleObj.comp_as_mul]
  repeat erw [SingleObj.id_as_one]
  simp only [cubing_map]
  -- Specify ℕ explicitly because the component type is still a bundled category hom.
  exact (show ((3 * 2 ^ 3) ^ 3 * 5 : ℕ) = 69120 by norm_num)

/-- Paste the three expanded cubing squares vertically on length-three left and right
paths. -/
noncomputable def expandedTripleCol :
    (quintet Cat).expand.Cell cubingPath cubingPath cubingTriplePath cubingTriplePath :=
  (quintet Cat).expand.vComp
    ((quintet Cat).expand.vComp (expandedCubingSquare 2) (expandedCubingSquare 3))
    (expandedCubingSquare 5)

/-- Evaluating the boundaries of `expandedTripleCol` recovers `tripleCol`. -/
theorem cast_expandedTripleCol :
    Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
      (by simp [cubingPath]) (by simp [cubingPath])
      (by simp) (by simp)
      expandedTripleCol = tripleCol := by
  dsimp only [expandedTripleCol, expandedCubingSquare, tripleCol]
  -- Expanded cells are indexed by paths; these formulas use their evaluated boundaries.
  erw [(quintet Cat).expand_vComp, (quintet Cat).expand_vComp]
  simp only [expandSquareEquiv_symm_apply]
  -- The casts live in the original cell family, behind the expanded path indexing.
  erw [vComp_cast_cast, vComp_cast_cast, Cell.cast_cast, Cell.cast_rfl]

/-- `expandedTripleCol` retains the nontrivial component `69120` after evaluation. -/
theorem expandedTripleCol_component :
    (quintet.cellEquiv cubing cubing
      ((cubing ≫ cubing) ≫ cubing) ((cubing ≫ cubing) ≫ cubing)
      (Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (by simp [cubingPath]) (by simp [cubingPath])
        (by simp) (by simp)
        expandedTripleCol)).toNatTrans.app (SingleObj.star ℕ) = (69120 : ℕ) := by
  rw [cast_expandedTripleCol]
  exact tripleCol_component

/-- On `expandedTripleCol`, `expandExtractIso` reduces the length-three left and right
paths via the whiskered inner binary comparison followed by the outer binary comparison. -/
theorem expandExtractIso_hom_map_expandedTripleCol :
    (quintet Cat).expandRepresentation.expandExtractIso.hom.map expandedTripleCol =
      Cell.cast (D := (quintet Cat).expand.toDoubleCategoryStruct)
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.horizontal.rep_eq_composePath cubingPath))
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.horizontal.rep_eq_composePath cubingPath))
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.vertical.rep_eq_composePath cubingTriplePath))
        (congrArg (@Quiver.Hom.toPath Cat _ natCategory natCategory)
          ((quintet Cat).expandRepresentation.vertical.rep_eq_composePath cubingTriplePath))
        ((quintet Cat).expand.changeBottom
            ((quintet Cat).expandRepresentation.horizontal.repIso cubingPath)
          ((quintet Cat).expand.changeTop
              ((quintet Cat).expandRepresentation.horizontal.repIso cubingPath)
            ((quintet Cat).expand.changeRight
                ((quintet Cat).expandRepresentation.vertical.mulIso
                  ((quintet Cat).expandRepresentation.vertical.mul cubing cubing) cubing)
              ((quintet Cat).expand.changeRight
                  (((quintet Cat).expand.transpose.hWhiskerRight cubing.toPath).mapIso
                    ((quintet Cat).expandRepresentation.vertical.mulIso cubing cubing))
                ((quintet Cat).expand.changeLeft
                    ((quintet Cat).expandRepresentation.vertical.mulIso
                      ((quintet Cat).expandRepresentation.vertical.mul cubing cubing) cubing)
                  ((quintet Cat).expand.changeLeft
                      (((quintet Cat).expand.transpose.hWhiskerRight cubing.toPath).mapIso
                        ((quintet Cat).expandRepresentation.vertical.mulIso cubing cubing))
                    expandedTripleCol)))))) := by
  rw [ImplicitDoubleCategory.Representation.expandExtractIso_hom_map_right_cons_cons]
  -- Reduce the two-edge prefix before expanding the remaining length-three boundary.
  erw [HorizontalRepresentation.repIso_cons_cons_nil]
  -- The left reduction is the transposed prefix recursion inside the right boundary changes.
  erw [HorizontalRepresentation.repIso_cons_cons,
    HorizontalRepresentation.repIso_cons_cons_nil, (quintet Cat).expand.changeLeft_trans]
  exact eq_of_heq (Cell.cast_heq_cast _ _ _ _ _ _ _ _ _)

/-- Applying the inverse of `expandExtractIso` recovers `expandedTripleCol` on its original
length-three left and right boundaries. -/
theorem expandExtractIso_inv_map_hom_map_expandedTripleCol :
    (quintet Cat).expandRepresentation.expandExtractIso.inv.map
        ((quintet Cat).expandRepresentation.expandExtractIso.hom.map expandedTripleCol) =
      expandedTripleCol :=
  ImplicitDoubleCategory.Representation.expandExtractIso_inv_map_hom_map
    (quintet Cat).expandRepresentation expandedTripleCol

/-- The vertical length-three round-trip still evaluates to `69120`. -/
theorem expandedTripleCol_roundtrip_component :
    (quintet.cellEquiv cubing cubing
      ((cubing ≫ cubing) ≫ cubing) ((cubing ≫ cubing) ≫ cubing)
      (Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (by simp [cubingPath]) (by simp [cubingPath])
        (by simp) (by simp)
        ((quintet Cat).expandRepresentation.expandExtractIso.inv.map
          ((quintet Cat).expandRepresentation.expandExtractIso.hom.map
            expandedTripleCol)))).toNatTrans.app (SingleObj.star ℕ) = (69120 : ℕ) := by
  rw [expandExtractIso_inv_map_hom_map_expandedTripleCol]
  exact expandedTripleCol_component

section TripleReductionChecks

open scoped Bicategory

-- The two binary reductions of `[cubing, cubing, cubing]` compare via the induced horizontal
-- generator associator in `(quintet Cat).expand`.
example :
    ((quintet Cat).expandRepresentation.horizontal.repIso cubingTriplePath).symm ≪≫
        (quintet Cat).expandRepresentation.horizontal.rightReductionIso cubing cubing cubing =
      ((quintet Cat).expand.singletonFunctor natCategory natCategory).mapIso
        (@Bicategory.associator
          (quintet Cat).expandRepresentation.horizontal.GeneratorBicategory _
          ⟨natCategory⟩ ⟨natCategory⟩ ⟨natCategory⟩ ⟨natCategory⟩ cubing cubing cubing) :=
  (quintet Cat).expandRepresentation.horizontal.repIso_triple_symm_trans_rightReductionIso
    cubing cubing cubing

-- The explicit binary reductions of `[cubing, cubing, cubing]` agree with the vertical generator
-- associator in `(quintet Cat).expand`.
example :
    (((quintet Cat).expand.transpose.hWhiskerRight cubingPath).mapIso
          ((quintet Cat).expandRepresentation.vertical.mulIso cubing cubing) ≪≫
        (quintet Cat).expandRepresentation.vertical.mulIso
          ((quintet Cat).expandRepresentation.vertical.mul cubing cubing) cubing).symm ≪≫
      (((quintet Cat).expand.transpose.hWhiskerLeft cubingPath).mapIso
          ((quintet Cat).expandRepresentation.vertical.mulIso cubing cubing) ≪≫
        (quintet Cat).expandRepresentation.vertical.mulIso cubing
          ((quintet Cat).expandRepresentation.vertical.mul cubing cubing)) =
      ((quintet Cat).expand.transpose.singletonFunctor natCategory natCategory).mapIso
        (@Bicategory.associator
          (quintet Cat).expandRepresentation.vertical.GeneratorBicategory _
          ⟨natCategory⟩ ⟨natCategory⟩ ⟨natCategory⟩ ⟨natCategory⟩ cubing cubing cubing) := by
  have h := (quintet Cat).expandRepresentation.vertical.repIso_triple_symm_trans_rightReductionIso
    cubing cubing cubing
  rw [HorizontalRepresentation.repIso_triple, HorizontalRepresentation.rightReductionIso_def] at h
  exact h

-- Changing the length-three top path `cubingTriplePath` on `expandedTripleRow` via `repIso` and
-- the induced associator agrees with changing it directly via `rightReductionIso`.
example :
    (quintet Cat).expand.changeTop
        (((quintet Cat).expand.singletonFunctor natCategory natCategory).mapIso
          (@Bicategory.associator
            (quintet Cat).expandRepresentation.horizontal.GeneratorBicategory _
            ⟨natCategory⟩ ⟨natCategory⟩ ⟨natCategory⟩ ⟨natCategory⟩ cubing cubing cubing))
        ((quintet Cat).expand.changeTop
          ((quintet Cat).expandRepresentation.horizontal.repIso cubingTriplePath)
          expandedTripleRow) =
      (quintet Cat).expand.changeTop
        ((quintet Cat).expandRepresentation.horizontal.rightReductionIso cubing cubing cubing)
        expandedTripleRow :=
  (quintet Cat).expandRepresentation.horizontal.changeTop_associator_changeTop_repIso_triple
    cubing cubing cubing expandedTripleRow

end TripleReductionChecks

end TauCeti.Examples.Quintet
