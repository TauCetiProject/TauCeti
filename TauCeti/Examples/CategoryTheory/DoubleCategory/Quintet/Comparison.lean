/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Examples.CategoryTheory.DoubleCategory.Quintet.Basic
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Comparison
public import TauCeti.CategoryTheory.DoubleCategory.Expansion.Extraction

/-!
# A nontrivial grid through the two double-category comparisons

The quintet squares with components 2, 3, 5 and 7 have nonidentity functors on
every boundary. Here they are pasted in the path expansion and in the extraction
of its canonical representation. Evaluation and the extraction-after-expansion
comparison recover the original grid, whose component is 25200.

The expansion-after-extraction comparison is also exercised on the expanded
grid. Its four boundaries have length two, so this calculation uses the recursive
representation comparisons rather than only singleton comparisons. Both orders
of pasting agree, and the inverse comparison recovers the original expanded cell.

The nullary comparisons retain distinct empty and singleton identity paths. Their cell
formulas and boundary changes are checked alongside the binary comparison for `squaring`.

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Definition 3.12, Proposition 3.13 and
  Corollary 3.14.
-/

public section

namespace TauCeti.Examples.Quintet

open CategoryTheory StrictDoubleCategory DoubleCategoryStruct

/-- The singleton boundary used for the four expanded scalar squares. -/
def squaringPath : Quiver.Path natCategory natCategory := squaring.toPath

/-- A scalar square with singleton path boundaries. -/
noncomputable def expandedScalarSquare (n : ℕ) :
    (quintet Cat).expand.Cell squaringPath squaringPath squaringPath squaringPath :=
  ((quintet Cat).expandSquareEquiv squaring squaring squaring squaring).symm (scalarSquare n)

/-- Paste rows of the grid in the path double category. -/
noncomputable def expandedRows : (quintet Cat).expand.Cell
    (squaringPath.comp squaringPath) (squaringPath.comp squaringPath)
    (squaringPath.comp squaringPath) (squaringPath.comp squaringPath) :=
  (quintet Cat).expand.vComp
    ((quintet Cat).expand.hComp (expandedScalarSquare 2) (expandedScalarSquare 3))
    ((quintet Cat).expand.hComp (expandedScalarSquare 5) (expandedScalarSquare 7))

/-- Paste columns of the same expanded grid. -/
noncomputable def expandedColumns : (quintet Cat).expand.Cell
    (squaringPath.comp squaringPath) (squaringPath.comp squaringPath)
    (squaringPath.comp squaringPath) (squaringPath.comp squaringPath) :=
  (quintet Cat).expand.hComp
    ((quintet Cat).expand.vComp (expandedScalarSquare 2) (expandedScalarSquare 5))
    ((quintet Cat).expand.vComp (expandedScalarSquare 3) (expandedScalarSquare 7))

/-- The two orders of pasting in the expansion agree on the same four paths. -/
theorem expandedRows_eq_expandedColumns : expandedRows = expandedColumns :=
  (quintet Cat).expand.interchange _ _ _ _

/-- Evaluating the expanded row-first grid recovers the original grid, with all
four evaluated boundaries transported to the composite squaring functor. -/
theorem cast_expandedRows :
    Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
      (by simp [squaringPath]) (by simp [squaringPath])
      (by simp [squaringPath]) (by simp [squaringPath]) expandedRows = rows := by
  dsimp only [expandedRows, expandedScalarSquare]
  -- Expanded cells are indexed by paths; these formulas use their evaluated boundaries.
  erw [(quintet Cat).expand_vComp, (quintet Cat).expand_hComp,
    (quintet Cat).expand_hComp]
  simp only [expandSquareEquiv_symm_apply, Cell.cast_cast]
  -- The casts live in the original cell family, behind the expanded path indexing.
  erw [hComp_cast_cast, hComp_cast_cast, vComp_cast_cast, Cell.cast_cast, Cell.cast_rfl]
  exact rows_def.symm

/-- Expanded pasting still has the component 25200 after evaluation. -/
theorem expandedRows_component :
    (quintet.cellEquiv (squaring ≫ squaring) (squaring ≫ squaring)
      (squaring ≫ squaring) (squaring ≫ squaring)
      (Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (by simp [squaringPath]) (by simp [squaringPath])
        (by simp [squaringPath]) (by simp [squaringPath]) expandedRows)).toNatTrans.app
        (SingleObj.star ℕ) = (25200 : ℕ) := by
  rw [cast_expandedRows]
  exact rows_component

/-- Paste rows using the extracted square operations and their chosen comparisons.
The scalar cells already have the required singleton boundaries. -/
noncomputable def extractedRows : (quintet Cat).expandRepresentation.extract.Cell
    (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) :=
  (quintet Cat).expandRepresentation.extract.vComp
    ((quintet Cat).expandRepresentation.extract.hComp
      (expandedScalarSquare 2) (expandedScalarSquare 3))
    ((quintet Cat).expandRepresentation.extract.hComp
      (expandedScalarSquare 5) (expandedScalarSquare 7))

/-- Paste columns using the extracted square operations. -/
noncomputable def extractedColumns : (quintet Cat).expandRepresentation.extract.Cell
    (squaring ≫ squaring) (squaring ≫ squaring)
    (squaring ≫ squaring) (squaring ≫ squaring) :=
  (quintet Cat).expandRepresentation.extract.hComp
    ((quintet Cat).expandRepresentation.extract.vComp
      (expandedScalarSquare 2) (expandedScalarSquare 5))
    ((quintet Cat).expandRepresentation.extract.vComp
      (expandedScalarSquare 3) (expandedScalarSquare 7))

/-- Interchange also holds for the represented square operations after extraction. -/
theorem extractedRows_eq_extractedColumns : extractedRows = extractedColumns :=
  (quintet Cat).expandRepresentation.extract.interchange _ _ _ _

/-- The first comparison sends the grid pasted after extraction to the original grid. -/
theorem extractExpandIso_hom_map_extractedRows :
    (quintet Cat).extractExpandIso.hom.map extractedRows = rows := by
  dsimp only [extractedRows]
  -- The edge-category wrappers compute to the original boundary arrows.
  erw [extractExpandIso_hom_map]
  -- Extraction's carrier is the represented singleton-square carrier.
  erw [ImplicitDoubleCategory.Representation.extract_vComp, expandSquareEquiv_vComp,
    ImplicitDoubleCategory.Representation.extract_hComp,
    ImplicitDoubleCategory.Representation.extract_hComp,
    expandSquareEquiv_hComp, expandSquareEquiv_hComp]
  simp only [expandedScalarSquare, Equiv.apply_symm_apply, rows_def]
  -- Extracted edge composition reduces to the original squaring ≫ squaring boundary.
  rfl

/-- The extracted grid has the same nontrivial component under the first comparison. -/
theorem extractedRows_component :
    (quintet.cellEquiv (squaring ≫ squaring) (squaring ≫ squaring)
      (squaring ≫ squaring) (squaring ≫ squaring)
      ((quintet Cat).extractExpandIso.hom.map extractedRows)).toNatTrans.app
        (SingleObj.star ℕ) = (25200 : ℕ) := by
  rw [extractExpandIso_hom_map_extractedRows]
  exact rows_component

/-- Paste the images of the four expanded squares after expansion of the extraction.
Every outside boundary is still a path of length two. -/
noncomputable def reexpandedRows :
    (quintet Cat).expandRepresentation.extract.expand.Cell
      (squaringPath.comp squaringPath) (squaringPath.comp squaringPath)
      (squaringPath.comp squaringPath) (squaringPath.comp squaringPath) :=
  let F := (quintet Cat).expandRepresentation.expandExtractIso.hom
  let E := (quintet Cat).expandRepresentation.extract.expand
  E.vComp
    (E.hComp (F.map (expandedScalarSquare 2)) (F.map (expandedScalarSquare 3)))
    (E.hComp (F.map (expandedScalarSquare 5)) (F.map (expandedScalarSquare 7)))

/-- Paste the same images in the other order after expansion of the extraction. -/
noncomputable def reexpandedColumns :
    (quintet Cat).expandRepresentation.extract.expand.Cell
      (squaringPath.comp squaringPath) (squaringPath.comp squaringPath)
      (squaringPath.comp squaringPath) (squaringPath.comp squaringPath) :=
  let F := (quintet Cat).expandRepresentation.expandExtractIso.hom
  let E := (quintet Cat).expandRepresentation.extract.expand
  E.hComp
    (E.vComp (F.map (expandedScalarSquare 2)) (F.map (expandedScalarSquare 5)))
    (E.vComp (F.map (expandedScalarSquare 3)) (F.map (expandedScalarSquare 7)))

/-- The second comparison preserves the grid with nonsingleton boundaries. -/
theorem expandExtractIso_hom_map_expandedRows :
    (quintet Cat).expandRepresentation.expandExtractIso.hom.map expandedRows =
      reexpandedRows := by
  rw [ImplicitDoubleCategory.Representation.expandExtractIso_hom_map]
  dsimp only [expandedRows, reexpandedRows]
  -- The path-category operation projections have the same free-path boundaries.
  erw [ImplicitDoubleCategory.Representation.expandExtractCellEquiv_vComp,
    ImplicitDoubleCategory.Representation.expandExtractCellEquiv_hComp,
    ImplicitDoubleCategory.Representation.expandExtractCellEquiv_hComp]
  -- Each scalar image reduces expandExtractIso.hom.map to expandExtractCellEquiv;
  -- squaringPath reduces to squaring.toPath in the singleton boundary indices.
  rfl

/-- Interchange identifies the two pastings after the second comparison. -/
theorem reexpandedRows_eq_reexpandedColumns : reexpandedRows = reexpandedColumns :=
  (quintet Cat).expandRepresentation.extract.expand.interchange _ _ _ _

/-- The inverse of the second comparison recovers the expanded grid on its original
four length-two boundaries. -/
theorem expandExtractIso_inv_map_reexpandedRows :
    (quintet Cat).expandRepresentation.expandExtractIso.inv.map reexpandedRows =
      expandedRows := by
  rw [← expandExtractIso_hom_map_expandedRows]
  exact eq_of_heq
    ((quintet Cat).expandRepresentation.expandExtractIso.toStrictDoubleIso.inv_map_hom_map_heq
      expandedRows)

/-- The grid pasted after the second comparison still evaluates to 25200. -/
theorem reexpandedRows_component :
    (quintet.cellEquiv (squaring ≫ squaring) (squaring ≫ squaring)
      (squaring ≫ squaring) (squaring ≫ squaring)
      (Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (by simp [squaringPath]) (by simp [squaringPath])
        (by simp [squaringPath]) (by simp [squaringPath])
        ((quintet Cat).expandRepresentation.expandExtractIso.inv.map
          reexpandedRows))).toNatTrans.app
        (SingleObj.star ℕ) = (25200 : ℕ) := by
  rw [expandExtractIso_inv_map_reexpandedRows]
  exact expandedRows_component

section QuintetChecks

/-- Expansion evaluates the empty path at `natCategory` to `𝟙 natCategory`. -/
theorem quintet_composePath_nil :
    @composePath Cat _ natCategory natCategory
      (@Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory) =
      𝟙 natCategory :=
  rfl

/-- Expansion evaluates the length-two path `[squaring, squaring]` to `squaring ≫ squaring`. -/
theorem quintet_composePath_two :
    @composePath Cat _ natCategory natCategory
      ((@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring).comp
        (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring)) =
      squaring ≫ squaring := by
  simp

/-- In `(quintet Cat).expand`, the forward nullary comparison `[] ≅ [𝟙 natCategory]` is the
vertical identity cell of `𝟙 natCategory` after evaluation transport. -/
theorem quintet_unitIso_hom_cell :
    ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).hom.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        rfl (composePath_toPath (𝟙 natCategory)).symm rfl rfl
        ((quintet Cat).vId (𝟙 natCategory)) :=
  (quintet Cat).expandHorizontalRepresentation_unitIso_hom_cell natCategory

/-- In `(quintet Cat).expand`, the inverse nullary comparison `[𝟙 natCategory] ≅ []` is the
vertical identity cell of `𝟙 natCategory` after evaluation transport. -/
theorem quintet_unitIso_inv_cell :
    ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).inv.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (composePath_toPath (𝟙 natCategory)).symm rfl rfl rfl
        ((quintet Cat).vId (𝟙 natCategory)) :=
  (quintet Cat).expandHorizontalRepresentation_unitIso_inv_cell natCategory

/-- In `(quintet Cat).expand`, the forward binary comparison `[squaring, squaring] ≅
[squaring ≫ squaring]` is the vertical identity cell of `squaring ≫ squaring` after
evaluation transport. -/
theorem quintet_mulIso_hom_cell :
    ((quintet Cat).expandRepresentation.horizontal.mulIso squaring squaring).hom.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (by simp) (composePath_toPath (squaring ≫ squaring)).symm rfl rfl
        ((quintet Cat).vId (squaring ≫ squaring)) :=
  (quintet Cat).expandHorizontalRepresentation_mulIso_hom_cell squaring squaring

/-- In `(quintet Cat).expand`, the inverse binary comparison `[squaring ≫ squaring] ≅
[squaring, squaring]` is the vertical identity cell of `squaring ≫ squaring` after
evaluation transport. -/
theorem quintet_mulIso_inv_cell :
    ((quintet Cat).expandRepresentation.horizontal.mulIso squaring squaring).inv.cell =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (composePath_toPath (squaring ≫ squaring)).symm (by simp) rfl rfl
        ((quintet Cat).vId (squaring ≫ squaring)) :=
  (quintet Cat).expandHorizontalRepresentation_mulIso_inv_cell squaring squaring

/-- In `(quintet Cat).expand`, the empty horizontal path and the singleton path `[𝟙]`
remain distinct. -/
theorem quintet_hNil_ne_unit_toPath :
    @Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory ≠
      @Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver natCategory natCategory
        ((quintet Cat).expandRepresentation.horizontal.unit natCategory) :=
  Quiver.Path.nil_ne_cons _ _

/-- In `(quintet Cat).expand`, the empty vertical path and the singleton path `[𝟙]`
remain distinct. -/
theorem quintet_vNil_ne_unit_toPath :
    @Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory ≠
      @Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver natCategory natCategory
        ((quintet Cat).expandRepresentation.vertical.unit natCategory) :=
  Quiver.Path.nil_ne_cons _ _

/-- The recursive comparison for `[]` in `(quintet Cat).expand` is the chosen nullary
comparison. -/
theorem quintet_repIso_nil :
    (quintet Cat).expandRepresentation.horizontal.repIso
      (@Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory) =
      (quintet Cat).expandRepresentation.horizontal.unitIso natCategory :=
  StrictDoubleCategory.HorizontalRepresentation.repIso_nil _ natCategory

/-- The recursive comparison for `[squaring]` in `(quintet Cat).expand` is the identity. -/
theorem quintet_repIso_singleton :
    (quintet Cat).expandRepresentation.horizontal.repIso
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
        natCategory natCategory squaring) = Iso.refl _ :=
  StrictDoubleCategory.HorizontalRepresentation.repIso_cons_nil _ squaring

/-- Replacing the empty top boundary of `(quintet Cat).expand.hId squaring.toPath` by
`[𝟙 natCategory]` via the horizontal nullary comparison and returning via its inverse
recovers the original cell. -/
theorem quintet_changeTop_hUnitIso_roundtrip :
    (quintet Cat).expand.changeTop
      ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).symm
      ((quintet Cat).expand.changeTop
        ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
        ((quintet Cat).expand.hId
          (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
            natCategory natCategory squaring))) =
      (quintet Cat).expand.hId
        (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring) :=
  (quintet Cat).expand.changeTop_symm_changeTop _ _

/-- Starting from a cell with top boundary `[𝟙 natCategory]`, replacing it by `[]` via the
inverse horizontal nullary comparison and returning via the forward comparison recovers
the cell. -/
theorem quintet_changeTop_hUnitIso_symm_roundtrip
    (α : (quintet Cat).expand.Cell
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver natCategory natCategory
        ((quintet Cat).expandRepresentation.horizontal.unit natCategory))
      (@Quiver.Path.nil Cat (inferInstance : Category Cat).toQuiver natCategory)
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
        natCategory natCategory squaring)
      (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
        natCategory natCategory squaring)) :
    (quintet Cat).expand.changeTop
      ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
      ((quintet Cat).expand.changeTop
        ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory).symm α) = α :=
  (quintet Cat).expand.changeTop_changeTop_symm _ _

/-- Replacing the empty left boundary of `(quintet Cat).expand.vId squaring.toPath` by
`[𝟙 natCategory]` via the vertical nullary comparison and returning via its inverse
recovers the original cell. -/
theorem quintet_changeLeft_vUnitIso_roundtrip :
    (quintet Cat).expand.changeLeft
      ((quintet Cat).expandRepresentation.vertical.unitIso natCategory).symm
      ((quintet Cat).expand.changeLeft
        ((quintet Cat).expandRepresentation.vertical.unitIso natCategory)
        ((quintet Cat).expand.vId
          (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
            natCategory natCategory squaring))) =
      (quintet Cat).expand.vId
        (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
          natCategory natCategory squaring) :=
  (quintet Cat).expand.changeLeft_symm_changeLeft _ _

/-- Evaluating the cell obtained by changing the empty top boundary of `hId squaring.toPath`
to `[𝟙 natCategory]` recovers `(quintet Cat).hId squaring` after evaluation transport. -/
theorem quintet_expandEval_map_changeTop_unitIso_hId :
    (quintet Cat).expandEval.map
      ((quintet Cat).expand.changeTop
        ((quintet Cat).expandRepresentation.horizontal.unitIso natCategory)
        ((quintet Cat).expand.hId
          (@Quiver.Hom.toPath Cat (inferInstance : Category Cat).toQuiver
            natCategory natCategory squaring))) =
      Cell.cast (D := (quintet Cat).toDoubleCategoryStruct)
        (composePath_toPath (𝟙 natCategory)).symm rfl
        (composePath_toPath squaring).symm (composePath_toPath squaring).symm
        ((quintet Cat).hId squaring) := by
  -- Unfold the representation data together, keeping its dependent boundary indices aligned.
  dsimp only [expandEval, expandRepresentation, expandHorizontalRepresentation]
  simp only [edgeId, Quiver.pathCategory_id]
  rw [StrictDoubleCategory.expand_changeTop, StrictDoubleCategory.expand_hId]
  rw [← (quintet Cat).toDoubleCategoryStruct.cast_hId (composePath_toPath squaring),
    Cell.cast_cast]
  -- Empty paths evaluate to identities; the remaining cast proofs are proof-irrelevant.
  rfl

end QuintetChecks

end TauCeti.Examples.Quintet
