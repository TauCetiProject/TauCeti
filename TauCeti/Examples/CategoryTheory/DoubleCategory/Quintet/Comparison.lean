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

## References

* A. D. Fairbanks and M. Shulman, *Doubly weak double categories*, Applied
  Categorical Structures **34** (2026), article 26; Proposition 3.13 and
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

end TauCeti.Examples.Quintet
