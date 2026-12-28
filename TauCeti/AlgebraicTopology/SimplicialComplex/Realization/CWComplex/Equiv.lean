/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

import Mathlib.Tactic.TypeStar

/-!
# CW cells under simplicial isomorphisms

The realization map of a simplicial isomorphism carries open cells, closed cells, and cell
frontiers onto the corresponding subsets of the image realization. Linear orders on the vertex
types parametrize the CW cells. The corresponding cells are indexed by the combinatorial
equivalence `TauCeti.PreAbstractSimplicialComplex.SimplicialMap.cellEquiv`.

## Main declarations

* `image_realizationMap_openCell` sends an open cell onto the open cell of the image face.
* `image_realizationMap_closedCell` sends a closed cell onto the closed cell of the image face.
* `image_realizationMap_cellFrontier` sends a cell frontier onto the frontier of the image cell.

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0 (simplicial CW structures).
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public noncomputable section

open AbstractSimplicialComplex Set Topology
open _root_.PreAbstractSimplicialComplex
open _root_.PreAbstractSimplicialComplex.SimplicialMap

namespace TauCeti.PreAbstractSimplicialComplex.SimplicialMap

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  (f : _root_.PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (g : _root_.PreAbstractSimplicialComplex.SimplicialMap
    L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (hgf : g.comp f = SimplicialMap.id K.toPreAbstractSimplicialComplex)
  (hfg : f.comp g = SimplicialMap.id L.toPreAbstractSimplicialComplex)

section Realization

variable [LinearOrder α] [LinearOrder β]

/-- A simplicial isomorphism carries an open CW cell onto the cell of the image face. -/
theorem image_realizationMap_openCell {n : ℕ} (c : RealizationCell K n) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    f.realizationMap '' RelCWComplex.openCell n ((realizationCellEquiv K n).symm c) =
      RelCWComplex.openCell n
        ((realizationCellEquiv L n).symm (cellEquiv f g hgf hfg n c)) := by
  rw [openCell_realizationCellEquiv_symm, openCell_realizationCellEquiv_symm]
  apply image_realizationMap_ofPred_support f
    (f.realizationMap_surjective g hfg)
    (P := (· = c.val.val)) (Q := (· = (cellEquiv f g hgf hfg n c).val.val))
  simp only [cellEquiv_face, Finset.image_inj (injective_of_comp_eq_id f g hgf), implies_true]

/-- A simplicial isomorphism carries a closed CW cell onto the closed cell of the image face. -/
theorem image_realizationMap_closedCell {n : ℕ} (c : RealizationCell K n) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    f.realizationMap '' RelCWComplex.closedCell n ((realizationCellEquiv K n).symm c) =
      RelCWComplex.closedCell n
        ((realizationCellEquiv L n).symm (cellEquiv f g hgf hfg n c)) := by
  rw [closedCell_realizationCellEquiv_symm, closedCell_realizationCellEquiv_symm]
  apply image_realizationMap_ofPred_support f
    (f.realizationMap_surjective g hfg)
    (P := (· ⊆ c.val.val)) (Q := (· ⊆ (cellEquiv f g hgf hfg n c).val.val))
  simp only [cellEquiv_face, Finset.image_subset_image_iff (injective_of_comp_eq_id f g hgf),
    implies_true]

/-- A simplicial isomorphism carries a cell frontier onto the frontier of its image cell. -/
theorem image_realizationMap_cellFrontier {n : ℕ} (c : RealizationCell K n) :
    letI := realizationCWComplex K
    letI := realizationCWComplex L
    f.realizationMap '' RelCWComplex.cellFrontier n ((realizationCellEquiv K n).symm c) =
      RelCWComplex.cellFrontier n
        ((realizationCellEquiv L n).symm (cellEquiv f g hgf hfg n c)) := by
  rw [cellFrontier_realizationCellEquiv_symm, cellFrontier_realizationCellEquiv_symm]
  apply image_realizationMap_ofPred_support f
    (f.realizationMap_surjective g hfg)
    (P := (· ⊂ c.val.val)) (Q := (· ⊂ (cellEquiv f g hgf hfg n c).val.val))
  simp only [cellEquiv_face, Finset.image_ssubset_image (injective_of_comp_eq_id f g hgf),
    implies_true]

end Realization

end TauCeti.PreAbstractSimplicialComplex.SimplicialMap
