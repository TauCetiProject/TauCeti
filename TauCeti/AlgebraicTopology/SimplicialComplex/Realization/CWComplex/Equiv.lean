/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Basic

import Mathlib.Tactic.TypeStar

/-!
# Simplicial isomorphisms permute CW cells

Mutually inverse simplicial maps induce dimension-preserving equivalences of the cells of
weak realizations and bijections of the vertices of corresponding cells. Their realization
homeomorphisms carry open cells, closed cells, and cell frontiers onto the corresponding cells.
The chosen vertex orders parametrize the cells, while their underlying subsets and vertex
bijections are independent of these orders.

The equivalences respect identities, inverses, and composition, so a simplicial group action
can act on the cells as well as on the realization. This is the cell-permutation input for
constructing CW structures on orbit spaces of simplicial actions.

## Main declarations

* `vertexEquiv` is the equivalence of ambient vertex types.
* `cellEquiv` is the equivalence of cells in a fixed dimension.
* `cellVertexEquiv` is the equivalence of the vertex subtypes of corresponding cells.

## References

* A. Hatcher, *Algebraic Topology*, Chapter 0 (simplicial CW structures).
* C. P. Rourke, B. J. Sanderson, *Introduction to Piecewise-Linear Topology*, Chapter 2.
-/

public noncomputable section

open AbstractSimplicialComplex Set Topology
open _root_.PreAbstractSimplicialComplex
open _root_.PreAbstractSimplicialComplex.SimplicialMap

namespace TauCeti.PreAbstractSimplicialComplex.SimplicialMap

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]

section Vertices

variable {K : _root_.PreAbstractSimplicialComplex α} {L : _root_.PreAbstractSimplicialComplex β}
  (f : _root_.PreAbstractSimplicialComplex.SimplicialMap K L)
  (g : _root_.PreAbstractSimplicialComplex.SimplicialMap L K)
  (hgf : g.comp f = SimplicialMap.id K) (hfg : f.comp g = SimplicialMap.id L)

/-- Mutually inverse simplicial maps give an equivalence of the ambient vertex types. -/
def vertexEquiv : α ≃ β where
  toFun := f
  invFun := g
  left_inv x := by simpa using DFunLike.congr_fun hgf x
  right_inv x := by simpa using DFunLike.congr_fun hfg x

/-- The forward vertex equivalence evaluates to the forward simplicial map. -/
@[simp]
theorem vertexEquiv_apply (x : α) : vertexEquiv f g hgf hfg x = f x :=
  (rfl)

/-- The inverse vertex equivalence evaluates to the inverse simplicial map. -/
@[simp]
theorem vertexEquiv_symm_apply (x : β) : (vertexEquiv f g hgf hfg).symm x = g x :=
  (rfl)

end Vertices

variable {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
  {M : AbstractSimplicialComplex γ}
  (f : _root_.PreAbstractSimplicialComplex.SimplicialMap
    K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (g : _root_.PreAbstractSimplicialComplex.SimplicialMap
    L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (hgf : g.comp f = SimplicialMap.id K.toPreAbstractSimplicialComplex)
  (hfg : f.comp g = SimplicialMap.id L.toPreAbstractSimplicialComplex)

/-- Inverse simplicial maps give a dimension-preserving equivalence of simplicial CW cells.
The equivalence takes the image of the underlying face and does not use a vertex order. -/
def cellEquiv (n : ℕ) : RealizationCell K n ≃ RealizationCell L n := by
  have hf := injective_of_comp_eq_id f g hgf
  have hg := injective_of_comp_eq_id g f hfg
  exact
    { toFun := fun c => ⟨faceOrderHom f c.val, by
        rw [coe_faceOrderHom_apply, Finset.card_image_of_injective _ hf, c.property]⟩
      invFun := fun c => ⟨faceOrderHom g c.val, by
        rw [coe_faceOrderHom_apply, Finset.card_image_of_injective _ hg, c.property]⟩
      left_inv := fun c => Subtype.ext (congrArg (fun m => m c.val)
        ((faceOrderHom_comp g f).symm.trans (by rw [hgf, faceOrderHom_id])))
      right_inv := fun c => Subtype.ext (congrArg (fun m => m c.val)
        ((faceOrderHom_comp f g).symm.trans (by rw [hfg, faceOrderHom_id]))) }

/-- The face of the image cell is the image of its vertices. -/
@[simp]
theorem cellEquiv_face {n : ℕ} (c : RealizationCell K n) :
    (cellEquiv f g hgf hfg n c).val.val = c.val.val.image f :=
  coe_faceOrderHom_apply f c.val

/-- An image vertex belongs to the image cell exactly when its preimage belongs to the cell. -/
theorem mem_cellEquiv_face {n : ℕ} (c : RealizationCell K n) (x : α) :
    f x ∈ (cellEquiv f g hgf hfg n c).val.val ↔ x ∈ c.val.val := by
  rw [cellEquiv_face, (injective_of_comp_eq_id f g hgf).mem_finset_image]

/-- The ambient vertex equivalence restricts to the vertices of a cell and its image. -/
def cellVertexEquiv {n : ℕ} (c : RealizationCell K n) :
    ↥c.val.val ≃ ↥(cellEquiv f g hgf hfg n c).val.val :=
  (vertexEquiv f g hgf hfg).subtypeEquiv fun x ↦ by
    rw [vertexEquiv_apply, mem_cellEquiv_face]

/-- Evaluation of the cell vertex equivalence on a vertex of the original cell. -/
theorem cellVertexEquiv_apply {n : ℕ} (c : RealizationCell K n) (x : ↥c.val.val) :
    cellVertexEquiv f g hgf hfg c x = ⟨f x, (mem_cellEquiv_face f g hgf hfg c x).2 x.property⟩ :=
  (rfl)

/-- The underlying value of an image cell vertex is its image under the simplicial map. -/
@[simp]
theorem cellVertexEquiv_apply_val {n : ℕ} (c : RealizationCell K n) (x : ↥c.val.val) :
    (cellVertexEquiv f g hgf hfg c x).val = f x :=
  (rfl)

/-- The underlying value of an inverse image cell vertex is its image under the inverse map. -/
@[simp]
theorem cellVertexEquiv_symm_apply_val {n : ℕ} (c : RealizationCell K n)
    (x : ↥(cellEquiv f g hgf hfg n c).val.val) :
    ((cellVertexEquiv f g hgf hfg c).symm x).val = g x :=
  (rfl)

/-- The inverse cell equivalence is obtained by exchanging the two simplicial maps. -/
theorem cellEquiv_symm (n : ℕ) :
    (cellEquiv f g hgf hfg n).symm = cellEquiv g f hfg hgf n :=
  -- This definitional inverse is intentional: `cellEquiv` uses `faceOrderHom f` and
  -- `faceOrderHom g` symmetrically, so exchanging the maps swaps `toFun` and `invFun`
  -- exactly as `Equiv.symm` does; proof irrelevance identifies the remaining proof fields.
  (rfl)

/-- The face of an inverse image cell is the image under the inverse vertex map. -/
@[simp]
theorem cellEquiv_symm_face {n : ℕ} (c : RealizationCell L n) :
    ((cellEquiv f g hgf hfg n).symm c).val.val = c.val.val.image g := by
  rw [cellEquiv_symm, cellEquiv_face]

/-- The identity simplicial map fixes every cell. -/
@[simp]
theorem cellEquiv_id (n : ℕ) :
    cellEquiv (SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (id_comp _) (id_comp _) n = Equiv.refl (RealizationCell K n) := by
  apply Equiv.ext
  intro c
  apply Subtype.ext
  apply Subtype.ext
  simp

/-- Cell equivalences compose in the same order as the simplicial maps. -/
theorem cellEquiv_comp
    (f' : _root_.PreAbstractSimplicialComplex.SimplicialMap
      L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (g' : _root_.PreAbstractSimplicialComplex.SimplicialMap
      M.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hgf' : g'.comp f' = SimplicialMap.id L.toPreAbstractSimplicialComplex)
    (hfg' : f'.comp g' = SimplicialMap.id M.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    cellEquiv (f'.comp f) (g.comp g')
      (by rw [comp_assoc, ← comp_assoc g' f' f, hgf', id_comp, hgf])
      (by rw [comp_assoc, ← comp_assoc f g g', hfg, id_comp, hfg']) n =
      (cellEquiv f g hgf hfg n).trans (cellEquiv f' g' hgf' hfg' n) := by
  apply Equiv.ext
  intro c
  apply Subtype.ext
  apply Subtype.ext
  simp only [Equiv.trans_apply, cellEquiv_face, coe_comp, Finset.image_comp]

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
