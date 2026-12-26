/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Orientation.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Equiv

import Mathlib.Combinatorics.SimpleGraph.Init
import Mathlib.Tactic.TypeStar
import TauCeti.GroupTheory.Perm.Basic

/-!
# Transport of coherent triangle orientations

Mutually inverse simplicial maps carry each triangle to its image using
`TauCeti.PreAbstractSimplicialComplex.SimplicialMap.cellEquiv`. Conjugating the successors by
the induced bijections of vertex subtypes gives the equivalence
`AbstractSimplicialComplex.CoherentOrientation.equivOfSimplicialMaps`.
-/

public section

open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (cellEquiv cellEquiv_face injective_of_comp_eq_id)

namespace AbstractSimplicialComplex.CoherentOrientation

variable {α β : Type*} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}
variable [DecidableEq α] [DecidableEq β]
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (hgf : g.comp f = SimplicialMap.id K.toPreAbstractSimplicialComplex)
  (hfg : f.comp g = SimplicialMap.id L.toPreAbstractSimplicialComplex)

private def vertexEquiv : α ≃ β where
  toFun := f
  invFun := g
  left_inv x := by simpa using DFunLike.congr_fun hgf x
  right_inv x := by simpa using DFunLike.congr_fun hfg x

private theorem mem_triangleEquiv (c : RealizationCell K 2) (x : α) :
    vertexEquiv f g hgf hfg x ∈ (cellEquiv f g hgf hfg 2 c).val.val ↔ x ∈ c.val.val := by
  change f x ∈ (↑(cellEquiv f g hgf hfg 2 c).val.val : Set β) ↔ x ∈ (↑c.val.val : Set α)
  rw [cellEquiv_face, Finset.coe_image, (injective_of_comp_eq_id f g hgf).mem_set_image]

private def triangleVertexEquiv (c : RealizationCell K 2) :
    ↥c.val.val ≃ ↥(cellEquiv f g hgf hfg 2 c).val.val :=
  (vertexEquiv f g hgf hfg).subtypeEquiv fun x ↦ (mem_triangleEquiv f g hgf hfg c x).symm

private def successorEquiv :
    ((c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) ≃
      ((c : RealizationCell L 2) → Equiv.Perm ↥c.val.val) :=
  (cellEquiv f g hgf hfg 2).piCongr fun c ↦ (triangleVertexEquiv f g hgf hfg c).permCongr

private theorem successorEquiv_apply
    (succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) (c : RealizationCell K 2) :
    successorEquiv f g hgf hfg succ (cellEquiv f g hgf hfg 2 c) =
      (triangleVertexEquiv f g hgf hfg c).permCongr (succ c) :=
  Equiv.piCongr_apply_apply _ _ _ _

private theorem successorEquiv_apply_eq_iff
    (succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) (c : RealizationCell K 2)
    {x y : α} (hx : x ∈ c.val.val) (hy : y ∈ c.val.val)
    (hx' : vertexEquiv f g hgf hfg x ∈ (cellEquiv f g hgf hfg 2 c).val.val)
    (hy' : vertexEquiv f g hgf hfg y ∈ (cellEquiv f g hgf hfg 2 c).val.val) :
    successorEquiv f g hgf hfg succ (cellEquiv f g hgf hfg 2 c)
      ⟨vertexEquiv f g hgf hfg x, hx'⟩ = ⟨vertexEquiv f g hgf hfg y, hy'⟩ ↔
      succ c ⟨x, hx⟩ = ⟨y, hy⟩ := by
  rw [successorEquiv_apply]
  change (triangleVertexEquiv f g hgf hfg c).permCongr (succ c)
    ((triangleVertexEquiv f g hgf hfg c) ⟨x, hx⟩) =
      (triangleVertexEquiv f g hgf hfg c) ⟨y, hy⟩ ↔ _
  simp

private theorem isCoherentOrientation_successorEquiv_iff
    (succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) :
    IsCoherentOrientation succ ↔ IsCoherentOrientation (successorEquiv f g hgf hfg succ) := by
  constructor
  · intro h
    constructor
    · intro d
      obtain ⟨c, rfl⟩ := (cellEquiv f g hgf hfg 2).surjective d
      rw [successorEquiv_apply]
      simpa using (h.isCycleOn c).permCongr (triangleVertexEquiv f g hgf hfg c)
    · intro c d hcd x y hxy hx hy
      obtain ⟨c, rfl⟩ := (cellEquiv f g hgf hfg 2).surjective c
      obtain ⟨d, rfl⟩ := (cellEquiv f g hgf hfg 2).surjective d
      obtain ⟨x, rfl⟩ := (vertexEquiv f g hgf hfg).surjective x
      obtain ⟨y, rfl⟩ := (vertexEquiv f g hgf hfg).surjective y
      have hxc := (mem_triangleEquiv f g hgf hfg c x).mp hx.1
      have hxd := (mem_triangleEquiv f g hgf hfg d x).mp hx.2
      have hyc := (mem_triangleEquiv f g hgf hfg c y).mp hy.1
      have hyd := (mem_triangleEquiv f g hgf hfg d y).mp hy.2
      rw [successorEquiv_apply_eq_iff f g hgf hfg succ c hxc hyc hx.1 hy.1,
        successorEquiv_apply_eq_iff f g hgf hfg succ d hyd hxd hy.2 hx.2]
      exact h.opposite (ne_of_apply_ne (cellEquiv f g hgf hfg 2) hcd)
        (ne_of_apply_ne (vertexEquiv f g hgf hfg) hxy) ⟨hxc, hxd⟩ ⟨hyc, hyd⟩
  · intro h
    constructor
    · intro c
      have hc := h.isCycleOn (cellEquiv f g hgf hfg 2 c)
      rw [successorEquiv_apply] at hc
      simpa only [Set.image_univ, Equiv.range_eq_univ, ← Equiv.permCongr_symm,
        Equiv.symm_apply_apply] using hc.permCongr (triangleVertexEquiv f g hgf hfg c).symm
    · intro c d hcd x y hxy hx hy
      have hx' := And.intro ((mem_triangleEquiv f g hgf hfg c x).mpr hx.1)
        ((mem_triangleEquiv f g hgf hfg d x).mpr hx.2)
      have hy' := And.intro ((mem_triangleEquiv f g hgf hfg c y).mpr hy.1)
        ((mem_triangleEquiv f g hgf hfg d y).mpr hy.2)
      have hop := h.opposite ((cellEquiv f g hgf hfg 2).injective.ne hcd)
        ((vertexEquiv f g hgf hfg).injective.ne hxy) hx' hy'
      rwa [successorEquiv_apply_eq_iff f g hgf hfg succ c hx.1 hy.1 hx'.1 hy'.1,
        successorEquiv_apply_eq_iff f g hgf hfg succ d hy.2 hx.2 hy'.2 hx'.2] at hop

/-- Mutually inverse simplicial maps induce an equivalence of coherent orientations by carrying
each triangle to its image and conjugating its successor permutation by the vertex bijection. -/
def equivOfSimplicialMaps : CoherentOrientation K ≃ CoherentOrientation L :=
  (successorEquiv f g hgf hfg).subtypeEquiv (isCoherentOrientation_successorEquiv_iff f g hgf hfg)

/-- In the transported orientation, the successor of an image vertex is the image of the
original successor. -/
@[simp]
theorem equivOfSimplicialMaps_apply_val (o : CoherentOrientation K) (c : RealizationCell K 2)
    (x : ↥c.val.val) :
    ((equivOfSimplicialMaps f g hgf hfg o).val (cellEquiv f g hgf hfg 2 c)
      ⟨f x, by simpa only [cellEquiv_face] using
        Finset.mem_image_of_mem f x.property⟩).val = f (o.val c x) := by
  change (successorEquiv f g hgf hfg o.val (cellEquiv f g hgf hfg 2 c)
    (triangleVertexEquiv f g hgf hfg c x)).val = _
  rw [successorEquiv_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply]
  rfl

end AbstractSimplicialComplex.CoherentOrientation
