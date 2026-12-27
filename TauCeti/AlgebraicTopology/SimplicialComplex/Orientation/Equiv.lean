/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialComplex.Orientation.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.Equiv

import Mathlib.Tactic.TypeStar
import TauCeti.GroupTheory.Perm.Basic

/-!
# Transport of coherent triangle orientations

Mutually inverse simplicial maps carry each triangle to its image using
`TauCeti.PreAbstractSimplicialComplex.SimplicialMap.cellEquiv`. Conjugating the successors by
`TauCeti.PreAbstractSimplicialComplex.SimplicialMap.cellVertexEquiv` gives the equivalence
`AbstractSimplicialComplex.CoherentOrientation.equivOfSimplicialMaps`. This transport commutes
with reversal and respects identity, composition, and inversion of simplicial maps.
-/

public section

open AbstractSimplicialComplex
open PreAbstractSimplicialComplex (SimplicialMap)
open TauCeti.PreAbstractSimplicialComplex.SimplicialMap
  (cellEquiv cellEquiv_face cellVertexEquiv cellVertexEquiv_apply
    cellVertexEquiv_apply_val injective_of_comp_eq_id mem_cellEquiv_face vertexEquiv
    vertexEquiv_apply)

namespace AbstractSimplicialComplex.CoherentOrientation

variable {α β : Type*} {K : AbstractSimplicialComplex α} {L : AbstractSimplicialComplex β}

private theorem successor_eq_of_permCongr {V : Type*} {o o' : CoherentOrientation K}
    {c d : RealizationCell K 2} {e : V ≃ ↥c.val.val} {e' : V ≃ ↥d.val.val} {p : Equiv.Perm V}
    (he : ∀ x, (e x).val = (e' x).val)
    (ho : o.val c = e.permCongr p) (ho' : o'.val d = e'.permCongr p) :
    o.val c = o'.val c := by
  have hcd : c = d := by
    apply RealizationCell.ext
    apply Finset.coe_injective
    have hval : (Subtype.val ∘ e : V → α) = Subtype.val ∘ e' := funext he
    simpa only [EquivLike.range_comp, Subtype.range_coe_subtype, Finset.setOfPred_mem] using
      congrArg Set.range hval
  subst d
  have he' : e = e' := Equiv.ext fun x ↦ Subtype.ext (he x)
  rw [ho, ho', he']

variable [DecidableEq α] [DecidableEq β]
  (f : SimplicialMap K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
  (g : SimplicialMap L.toPreAbstractSimplicialComplex K.toPreAbstractSimplicialComplex)
  (hgf : g.comp f = SimplicialMap.id K.toPreAbstractSimplicialComplex)
  (hfg : f.comp g = SimplicialMap.id L.toPreAbstractSimplicialComplex)

private def successorEquiv :
    ((c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) ≃
      ((c : RealizationCell L 2) → Equiv.Perm ↥c.val.val) :=
  (cellEquiv f g hgf hfg 2).piCongr fun c ↦ (cellVertexEquiv f g hgf hfg c).permCongr

private theorem successorEquiv_apply
    (succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) (c : RealizationCell K 2) :
    successorEquiv f g hgf hfg succ (cellEquiv f g hgf hfg 2 c) =
      (cellVertexEquiv f g hgf hfg c).permCongr (succ c) :=
  Equiv.piCongr_apply_apply _ _ _ _

private theorem successorEquiv_apply_eq_iff
    (succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) (c : RealizationCell K 2)
    {x y : α} (hx : x ∈ c.val.val) (hy : y ∈ c.val.val)
    (hx' : f x ∈ (cellEquiv f g hgf hfg 2 c).val.val)
    (hy' : f y ∈ (cellEquiv f g hgf hfg 2 c).val.val) :
    successorEquiv f g hgf hfg succ (cellEquiv f g hgf hfg 2 c)
      ⟨f x, hx'⟩ = ⟨f y, hy'⟩ ↔ succ c ⟨x, hx⟩ = ⟨y, hy⟩ := by
  rw [successorEquiv_apply, ← cellVertexEquiv_apply f g hgf hfg c ⟨x, hx⟩,
    ← cellVertexEquiv_apply f g hgf hfg c ⟨y, hy⟩, Equiv.permCongr_apply,
    Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq]

private theorem isCoherentOrientation_successorEquiv_iff
    (succ : (c : RealizationCell K 2) → Equiv.Perm ↥c.val.val) :
    IsCoherentOrientation succ ↔ IsCoherentOrientation (successorEquiv f g hgf hfg succ) := by
  constructor
  · intro h
    constructor
    · intro d
      obtain ⟨c, rfl⟩ := (cellEquiv f g hgf hfg 2).surjective d
      rw [successorEquiv_apply]
      simpa using (h.isCycleOn c).permCongr (cellVertexEquiv f g hgf hfg c)
    · intro c d hcd x y hxy hx hy
      obtain ⟨c, rfl⟩ := (cellEquiv f g hgf hfg 2).surjective c
      obtain ⟨d, rfl⟩ := (cellEquiv f g hgf hfg 2).surjective d
      have hf := (vertexEquiv f g hgf hfg).surjective
      simp only [Function.Surjective, vertexEquiv_apply] at hf
      obtain ⟨x, rfl⟩ := hf x
      obtain ⟨y, rfl⟩ := hf y
      have hxc := (mem_cellEquiv_face f g hgf hfg c x).mp hx.1
      have hxd := (mem_cellEquiv_face f g hgf hfg d x).mp hx.2
      have hyc := (mem_cellEquiv_face f g hgf hfg c y).mp hy.1
      have hyd := (mem_cellEquiv_face f g hgf hfg d y).mp hy.2
      rw [successorEquiv_apply_eq_iff f g hgf hfg succ c hxc hyc hx.1 hy.1,
        successorEquiv_apply_eq_iff f g hgf hfg succ d hyd hxd hy.2 hx.2]
      exact h.opposite (ne_of_apply_ne (cellEquiv f g hgf hfg 2) hcd)
        (ne_of_apply_ne f hxy) ⟨hxc, hxd⟩ ⟨hyc, hyd⟩
  · intro h
    constructor
    · intro c
      have hc := h.isCycleOn (cellEquiv f g hgf hfg 2 c)
      rw [successorEquiv_apply] at hc
      simpa only [Set.image_univ, Equiv.range_eq_univ, ← Equiv.permCongr_symm,
        Equiv.symm_apply_apply] using hc.permCongr (cellVertexEquiv f g hgf hfg c).symm
    · intro c d hcd x y hxy hx hy
      have hx' := And.intro ((mem_cellEquiv_face f g hgf hfg c x).mpr hx.1)
        ((mem_cellEquiv_face f g hgf hfg d x).mpr hx.2)
      have hy' := And.intro ((mem_cellEquiv_face f g hgf hfg c y).mpr hy.1)
        ((mem_cellEquiv_face f g hgf hfg d y).mpr hy.2)
      have hop := h.opposite ((cellEquiv f g hgf hfg 2).injective.ne hcd)
        ((injective_of_comp_eq_id f g hgf).ne hxy) hx' hy'
      rwa [successorEquiv_apply_eq_iff f g hgf hfg succ c hx.1 hy.1 hx'.1 hy'.1,
        successorEquiv_apply_eq_iff f g hgf hfg succ d hy.2 hx.2 hy'.2 hx'.2] at hop

/-- Mutually inverse simplicial maps induce an equivalence of coherent orientations by carrying
each triangle to its image and conjugating its successor permutation by the vertex bijection. -/
def equivOfSimplicialMaps : CoherentOrientation K ≃ CoherentOrientation L :=
  (successorEquiv f g hgf hfg).subtypeEquiv (isCoherentOrientation_successorEquiv_iff f g hgf hfg)

/-- Transport conjugates the successor permutation of each triangle by its vertex equivalence. -/
theorem equivOfSimplicialMaps_apply (o : CoherentOrientation K) (c : RealizationCell K 2) :
    (equivOfSimplicialMaps f g hgf hfg o).val (cellEquiv f g hgf hfg 2 c) =
      (cellVertexEquiv f g hgf hfg c).permCongr (o.val c) :=
  successorEquiv_apply f g hgf hfg o.val c

/-- In the transported orientation, the successor of an image vertex is the image of the
original successor. -/
@[simp]
theorem equivOfSimplicialMaps_apply_val (o : CoherentOrientation K) (c : RealizationCell K 2)
    (x : ↥c.val.val) :
    ((equivOfSimplicialMaps f g hgf hfg o).val (cellEquiv f g hgf hfg 2 c)
      ⟨f x, by simpa only [cellEquiv_face] using
        Finset.mem_image_of_mem f x.property⟩).val = f (o.val c x) := by
  rw [equivOfSimplicialMaps_apply, ← cellVertexEquiv_apply f g hgf hfg c x,
    Equiv.permCongr_apply, Equiv.symm_apply_apply, cellVertexEquiv_apply_val]

/-- Transport commutes with reversing all triangle orientations. -/
@[simp]
theorem equivOfSimplicialMaps_reverse (o : CoherentOrientation K) :
    equivOfSimplicialMaps f g hgf hfg o.reverse =
      (equivOfSimplicialMaps f g hgf hfg o).reverse := by
  apply Subtype.ext
  funext d
  obtain ⟨c, rfl⟩ := (cellEquiv f g hgf hfg 2).surjective d
  rw [equivOfSimplicialMaps_apply, reverse_val, reverse_val, equivOfSimplicialMaps_apply]
  simpa only [Equiv.permCongrHom_coe] using
    map_inv (cellVertexEquiv f g hgf hfg c).permCongrHom (o.val c)

/-- The identity simplicial map acts as the identity on coherent orientations. -/
@[simp]
theorem equivOfSimplicialMaps_id :
    equivOfSimplicialMaps (SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (SimplicialMap.id K.toPreAbstractSimplicialComplex)
      (SimplicialMap.id_comp _) (SimplicialMap.id_comp _) = Equiv.refl (CoherentOrientation K) := by
  apply Equiv.ext
  intro o
  rw [Equiv.refl_apply]
  apply Subtype.ext
  funext d
  obtain ⟨c, rfl⟩ := (cellEquiv (SimplicialMap.id K.toPreAbstractSimplicialComplex)
    (SimplicialMap.id K.toPreAbstractSimplicialComplex)
    (SimplicialMap.id_comp _) (SimplicialMap.id_comp _) 2).surjective d
  refine successor_eq_of_permCongr (e' := Equiv.refl _) ?_
    (equivOfSimplicialMaps_apply _ _ _ _ o c) ?_
  · intro x
    simp only [cellVertexEquiv_apply_val, SimplicialMap.id_apply, Equiv.refl_apply]
  · simp only [Equiv.permCongr, Equiv.equivCongr_refl, Equiv.refl_apply]

/-- Transport along a composite is the composite of the two orientation transports. -/
theorem equivOfSimplicialMaps_comp {γ : Type*} [DecidableEq γ]
    {M : AbstractSimplicialComplex γ}
    (f' : SimplicialMap L.toPreAbstractSimplicialComplex M.toPreAbstractSimplicialComplex)
    (g' : SimplicialMap M.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hgf' : g'.comp f' = SimplicialMap.id L.toPreAbstractSimplicialComplex)
    (hfg' : f'.comp g' = SimplicialMap.id M.toPreAbstractSimplicialComplex) :
    equivOfSimplicialMaps (f'.comp f) (g.comp g')
      (by rw [SimplicialMap.comp_assoc, ← SimplicialMap.comp_assoc g' f' f, hgf',
        SimplicialMap.id_comp, hgf])
      (by rw [SimplicialMap.comp_assoc, ← SimplicialMap.comp_assoc f g g', hfg,
        SimplicialMap.id_comp, hfg']) =
      (equivOfSimplicialMaps f g hgf hfg).trans (equivOfSimplicialMaps f' g' hgf' hfg') := by
  apply Equiv.ext
  intro o
  rw [Equiv.trans_apply]
  apply Subtype.ext
  funext d
  obtain ⟨c, rfl⟩ := ((cellEquiv f g hgf hfg 2).trans (cellEquiv f' g' hgf' hfg' 2)).surjective d
  simp only [Equiv.trans_apply]
  symm
  refine successor_eq_of_permCongr
    (e := (cellVertexEquiv f g hgf hfg c).trans
      (cellVertexEquiv f' g' hgf' hfg' (cellEquiv f g hgf hfg 2 c))) ?_ ?_
    (equivOfSimplicialMaps_apply (f'.comp f) (g.comp g') _ _ o c)
  · intro x
    simp only [Equiv.trans_apply, cellVertexEquiv_apply_val, SimplicialMap.comp_apply]
  · rw [equivOfSimplicialMaps_apply, equivOfSimplicialMaps_apply]
    simp only [← Equiv.permCongrHom_coe, ← MulEquiv.trans_apply, Equiv.permCongrHom_trans]

/-- The inverse orientation transport is induced by the inverse simplicial map. -/
theorem equivOfSimplicialMaps_symm :
    (equivOfSimplicialMaps f g hgf hfg).symm = equivOfSimplicialMaps g f hfg hgf := by
  have h := equivOfSimplicialMaps_comp f g hgf hfg g f hfg hgf
  simp only [hgf, equivOfSimplicialMaps_id] at h
  simpa only [Equiv.trans_refl] using
    ((Equiv.trans_cancel_left _ _ _).mp h.symm).symm

end AbstractSimplicialComplex.CoherentOrientation
