/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Basic
public import TauCeti.Analysis.Convex.Polyhedron.Rational.Face
public import TauCeti.Geometry.Convex.PolyhedralComplex.Basic
public import TauCeti.LinearAlgebra.Alternating.Conormal.Wedge
import TauCeti.Analysis.Convex.Polyhedron.Facet

/-!
# Signed boundary facets of polyhedral cells

A nonempty exposed facet of an oriented cell carries a canonical conormal orientation.
Contracting it by an outward tangent vector gives the negative of the parent orientation.
Equivalently, append the outward covector to the parent's conormal frame and multiply by
`(-1)^(k+1)` in codimension `k`. Different exposing functionals give the same facet
orientation. Equally oriented cells on opposite sides of a shared facet give it opposite
signs.

The finite signed facet sum is the generator formula for polyhedral coboundary.
It extends linearly to finite presentations of cochains and includes unbounded cells
and cells with lineality.

## Attribution

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Facet.lean`,
`Mei/Geometry/Convex/PolyhedralCochain/Coboundary.lean`,
`Mei/Geometry/Convex/PolyhedralCochain/Sweep/Boundary.lean` and
`Mei/Analysis/Convex/Exposed/Orientation.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
The complex membership and presentation support lemmas are adapted from
`Mei/Geometry/Convex/PolyhedralCochain/Stokes/Facet.lean` and
`Mei/Geometry/Convex/PolyhedralCochain/Stokes/Joint.lean` at the same commit.
Original author: Codex. Original copyright: Mei contributors.
-/

public section

open Module Set

noncomputable section

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}

private theorem carrier_not_subset_of_finrank_vectorSpan_lt (σ : OrientedCell h k) {F : Set V}
    (hd : finrank ℝ (vectorSpan ℝ F) < finrank ℝ (vectorSpan ℝ σ.carrier)) :
    ¬ σ.carrier ⊆ F := by
  have := h.finiteDimensional
  exact fun hsub => hd.not_ge (Submodule.finrank_mono (vectorSpan_mono ℝ hsub))

/-- A set of smaller affine dimension misses a point of the cell. The displacement
from such a point to a point of any nonempty subset of the cell lies in its direction. -/
theorem exists_outward (σ : OrientedCell h k) {F G : Set V}
    (hG : G ⊆ σ.carrier) (hne : G.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) < finrank ℝ (vectorSpan ℝ σ.carrier)) :
    ∃ x ∈ σ.carrier, ∃ y ∈ G, x ∉ F ∧ y - x ∈ (affineSpan ℝ σ.carrier).direction := by
  obtain ⟨x, hx, hxF⟩ := Set.not_subset.mp (σ.carrier_not_subset_of_finrank_vectorSpan_lt hd)
  obtain ⟨y, hy⟩ := hne
  exact ⟨x, hx, y, hy, hxF, AffineSubspace.vsub_mem_direction
    (subset_affineSpan ℝ _ (hG hy)) (subset_affineSpan ℝ _ hx)⟩

/-- Give a nonempty exposed facet its signed boundary orientation. The outward
covector precedes the parent's conormal form, and the resulting wedge is negated. -/
def boundaryFacet (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)) :
    OrientedCell h (k + 1) := by
  let l := (hF hne).choose
  have hl : F = l.toExposed σ.carrier := (hF hne).choose_spec
  refine
    { carrier := F
      rational := hF.isExtreme.isRationalNormalPolyhedron σ.rational (hF.convex σ.rational.convex)
      nonempty := hne
      finrank_direction_add := ?_
      orientation := -σ.orientation.wedgeCovector σ.isConormal l.toLinearMap
        (l.exists_apply_ne_zero_of_eq_toExposed hl hne
          (σ.carrier_not_subset_of_finrank_vectorSpan_lt (by omega)))
      isConormal := Module.Ray.isConormal_neg_iff.mpr (σ.orientation.isConormal_wedgeCovector
        σ.isConormal _ _ (AffineSubspace.direction_le (affineSpan_mono ℝ hF.subset))
        (l.direction_affineSpan_le_ker_of_eq_toExposed hl)) }
  rw [direction_affineSpan]
  have := σ.finrank_vectorSpan_add
  omega

/-- The oriented boundary facet has the prescribed support. -/
@[simp]
theorem boundaryFacet_carrier (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)) :
    (σ.boundaryFacet hF hne hd).carrier = F := (rfl)

/-- Any exposing functional computes the signed boundary orientation. -/
theorem boundaryFacet_orientation (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (l : V →L[ℝ] ℝ) (hl : F = l.toExposed σ.carrier) :
    (σ.boundaryFacet hF hne hd).orientation =
      -σ.orientation.wedgeCovector σ.isConormal l.toLinearMap (by
        exact l.exists_apply_ne_zero_of_eq_toExposed hl hne
          (σ.carrier_not_subset_of_finrank_vectorSpan_lt (by omega))) := by
  let m := (hF hne).choose
  have hm : F = m.toExposed σ.carrier := (hF hne).choose_spec
  obtain ⟨x, hx, y, hy, hxF, hv⟩ := σ.exists_outward (F := F) hF.subset hne (by omega)
  have hlpos := l.apply_sub_pos_of_notMem_toExposed hx (hl ▸ hxF) (hl ▸ hy)
  have hmpos := m.apply_sub_pos_of_notMem_toExposed hx (hm ▸ hxF) (hm ▸ hy)
  have hdim := (σ.boundaryFacet hF hne hd).finrank_quotient_direction
  rw [boundaryFacet_carrier] at hdim
  have hle := AffineSubspace.direction_le (affineSpan_mono ℝ hF.subset)
  have hlker := l.direction_affineSpan_le_ker_of_eq_toExposed hl
  have hmker := m.direction_affineSpan_le_ker_of_eq_toExposed hm
  have hvF := l.notMem_direction_affineSpan_of_eq_toExposed hl hlpos.ne'
  refine congrArg Neg.neg ((Module.Ray.contract_eq_contract_iff _ _
    (σ.orientation.isConormal_wedgeCovector σ.isConormal m.toLinearMap _ hle hmker)
    (σ.orientation.isConormal_wedgeCovector σ.isConormal l.toLinearMap
      ⟨y - x, hv, hlpos.ne'⟩ hle hlker)
    hdim (y - x) hvF).mp ?_)
  rw [Module.Ray.contract_wedgeCovector _ _ _ _ hle hmker _ hv hmpos,
    Module.Ray.contract_wedgeCovector _ _ _ _ hle hlker _ hv hlpos]

/-- Contracting a facet's boundary orientation by an outward tangent vector
gives the negative of the parent orientation. -/
theorem contract_boundaryFacet (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    {l : V →L[ℝ] ℝ} (hl : F = l.toExposed σ.carrier)
    {v : V} (hv : v ∈ (affineSpan ℝ σ.carrier).direction) (hpos : 0 < l v) :
    (σ.boundaryFacet hF hne hd).orientation.contract (σ.boundaryFacet hF hne hd).isConormal
      (σ.boundaryFacet hF hne hd).finrank_quotient_direction v (by
        rw [boundaryFacet_carrier]
        exact l.notMem_direction_affineSpan_of_eq_toExposed hl hpos.ne') =
      -σ.orientation := by
  let τ := σ.boundaryFacet hF hne hd
  have hlne : ∃ n ∈ (affineSpan ℝ σ.carrier).direction, l n ≠ 0 := ⟨v, hv, hpos.ne'⟩
  have hdim := τ.finrank_quotient_direction
  have hτ : τ.carrier = F := σ.boundaryFacet_carrier hF hne hd
  rw [hτ] at hdim
  have hle := AffineSubspace.direction_le (affineSpan_mono ℝ hF.subset)
  have hlker := l.direction_affineSpan_le_ker_of_eq_toExposed hl
  have hw := σ.orientation.isConormal_wedgeCovector σ.isConormal l.toLinearMap hlne hle hlker
  have hneg := l.notMem_direction_affineSpan_of_eq_toExposed hl hpos.ne'
  calc
    _ = (-σ.orientation.wedgeCovector σ.isConormal l.toLinearMap hlne).contract
        (Module.Ray.isConormal_neg_iff.mpr hw) hdim v hneg :=
      Module.Ray.contract_congr _ _ τ.isConormal _ τ.finrank_quotient_direction _
        v (hτ.symm ▸ hneg) _
        (σ.boundaryFacet_orientation hF hne hd l hl)
    _ = -σ.orientation := by
      rw [Module.Ray.contract_neg _ hw]
      exact congrArg Neg.neg
        (Module.Ray.contract_wedgeCovector _ _ _ _ hle hlker hdim hv hpos)

/-- An outward displacement prepended to a frame evaluates the boundary orientation
with the negative of the parent's sign on that frame. -/
theorem evalSign_boundaryFacet_vecCons (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    {l : V →L[ℝ] ℝ} (hl : F = l.toExposed σ.carrier)
    {v : V} (hv : v ∈ (affineSpan ℝ σ.carrier).direction) (hpos : 0 < l v)
    (u : Fin k → V) :
    (σ.boundaryFacet hF hne hd).orientation.evalSign (Matrix.vecCons v u) =
      -σ.orientation.evalSign u := by
  simpa only [Ray.evalSign_contract, Ray.evalSign_neg] using
    congrArg (fun o => Ray.evalSign o u) (σ.contract_boundaryFacet hF hne hd hl hv hpos)

/-- An oriented facet has the signed boundary orientation if contracting by an
outward tangent vector gives the reversed orientation of the parent. -/
theorem eq_boundaryFacet_of_contract (σ : OrientedCell h k)
    (τ : OrientedCell h (k + 1)) (hF : IsExposed ℝ σ.carrier τ.carrier)
    (hd : finrank ℝ (vectorSpan ℝ τ.carrier) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    {l : V →L[ℝ] ℝ} (hl : τ.carrier = l.toExposed σ.carrier)
    {v : V} (hv : v ∈ (affineSpan ℝ σ.carrier).direction) (hpos : 0 < l v)
    (he : τ.orientation.contract τ.isConormal τ.finrank_quotient_direction v (by
      exact l.notMem_direction_affineSpan_of_eq_toExposed hl hpos.ne') = -σ.orientation) :
    τ = σ.boundaryFacet hF τ.nonempty hd := by
  let F := σ.boundaryFacet hF τ.nonempty hd
  have hc : F.carrier = τ.carrier := σ.boundaryFacet_carrier hF τ.nonempty hd
  have hnot := l.notMem_direction_affineSpan_of_eq_toExposed hl hpos.ne'
  have ho : F.orientation.IsConormal (affineSpan ℝ τ.carrier).direction := hc ▸ F.isConormal
  apply OrientedCell.ext hc.symm
  apply (Module.Ray.contract_eq_contract_iff _ _ τ.isConormal ho
    τ.finrank_quotient_direction v hnot).mp
  calc
    _ = -σ.orientation := he
    _ = F.orientation.contract F.isConormal F.finrank_quotient_direction v (by rwa [hc]) :=
      (σ.contract_boundaryFacet hF τ.nonempty hd hl hv hpos).symm
    _ = _ := Module.Ray.contract_congr _ _ _ _ _ _ _ _ _ rfl

/-- Reversing the parent orientation reverses its signed boundary facet. -/
@[simp]
theorem boundaryFacet_reverse (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)) :
    σ.reverse.boundaryFacet (by simpa only [reverse_carrier] using hF) hne
        (by rw [reverse_carrier]; exact hd) =
      (σ.boundaryFacet hF hne hd).reverse := by
  obtain ⟨l, hl⟩ : ∃ l : V →L[ℝ] ℝ, F = l.toExposed σ.carrier := hF hne
  have hlr : F = l.toExposed σ.reverse.carrier := by rwa [reverse_carrier]
  apply OrientedCell.ext
  · simp
  · have hlne := l.exists_apply_ne_zero_of_eq_toExposed hl hne
      (σ.carrier_not_subset_of_finrank_vectorSpan_lt (by omega))
    have hlnr : ∃ n ∈ (affineSpan ℝ σ.reverse.carrier).direction, l n ≠ 0 := by
      rwa [reverse_carrier]
    rw [reverse_orientation, boundaryFacet_orientation _ _ _ _ l hlr,
      boundaryFacet_orientation _ _ _ _ l hl]
    apply congrArg Neg.neg
    exact (Module.Ray.wedgeCovector_congr σ.reverse.orientation (-σ.orientation)
      σ.reverse.isConormal (Module.Ray.isConormal_neg_iff.mpr σ.isConormal) l.toLinearMap
      hlnr hlne σ.reverse_orientation).trans
      (Module.Ray.wedgeCovector_neg σ.orientation σ.isConormal l.toLinearMap hlne)

/-- Equally oriented parents give opposite signs to a common facet exposed by opposite
functionals. -/
theorem boundaryFacet_eq_reverse_of_toExposed (σ τ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hG : IsExposed ℝ τ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (ho : σ.orientation = τ.orientation)
    (l : V →L[ℝ] ℝ) (hl : F = l.toExposed σ.carrier) (hm : F = (-l).toExposed τ.carrier) :
    σ.boundaryFacet hF hne hd = (τ.boundaryFacet hG hne (by
      have := σ.finrank_vectorSpan_add
      have := τ.finrank_vectorSpan_add
      omega)).reverse := by
  generalize_proofs hd'
  apply OrientedCell.ext
  · simp
  · rw [reverse_orientation, σ.boundaryFacet_orientation hF hne hd l hl,
      τ.boundaryFacet_orientation hG hne hd' (-l) hm]
    have hlne := l.exists_apply_ne_zero_of_eq_toExposed hl hne
      (σ.carrier_not_subset_of_finrank_vectorSpan_lt (by omega))
    have hlne' : ∃ v ∈ (affineSpan ℝ τ.carrier).direction, l v ≠ 0 := by
      simpa only [neg_apply, neg_ne_zero] using
        (-l).exists_apply_ne_zero_of_eq_toExposed hm hne
          (τ.carrier_not_subset_of_finrank_vectorSpan_lt (by omega))
    simp only [ContinuousLinearMap.toLinearMap_neg]
    rw [Module.Ray.wedgeCovector_neg_right τ.orientation τ.isConormal l.toLinearMap hlne']
    apply congrArg Neg.neg
    exact (Module.Ray.wedgeCovector_congr σ.orientation τ.orientation
      σ.isConormal τ.isConormal l.toLinearMap hlne hlne' ho).trans
      (neg_neg (τ.orientation.wedgeCovector τ.isConormal l.toLinearMap hlne')).symm

/-- A facet contained in a facet of its equally oriented parent inherits that
facet's boundary orientation. -/
theorem boundaryFacet_orientation_eq_of_subset (σ τ : OrientedCell h k)
    (hτσ : τ.carrier ⊆ σ.carrier) (ho : τ.orientation = σ.orientation)
    {F G : Set V} (hF : IsExposed ℝ σ.carrier F) (hneF : F.Nonempty)
    (hdF : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (hG : IsExposed ℝ τ.carrier G) (hneG : G.Nonempty)
    (hdG : finrank ℝ (vectorSpan ℝ G) + 1 = finrank ℝ (vectorSpan ℝ τ.carrier))
    (hGF : G ⊆ F) :
    (τ.boundaryFacet hG hneG hdG).orientation = (σ.boundaryFacet hF hneF hdF).orientation := by
  have := h.finiteDimensional
  let f := σ.boundaryFacet hF hneF hdF
  let g := τ.boundaryFacet hG hneG hdG
  have hf : f.carrier = F := σ.boundaryFacet_carrier hF hneF hdF
  have hg : g.carrier = G := τ.boundaryFacet_carrier hG hneG hdG
  have hdir := g.direction_eq_of_subset f (by rwa [hg, hf])
  have hd : finrank ℝ (vectorSpan ℝ F) < finrank ℝ (vectorSpan ℝ τ.carrier) := by
    have := σ.finrank_vectorSpan_add
    have := τ.finrank_vectorSpan_add
    omega
  obtain ⟨x, hx, y, hy, hxF, hvτ⟩ := τ.exists_outward hG.subset hneG hd
  obtain ⟨l, hl⟩ : ∃ l : V →L[ℝ] ℝ, F = l.toExposed σ.carrier := hF hneF
  obtain ⟨m, hm⟩ : ∃ m : V →L[ℝ] ℝ, G = m.toExposed τ.carrier := hG hneG
  have hlpos := l.apply_sub_pos_of_notMem_toExposed (hτσ hx) (hl ▸ hxF) (hl ▸ hGF hy)
  have hmpos := m.apply_sub_pos_of_notMem_toExposed hx (hm ▸ (fun hyG => hxF (hGF hyG))) (hm ▸ hy)
  have hvσ := AffineSubspace.direction_le (affineSpan_mono ℝ hτσ) hvτ
  have hvf : y - x ∉ (affineSpan ℝ f.carrier).direction := by
    rw [hf]
    exact l.notMem_direction_affineSpan_of_eq_toExposed hl hlpos.ne'
  have hvg : y - x ∉ (affineSpan ℝ g.carrier).direction := hdir.symm ▸ hvf
  have hfo := σ.contract_boundaryFacet hF hneF hdF hl hvσ hlpos
  have hgo := τ.contract_boundaryFacet hG hneG hdG hm hvτ hmpos
  have hfc : f.orientation.IsConormal (affineSpan ℝ g.carrier).direction :=
    hdir.symm ▸ f.isConormal
  have he := Module.Ray.contract_congr f.orientation f.orientation f.isConormal hfc
    f.finrank_quotient_direction g.finrank_quotient_direction (y - x) hvf hvg rfl
  exact (Module.Ray.contract_eq_contract_iff _ _ g.isConormal hfc g.finrank_quotient_direction
    (y - x) hvg).mp (hgo.trans ((congrArg Neg.neg ho).trans (hfo.symm.trans he)))

private theorem finite_boundaryFacets (σ : OrientedCell h k) :
    {τ : OrientedCell h (k + 1) | ∃ (F : Set V) (hF : IsExposed ℝ σ.carrier F)
      (hne : F.Nonempty)
      (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)),
      τ = σ.boundaryFacet hF hne hd}.Finite := by
  apply Set.Finite.of_injOn (f := OrientedCell.carrier) (t := {F | IsExposed ℝ σ.carrier F})
  · rintro τ ⟨F, hF, hne, hd, rfl⟩
    simpa only [boundaryFacet_carrier, Set.mem_ofPred_eq] using hF
  · rintro τ ⟨F, hF, hne, hd, rfl⟩ υ ⟨G, hG, hneG, hdG, rfl⟩ heq
    simp only [boundaryFacet_carrier] at heq
    subst G
    rfl
  · exact σ.rational.isConvexPolyhedron.finite_setOf_isExposed

/-- All signed boundary facets of an oriented cell, with each geometric facet occurring once. -/
def boundaryFacets (σ : OrientedCell h k) : Finset (OrientedCell h (k + 1)) :=
  σ.finite_boundaryFacets.toFinset

/-- Membership in the signed facet family is characterized by the facet construction. -/
@[simp]
theorem mem_boundaryFacets (σ : OrientedCell h k) (τ : OrientedCell h (k + 1)) :
    τ ∈ σ.boundaryFacets ↔ ∃ (F : Set V) (hF : IsExposed ℝ σ.carrier F)
      (hne : F.Nonempty)
      (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)),
      τ = σ.boundaryFacet hF hne hd :=
  Set.Finite.mem_toFinset _

/-- Every exposed, nonempty codimension-one face contributes a signed facet. -/
theorem boundaryFacet_mem_boundaryFacets (σ : OrientedCell h k) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)) :
    σ.boundaryFacet hF hne hd ∈ σ.boundaryFacets :=
  (σ.mem_boundaryFacets _).mpr ⟨F, hF, hne, hd, rfl⟩

/-- Forgetting the sign identifies the signed boundary facets with the nonempty
exposed facets of the support. -/
def boundaryFacetsEquiv (σ : OrientedCell h k) :
    σ.boundaryFacets ≃ {F : Set V // F.Nonempty ∧ IsExposed ℝ σ.carrier F ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)} where
  toFun τ := ⟨τ.val.carrier, by
    obtain ⟨F, hF, hne, hd, he⟩ := (σ.mem_boundaryFacets τ.val).mp τ.property
    have hc := (congrArg OrientedCell.carrier he).trans (σ.boundaryFacet_carrier hF hne hd)
    rw [hc]
    exact ⟨hne, hF, hd⟩⟩
  invFun F := ⟨σ.boundaryFacet F.property.2.1 F.property.1 F.property.2.2,
    σ.boundaryFacet_mem_boundaryFacets F.property.2.1 F.property.1 F.property.2.2⟩
  left_inv τ := by
    rcases τ with ⟨τ, hτ⟩
    obtain ⟨F, hF, hne, hd, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
    exact Subtype.ext (by simp only [boundaryFacet_carrier])
  right_inv F := Subtype.ext (σ.boundaryFacet_carrier F.property.2.1 F.property.1 F.property.2.2)

/-- The unsigned facet has the same support as the signed facet. -/
@[simp]
theorem coe_boundaryFacetsEquiv_apply (σ : OrientedCell h k) (τ : σ.boundaryFacets) :
    (σ.boundaryFacetsEquiv τ : Set V) = τ.val.carrier := (rfl)

/-- The inverse gives the exposed facet its boundary orientation. -/
@[simp]
theorem coe_boundaryFacetsEquiv_symm_apply (σ : OrientedCell h k)
    (F : {F : Set V // F.Nonempty ∧ IsExposed ℝ σ.carrier F ∧
      finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier)}) :
    (σ.boundaryFacetsEquiv.symm F).val =
      σ.boundaryFacet F.property.2.1 F.property.1 F.property.2.2 := (rfl)

/-- The support of a signed boundary facet is exposed in the parent support. -/
theorem isExposed_of_mem_boundaryFacets (σ : OrientedCell h k)
    {τ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets) :
    IsExposed ℝ σ.carrier τ.carrier := by
  simpa only [coe_boundaryFacetsEquiv_apply] using
    (σ.boundaryFacetsEquiv ⟨τ, hτ⟩).property.2.1

/-- Two signed boundary facets of a cell with the same support are equal. -/
theorem carrier_injOn_boundaryFacets (σ : OrientedCell h k) :
    Set.InjOn carrier (σ.boundaryFacets : Set (OrientedCell h (k + 1))) := by
  intro τ hτ υ hυ he
  have he' : σ.boundaryFacetsEquiv ⟨τ, hτ⟩ = σ.boundaryFacetsEquiv ⟨υ, hυ⟩ :=
    Subtype.ext (by simpa only [coe_boundaryFacetsEquiv_apply])
  exact congrArg Subtype.val (σ.boundaryFacetsEquiv.injective he')

/-- If a facet meets the relative interior of another facet, they coincide. -/
theorem eq_of_mem_intrinsicInterior_boundaryFacets (σ : OrientedCell h k)
    (τ υ : σ.boundaryFacets) {p : V} (hpτ : p ∈ intrinsicInterior ℝ τ.val.carrier)
    (hpυ : p ∈ υ.val.carrier) : τ = υ := by
  have hτ := σ.isExposed_of_mem_boundaryFacets τ.property
  have hυ := σ.isExposed_of_mem_boundaryFacets υ.property
  have hpτ' := intrinsicInterior_subset hpτ
  have := h.finiteDimensional
  have he := (hυ.inter_of_subset hτ.subset).eq_of_mem_intrinsicInterior ⟨hpυ, hpτ'⟩ hpτ
  have ht : IsExposed ℝ υ.val.carrier τ.val.carrier := by
    rw [Set.inter_comm] at he
    exact he ▸ hτ.inter_of_subset hυ.subset
  refine Subtype.ext (σ.carrier_injOn_boundaryFacets τ.property υ.property ?_)
  exact ht.eq_of_finrank_vectorSpan_eq τ.val.nonempty
    (by have := τ.val.finrank_vectorSpan_add; have := υ.val.finrank_vectorSpan_add; omega)

/-- Transversality to a cell implies transversality to every boundary facet. -/
theorem notMem_direction_of_mem_boundaryFacets (σ : OrientedCell h k)
    {τ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets) {v : V}
    (hv : v ∉ (affineSpan ℝ σ.carrier).direction) :
    v ∉ (affineSpan ℝ τ.carrier).direction := by
  have hsub := (σ.boundaryFacetsEquiv ⟨τ, hτ⟩).property.2.1.subset
  rw [coe_boundaryFacetsEquiv_apply] at hsub
  exact fun hvτ => hv (AffineSubspace.direction_le (affineSpan_mono ℝ hsub) hvτ)

/-- The relative frontier of a cell is covered by its signed facets. -/
theorem intrinsicFrontier_eq_biUnion_boundaryFacets (σ : OrientedCell h k) :
    intrinsicFrontier ℝ σ.carrier = ⋃ τ ∈ σ.boundaryFacets, τ.carrier := by
  have := h.finiteDimensional
  ext x
  rw [σ.rational.isConvexPolyhedron.mem_intrinsicFrontier_iff_exists_facet, Set.mem_iUnion₂]
  constructor
  · rintro ⟨F, hF, hx, hd⟩
    have hne : F.Nonempty := ⟨x, hx⟩
    exact ⟨σ.boundaryFacet hF hne hd, σ.boundaryFacet_mem_boundaryFacets hF hne hd,
      (σ.boundaryFacet_carrier hF hne hd).symm ▸ hx⟩
  · rintro ⟨τ, hτ, hx⟩
    obtain ⟨F, hF, _, hd, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
    exact ⟨F, hF, by simpa only [boundaryFacet_carrier] using hx, hd⟩

/-- A signed boundary facet is a cell of the complex whenever its parent is. -/
theorem mem_cellsOfCodimension_of_mem_boundaryFacets (σ : OrientedCell h k)
    (C : FinitePolyhedralComplex h) (hσ : σ.carrier ∈ C.cells)
    {τ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets) :
    τ.carrier ∈ C.cellsOfCodimension (k + 1) := by
  obtain ⟨F, hF, hne, hd, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
  rw [FinitePolyhedralComplex.mem_cellsOfCodimension, boundaryFacet_carrier]
  refine ⟨C.face_closed _ hσ _ ⟨hne, hF⟩, ?_⟩
  have hdim := (σ.boundaryFacet hF hne hd).finrank_direction_add
  rwa [boundaryFacet_carrier] at hdim

open Classical in
/-- Reversing a cell reverses every signed facet. -/
@[simp]
theorem boundaryFacets_reverse (σ : OrientedCell h k) :
    σ.reverse.boundaryFacets = σ.boundaryFacets.image reverse := by
  ext τ
  constructor
  · intro hτ
    obtain ⟨F, hF, hne, hd, rfl⟩ := (σ.reverse.mem_boundaryFacets τ).mp hτ
    have hF' : IsExposed ℝ σ.carrier F := by simpa only [reverse_carrier] using hF
    have hd' : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier) := by
      rw [reverse_carrier] at hd
      exact hd
    exact Finset.mem_image.mpr ⟨σ.boundaryFacet hF' hne hd',
      σ.boundaryFacet_mem_boundaryFacets hF' hne hd', (σ.boundaryFacet_reverse hF' hne hd').symm⟩
  · intro hτ
    obtain ⟨υ, hυ, rfl⟩ := Finset.mem_image.mp hτ
    obtain ⟨F, hF, hne, hd, rfl⟩ := (σ.mem_boundaryFacets υ).mp hυ
    rw [← boundaryFacet_reverse]
    exact σ.reverse.boundaryFacet_mem_boundaryFacets _ _ _

/-- A point cell has no nonempty facets. -/
@[simp]
theorem boundaryFacets_eq_empty_of_finrank_eq (σ : OrientedCell h k)
    (hk : k = finrank ℝ V) : σ.boundaryFacets = ∅ := by
  have := σ.finrank_vectorSpan_add
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro τ hτ
  obtain ⟨F, _, _, hd, _⟩ := (σ.mem_boundaryFacets τ).mp hτ
  omega

end TauCeti.OrientedCell

namespace TauCeti

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {R E E' : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup E'] [Module R E']

namespace OrientedCell

/-- The signed facet sum of a generator, linear in the coefficient. -/
def cellCoboundary (σ : OrientedCell h k) : E →ₗ[R] PolyhedralCochain R h E (k + 1) :=
  ∑ τ ∈ σ.boundaryFacets, PolyhedralCochain.mk τ

/-- Each signed facet contributes with the coefficient of the parent. -/
theorem cellCoboundary_apply (σ : OrientedCell h k) (c : E) :
    σ.cellCoboundary (R := R) c = ∑ τ ∈ σ.boundaryFacets, PolyhedralCochain.mk τ c := by
  simp only [cellCoboundary, LinearMap.sum_apply]

/-- Reversing the parent negates the signed facet sum. -/
@[simp]
theorem cellCoboundary_reverse (σ : OrientedCell h k) :
    σ.reverse.cellCoboundary (R := R) (E := E) = -σ.cellCoboundary := by
  classical
  ext c
  rw [LinearMap.neg_apply, cellCoboundary_apply, boundaryFacets_reverse]
  have hinj : Function.Injective (reverse : OrientedCell h (k + 1) → _) :=
    Function.Involutive.injective reverse_reverse
  rw [Finset.sum_image (fun _ _ _ _ he => hinj he)]
  simp only [PolyhedralCochain.mk_reverse, Finset.sum_neg_distrib, cellCoboundary_apply]

/-- Changing coefficients commutes with the signed facet sum. -/
@[simp]
theorem map_cellCoboundary (σ : OrientedCell h k) (f : E →ₗ[R] E') (c : E) :
    PolyhedralCochain.map f (σ.cellCoboundary c) = σ.cellCoboundary (f c) := by
  simp only [cellCoboundary_apply, map_sum, PolyhedralCochain.map_mk]

end OrientedCell

namespace PolyhedralCochain

/-- Replace each cell of a finite presentation by its signed facets, adding the
coefficients of repeated facets. This produces a presentation in the next codimension. -/
def coboundaryPresentation :
    (OrientedCell h k →₀ E) →ₗ[R] (OrientedCell h (k + 1) →₀ E) :=
  Finsupp.lsum ℕ fun σ => ∑ τ ∈ σ.boundaryFacets, Finsupp.lsingle τ

/-- On one cell, the boundary presentation is the formal signed facet sum. -/
@[simp]
theorem coboundaryPresentation_single (σ : OrientedCell h k) (c : E) :
    coboundaryPresentation (R := R) (Finsupp.single σ c) =
      ∑ τ ∈ σ.boundaryFacets, Finsupp.single τ c := by
  simp only [coboundaryPresentation, Finsupp.lsum_single, LinearMap.sum_apply,
    Finsupp.lsingle_apply]

/-- The boundary presentation sums the oriented facets of each source cell with its coefficient. -/
theorem coboundaryPresentation_apply (f : OrientedCell h k →₀ E) :
    coboundaryPresentation (R := R) f =
      ∑ σ ∈ f.support, ∑ τ ∈ σ.boundaryFacets, Finsupp.single τ (f σ) := by
  simp only [coboundaryPresentation, Finsupp.lsum_apply, Finsupp.sum, LinearMap.sum_apply,
    Finsupp.lsingle_apply]

/-- Every cell occurring in the signed boundary presentation is a facet of a source cell
with nonzero coefficient. -/
theorem exists_mem_boundaryFacets_of_mem_support_coboundaryPresentation
    (f : OrientedCell h k →₀ E) {τ : OrientedCell h (k + 1)}
    (hτ : τ ∈ (coboundaryPresentation (R := R) f).support) :
    ∃ σ ∈ f.support, τ ∈ σ.boundaryFacets := by
  classical
  rw [coboundaryPresentation_apply] at hτ
  obtain ⟨σ, hσ, hτ'⟩ := Finsupp.mem_support_finsetSum τ hτ
  obtain ⟨υ, hυ, hτυ⟩ := Finsupp.mem_support_finsetSum τ hτ'
  exact ⟨σ, hσ, Finset.mem_singleton.mp (Finsupp.support_single_subset hτυ) ▸ hυ⟩

/-- The boundary presentation represents the sum of the signed facet cochains
of the source cells. -/
theorem ofFinsupp_coboundaryPresentation (x : OrientedCell h k →₀ E) :
    ofFinsupp (R := R) (coboundaryPresentation (R := R) x) =
      Finsupp.lsum ℕ OrientedCell.cellCoboundary x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single σ c =>
    simp only [coboundaryPresentation_single, map_sum, ofFinsupp_single,
      Finsupp.lsum_single, OrientedCell.cellCoboundary_apply]

/-- Additive coefficient maps commute with forming the boundary presentation. -/
@[simp]
theorem mapRange_coboundaryPresentation {F : Type*} [FunLike F E E'] [AddMonoidHomClass F E E']
    (f : F) (x : OrientedCell h k →₀ E) :
    Finsupp.mapRange f (map_zero f) (coboundaryPresentation (R := R) x) =
      coboundaryPresentation (R := R) (Finsupp.mapRange f (map_zero f) x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finsupp.mapRange_add (map_add f), hx, hy]
  | single σ c => simp [Finsupp.mapRange_finsetSum f]

end PolyhedralCochain

end TauCeti
