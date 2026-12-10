/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Boundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Pairing.Basic
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Facet
import TauCeti.LinearAlgebra.Alternating.Contraction
import TauCeti.LinearAlgebra.Dual.Lemmas

/-!
# Endpoint Stokes for polyhedral cochains

Pairing the signed boundary of a full-dimensional cell with a transverse segment reads
the cell's signed membership at the target minus its signed membership at the source.
An entry through a facet has the sign of the cell and an exit has the opposite sign.
The formula extends by linearity to finite presentations of cochains, allowing
unbounded cells, lineality and arbitrary module coefficients.

Adapted from the endpoint Stokes formula in
`Mei/Geometry/Convex/PolyhedralCochain/Stokes/Endpoint.lean` and `Stokes/Path.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original author: Codex. Original copyright: Mei contributors.
-/

public section

open Set Module

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i}

private theorem eq_of_mem_intrinsicInterior_boundaryFacets (σ : OrientedCell h 0)
    (τ υ : σ.boundaryFacets) {p : V} (hpτ : p ∈ intrinsicInterior ℝ τ.val.carrier)
    (hpυ : p ∈ intrinsicInterior ℝ υ.val.carrier) : τ = υ := by
  let e := σ.boundaryFacetsEquiv
  have hτ : IsExposed ℝ σ.carrier τ.val.carrier := by
    simpa only [e, coe_boundaryFacetsEquiv_apply] using (e τ).property.2.1
  have hυ : IsExposed ℝ σ.carrier υ.val.carrier := by
    simpa only [e, coe_boundaryFacetsEquiv_apply] using (e υ).property.2.1
  have hp : p ∈ τ.val.carrier ∩ υ.val.carrier :=
    ⟨intrinsicInterior_subset hpτ, intrinsicInterior_subset hpυ⟩
  apply e.injective
  apply Subtype.ext
  dsimp only [e]
  rw [coe_boundaryFacetsEquiv_apply, coe_boundaryFacetsEquiv_apply]
  exact ((hυ.inter_of_subset hτ.subset).eq_of_mem_intrinsicInterior
    ⟨hp.2, hp.1⟩ hpτ).symm.trans
      ((Set.inter_comm _ _).trans ((hτ.inter_of_subset hυ.subset).eq_of_mem_intrinsicInterior
        hp hpυ))

-- An entering facet is hit before any feasible segment parameter.
private def Enters (σ : OrientedCell h 0) (τ : σ.boundaryFacets) (x y : V) : Prop :=
  ∃ (t : ℝ), t ∈ Icc 0 1 ∧ AffineMap.lineMap x y t ∈ τ.val.carrier ∧
    ∃ l : V →L[ℝ] ℝ, τ.val.carrier = l.toExposed σ.carrier ∧ l (y - x) < 0

private theorem Enters.isLeast {σ : OrientedCell h 0} {τ : σ.boundaryFacets} {x y : V}
    {t : ℝ} (ht : t ∈ Icc 0 1) (hp : AffineMap.lineMap x y t ∈ τ.val.carrier)
    {l : V →L[ℝ] ℝ} (hl : τ.val.carrier = l.toExposed σ.carrier)
    (hslope : l (y - x) < 0) :
    IsLeast (Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap x y) ⁻¹' σ.carrier) t := by
  rw [hl] at hp
  refine ⟨⟨ht, hp.1⟩, fun s hs => ?_⟩
  have hle := hp.2 _ hs.2
  simp only [AffineMap.lineMap_apply_module', map_add, map_smul, smul_eq_mul] at hle
  exact le_of_not_gt fun hst => (mul_lt_mul_of_neg_right hst hslope).not_ge
    (le_of_add_le_add_right hle)

private theorem enters_unique (σ : OrientedCell h 0) {x y : V}
    (htrans : ∀ τ ∈ σ.boundaryFacets, τ.IsTransverse ![x, y])
    {τ υ : σ.boundaryFacets} (hτ : σ.Enters τ x y) (hυ : σ.Enters υ x y) : τ = υ := by
  obtain ⟨t, ht, hpt, l, hl, hlt⟩ := hτ
  obtain ⟨s, hs, hps, m, hm, hms⟩ := hυ
  have hts := (Enters.isLeast ht hpt hl hlt).unique (Enters.isLeast hs hps hm hms)
  subst s
  apply σ.eq_of_mem_intrinsicInterior_boundaryFacets τ υ
  · apply (htrans τ.val τ.property).toIsWeaklyTransverse.mem_intrinsicInterior _ hpt
    rw [Matrix.range_cons_cons_empty, convexHull_pair]
    exact lineMap_mem_segment ℝ x y ht
  · apply (htrans υ.val υ.property).toIsWeaklyTransverse.mem_intrinsicInterior _ hps
    rw [Matrix.range_cons_cons_empty, convexHull_pair]
    exact lineMap_mem_segment ℝ x y ht

private theorem Enters.notMem_carrier {σ : OrientedCell h 0} {τ : σ.boundaryFacets} {x y : V}
    (he : σ.Enters τ x y) (hx : x ∉ τ.val.carrier) : x ∉ σ.carrier := by
  obtain ⟨t, ht, hp, l, hl, hlt⟩ := he
  intro hxσ
  have h0 := (Enters.isLeast ht hp hl hlt).2
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap x y) ⁻¹' σ.carrier from
      ⟨by simp, by simpa only [mem_preimage, AffineMap.lineMap_apply_zero] using hxσ⟩)
  have heq : t = 0 := h0.antisymm ht.1
  exact hx (by simpa only [heq, AffineMap.lineMap_apply_zero] using hp)

-- Some inequality violated at the source is active at the first feasible parameter.
private theorem exists_active_at_first (σ : OrientedCell h 0) {x y : V}
    {ι : Type*} [Finite ι] (g : ι → V →ᴬ[ℝ] ℝ)
    (hmem : ∀ z, z ∈ σ.carrier ↔ ∀ j, g j z ≤ 0) (hx : x ∉ σ.carrier)
    {t : ℝ} (ht : IsLeast (Icc (0 : ℝ) 1 ∩ (AffineMap.lineMap x y) ⁻¹' σ.carrier) t) :
    ∃ j, 0 < g j x ∧ g j (AffineMap.lineMap x y t) = 0 := by
  let φ := AffineMap.lineMap (k := ℝ) x y
  have htpos : 0 < t := by
    refine lt_of_le_of_ne ht.1.1.1 fun heq => hx ?_
    simpa only [← heq, mem_preimage, AffineMap.lineMap_apply_zero] using ht.1.2
  let U := ⋃ j : {j // 0 < g j x}, {s : ℝ | 0 ≤ g j.val (φ s)}
  have hclosed : IsClosed U :=
    isClosed_iUnion_of_finite fun j => isClosed_le continuous_const ((g j.val).continuous.comp
      (by dsimp only [φ]; fun_prop))
  have hsub : Ioo (0 : ℝ) t ⊆ U := by
    intro s hs
    have hsout : φ s ∉ σ.carrier := fun hp =>
      hs.2.not_ge (ht.2 ⟨⟨hs.1.le, hs.2.le.trans ht.1.1.2⟩, hp⟩)
    obtain ⟨j, hj⟩ := not_forall.mp (fun h => hsout ((hmem _).mpr h))
    have hg (u : ℝ) : g j (φ u) = u * (g j y - g j x) + g j x := by
      rw [← ContinuousAffineMap.coe_toAffineMap, AffineMap.apply_lineMap,
        AffineMap.lineMap_apply_ring']
    have hgt := (hmem _).mp ht.1.2 j
    rw [hg] at hj hgt
    have hslope : g j y - g j x < 0 := by
      by_contra! h
      exact hj (hgt.trans' (by linarith [mul_nonneg (sub_nonneg.mpr hs.2.le) h]))
    have hjx : 0 < g j x := by
      linarith [mul_nonpos_of_nonneg_of_nonpos hs.1.le hslope.le]
    exact mem_iUnion.mpr ⟨⟨j, hjx⟩, (by simpa only [mem_ofPred_eq, hg] using (lt_of_not_ge hj).le)⟩
  have htU : t ∈ U := (hclosed.closure_subset_iff.mpr hsub) <| by
    rw [closure_Ioo htpos.ne]
    exact right_mem_Icc.mpr htpos.le
  obtain ⟨j, hj⟩ := mem_iUnion.mp htU
  exact ⟨j.val, j.property, le_antisymm ((hmem _).mp ht.1.2 j.val) hj⟩

private theorem exists_enters_of_nonempty (σ : OrientedCell h 0) {x y : V}
    (hxy : (segment ℝ x y ∩ σ.carrier).Nonempty) (hx : x ∉ σ.carrier) :
    ∃ τ : σ.boundaryFacets, σ.Enters τ x y := by
  let := h.finiteDimensional
  let φ := AffineMap.lineMap (k := ℝ) x y
  have hφ : Continuous φ := by dsimp only [φ]; fun_prop
  have hcompact : IsCompact (Icc (0 : ℝ) 1 ∩ φ ⁻¹' σ.carrier) :=
    isCompact_Icc.inter_right (σ.rational.isConvexPolyhedron.isClosed.preimage hφ)
  obtain ⟨p, hp, hpσ⟩ := hxy
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨s, hs, rfl⟩ := hp
  obtain ⟨t, ht⟩ := hcompact.exists_isLeast ⟨s, hs, hpσ⟩
  obtain ⟨ι, _, g, hpres, hrows⟩ := σ.rational.isConvexPolyhedron.exists_irredundant_presentation
  have hmem (z : V) : z ∈ σ.carrier ↔ ∀ j, g j z ≤ 0 := by
    have htop : affineSpan ℝ σ.carrier = ⊤ :=
      (AffineSubspace.direction_eq_top_iff_of_nonempty
        (σ.nonempty.mono (subset_affineSpan ℝ _))).mp
        (Submodule.eq_top_of_finrank_eq (by simpa using σ.finrank_direction_add))
    conv_lhs => rw [hpres, htop]
    simp
  obtain ⟨j, hjx, hjt⟩ := σ.exists_active_at_first g hmem hx ht
  let F := {p ∈ σ.carrier | g j p = 0}
  have hpF : φ t ∈ F := ⟨ht.1.2, hjt⟩
  obtain ⟨hF, _, hker, hneker⟩ := hrows j
  have hdim : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier) := by
    rw [hker, inf_comm]
    exact Module.Dual.finrank_ker_inf_add_one hneker
  let τ := σ.boundaryFacet hF ⟨φ t, hpF⟩ hdim
  let l := (g j).contLinear
  have hdiff (a b : V) : l (a - b) = g j a - g j b := (g j).contLinear_apply_vsub a b
  have hl : F = l.toExposed σ.carrier := by
    ext z
    constructor
    · rintro ⟨hz, hgz⟩
      refine ⟨hz, fun w hw => ?_⟩
      rw [← sub_nonpos, ← map_sub, hdiff, hgz, sub_zero]
      exact (hmem w).mp hw j
    · rintro ⟨hz, hmax⟩
      have hle := hmax (φ t) ht.1.2
      rw [← sub_nonpos, ← map_sub, hdiff, hjt, zero_sub, neg_nonpos] at hle
      exact ⟨hz, ((hmem z).mp hz j).antisymm hle⟩
  have hlx : l (φ t) < l x := by
    rw [← sub_neg, ← map_sub, hdiff, hjt, zero_sub]
    exact neg_neg_of_pos hjx
  have hτ : τ.carrier = F := σ.boundaryFacet_carrier hF _ hdim
  refine ⟨⟨τ, σ.boundaryFacet_mem_boundaryFacets hF _ hdim⟩, t, ht.1.1,
    hτ.symm ▸ hpF, l, hτ.trans hl, ?_⟩
  simp only [φ, AffineMap.lineMap_apply_module', map_add, map_smul, smul_eq_mul] at hlx
  exact neg_of_mul_neg_right (by linarith : t * l (y - x) < 0) ht.1.1.1

private theorem Enters.intersectionIndex {σ : OrientedCell h 0} {τ : σ.boundaryFacets}
    {x y : V} (he : σ.Enters τ x y) :
    τ.val.intersectionIndex ![x, y] = (σ.orientation.evalSign ![] : ℤ) := by
  obtain ⟨t, ht, hp, l, hl, hlt⟩ := he
  have hmeet : (segment ℝ y x ∩ τ.val.carrier).Nonempty :=
    ⟨_, segment_symm ℝ x y ▸ lineMap_mem_segment ℝ x y ht, hp⟩
  have hv : x - y ∈ (affineSpan ℝ σ.carrier).direction := by
    let := h.finiteDimensional
    have htop : (affineSpan ℝ σ.carrier).direction = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by simpa using σ.finrank_direction_add)
    rw [htop]
    exact Submodule.mem_top
  have hpos : 0 < l (x - y) := by
    rw [← neg_sub y x, map_neg]
    exact neg_pos.mpr hlt
  obtain ⟨F, hF, hne, hd, heq⟩ := (σ.mem_boundaryFacets _).mp τ.property
  have hcar : τ.val.carrier = F :=
    (congrArg OrientedCell.carrier heq).trans (σ.boundaryFacet_carrier hF hne hd)
  have hc := σ.contract_boundaryFacet hF hne hd (hcar.symm.trans hl) hv hpos
  have hsign := congrArg (fun o => o.evalSign ![]) hc
  rw [Module.Ray.evalSign_contract, Module.Ray.evalSign_neg] at hsign
  have hvec : Matrix.vecCons (x - y) ![] = fun _ : Fin 1 => x - y := by
    ext j
    fin_cases j
    rfl
  rw [hvec, ← heq] at hsign
  rw [← neg_neg (τ.val.intersectionIndex ![x, y]), ← intersectionIndex_pair_swap,
    intersectionIndex_pair, ite_eq_left hmeet, hsign, SignType.coe_neg, neg_neg]

private theorem enters_or_enters_reverse (σ : OrientedCell h 0) (τ : σ.boundaryFacets)
    {x y : V} (ht : τ.val.IsWeaklyTransverse ![x, y])
    (hmeet : (segment ℝ x y ∩ τ.val.carrier).Nonempty) :
    σ.Enters τ x y ∨ σ.Enters τ y x := by
  let := h.finiteDimensional
  have hF : IsExposed ℝ σ.carrier τ.val.carrier := by
    simpa only [coe_boundaryFacetsEquiv_apply] using (σ.boundaryFacetsEquiv τ).property.2.1
  obtain ⟨l, hl⟩ := hF τ.val.nonempty
  have hd := (σ.boundaryFacetsEquiv τ).property.2.2
  rw [coe_boundaryFacetsEquiv_apply] at hd
  obtain ⟨v, _, hvl⟩ := l.exists_apply_ne_zero_of_eq_toExposed hl τ.val.nonempty
    (fun hs => by
      have he := hs.antisymm hF.subset
      rw [he] at hd
      omega)
  have hlne : l.toLinearMap ≠ 0 := fun hzero => hvl (by
    simpa only [ContinuousLinearMap.coe_coe, LinearMap.zero_apply] using
      DFunLike.congr_fun hzero v)
  have hker : (affineSpan ℝ τ.val.carrier).direction = l.toLinearMap.ker := by
    have hlk := Module.Dual.finrank_ker_add_one_of_ne_zero hlne
    have hdim := τ.val.finrank_direction_add
    exact Submodule.eq_of_le_of_finrank_le (l.direction_affineSpan_le_ker_of_eq_toExposed hl)
      (by omega)
  have hne : l (y - x) ≠ 0 :=
    fun hzero => ((τ.val.isWeaklyTransverse_pair_iff x y).mp ht).2 hmeet
      (hker.symm ▸ LinearMap.mem_ker.mpr hzero)
  obtain ⟨p, hp, hpτ⟩ := hmeet
  rw [segment_eq_image_lineMap] at hp
  obtain ⟨t, ht, rfl⟩ := hp
  rcases hne.lt_or_gt with hneg | hpos
  · exact Or.inl ⟨t, ht, hpτ, l, hl, hneg⟩
  · refine Or.inr ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_, l, hl, ?_⟩
    · simpa only [AffineMap.lineMap_apply_one_sub] using hpτ
    · rw [← neg_sub y x, map_neg]
      exact neg_neg_of_pos hpos

open Classical in
private theorem intersectionIndex_eq_ite_enters (σ : OrientedCell h 0) (τ : σ.boundaryFacets)
    {x y : V} (ht : τ.val.IsWeaklyTransverse ![x, y]) :
    τ.val.intersectionIndex ![x, y] =
      (if σ.Enters τ x y then (σ.orientation.evalSign ![] : ℤ) else 0) -
        (if σ.Enters τ y x then (σ.orientation.evalSign ![] : ℤ) else 0) := by
  by_cases hm : (segment ℝ x y ∩ τ.val.carrier).Nonempty
  · have hne (he : τ.val.intersectionIndex ![x, y] = 0) : False := by
      apply hm.not_disjoint
      have hsegment : convexHull ℝ (range (![x, y] : Fin 2 → V)) = segment ℝ x y := by
        rw [Matrix.range_cons_cons_empty, convexHull_pair]
      rw [← hsegment]
      exact ht.intersectionIndex_eq_zero_iff.mp he
    have hdisj (h₁ : σ.Enters τ x y) (h₂ : σ.Enters τ y x) : False := by
      have he := h₂.intersectionIndex
      rw [intersectionIndex_pair_swap, ← h₁.intersectionIndex] at he
      exact hne (by omega)
    rcases σ.enters_or_enters_reverse τ ht hm with he | he
    · rw [he.intersectionIndex, ite_eq_left he, ite_eq_right (hdisj he), sub_zero]
    · rw [← neg_neg (τ.val.intersectionIndex ![x, y]), ← intersectionIndex_pair_swap,
        he.intersectionIndex, ite_eq_right (fun hf => hdisj hf he), ite_eq_left he, zero_sub]
  · have hnot {a b : V} (ha : ¬ (segment ℝ a b ∩ τ.val.carrier).Nonempty) :
        ¬ σ.Enters τ a b :=
      fun ⟨t, ht, hp, _⟩ => ha ⟨_, lineMap_mem_segment ℝ a b ht, hp⟩
    rw [intersectionIndex_pair, ite_eq_right hm, ite_eq_right (hnot hm),
      ite_eq_right (hnot (by rwa [segment_symm ℝ y x])), sub_self]

open Classical in
private theorem sum_ite_enters (σ : OrientedCell h 0) {x y : V}
    (htrans : ∀ τ ∈ σ.boundaryFacets, τ.IsTransverse ![x, y]) (c : ℤ) :
    (∑ τ : σ.boundaryFacets, if σ.Enters τ x y then c else 0) =
      if (segment ℝ x y ∩ σ.carrier).Nonempty ∧ x ∉ σ.carrier then c else 0 := by
  split_ifs with h
  · obtain ⟨τ, hτ⟩ := σ.exists_enters_of_nonempty h.1 h.2
    rw [Finset.sum_eq_single τ, ite_eq_left hτ]
    · intro υ _ hυ
      exact ite_eq_right fun he => hυ (σ.enters_unique htrans he hτ)
    · simp
  · apply Finset.sum_eq_zero
    intro τ _
    refine ite_eq_right fun he => h ⟨?_, he.notMem_carrier
      ((τ.val.isTransverse_pair_iff x y).mp (htrans τ.val τ.property)).2.1⟩
    obtain ⟨t, ht, hp, l, hl, _⟩ := he
    rw [hl] at hp
    exact ⟨_, lineMap_mem_segment ℝ x y ht, hp.1⟩

/-- The signed facet intersections of a full-dimensional cell with a transverse segment
give the target point index minus the source point index. -/
theorem sum_intersectionIndex_boundaryFacets_eq_sub (σ : OrientedCell h 0) {x y : V}
    (htrans : ∀ τ ∈ σ.boundaryFacets, τ.IsTransverse ![x, y]) :
    ∑ τ ∈ σ.boundaryFacets, τ.intersectionIndex ![x, y] =
      σ.intersectionIndex ![y] - σ.intersectionIndex ![x] := by
  classical
  have hreverse (τ) (hτ : τ ∈ σ.boundaryFacets) : τ.IsTransverse ![y, x] := by
    have hs : (![y, x] : Fin 2 → V) = ![x, y] ∘ Fin.revPerm := by
      ext j
      fin_cases j <;> rfl
    rw [hs, τ.isTransverse_comp_equiv_iff]
    exact htrans τ hτ
  rw [← Finset.sum_attach]
  calc
    _ = ∑ τ : σ.boundaryFacets,
          ((if σ.Enters τ x y then (σ.orientation.evalSign ![] : ℤ) else 0) -
            (if σ.Enters τ y x then (σ.orientation.evalSign ![] : ℤ) else 0)) := by
      exact Finset.sum_congr rfl fun τ _ => σ.intersectionIndex_eq_ite_enters τ
        (htrans τ.val τ.property).toIsWeaklyTransverse
    _ = _ := by
      rw [Finset.sum_sub_distrib, σ.sum_ite_enters htrans _, σ.sum_ite_enters hreverse _,
        segment_symm ℝ y x, intersectionIndex_singleton, intersectionIndex_singleton]
      have hx (hx : x ∈ σ.carrier) : (segment ℝ x y ∩ σ.carrier).Nonempty :=
        ⟨x, left_mem_segment ℝ x y, hx⟩
      have hy (hy : y ∈ σ.carrier) : (segment ℝ x y ∩ σ.carrier).Nonempty :=
        ⟨y, right_mem_segment ℝ x y, hy⟩
      by_cases hm : (segment ℝ x y ∩ σ.carrier).Nonempty
      · by_cases hx' : x ∈ σ.carrier <;> by_cases hy' : y ∈ σ.carrier <;> simp [hm, hx', hy']
      · simp [hm, mt hx hm, mt hy hm]

end TauCeti.OrientedCell

namespace TauCeti.PolyhedralCochain

variable {N V R E : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} [Ring R] [AddCommGroup E] [Module R E]

/-- Pairing the signed boundary of a full-dimensional cochain presentation with a segment
gives the difference of the endpoint evaluations if the segment is transverse to its facets. -/
theorem intersectionPairing_coboundaryPresentation_eq_sub
    (f : OrientedCell h 0 →₀ E) {x y : V}
    (htrans : ∀ σ ∈ f.support, ∀ τ ∈ σ.boundaryFacets, τ.IsTransverse ![x, y]) :
    OrientedCell.intersectionPairing (R := R) ![x, y] (coboundaryPresentation (R := R) f) =
      OrientedCell.intersectionPairing (R := R) ![y] f -
        OrientedCell.intersectionPairing (R := R) ![x] f := by
  classical
  calc
    _ = ∑ σ ∈ f.support, (∑ τ ∈ σ.boundaryFacets, τ.intersectionIndex ![x, y]) • f σ := by
      conv_lhs => rw [← Finsupp.sum_single f]
      simp only [coboundaryPresentation_single, map_sum,
        OrientedCell.intersectionPairing_single, Finset.sum_smul, Finsupp.sum]
    _ = ∑ σ ∈ f.support, (σ.intersectionIndex ![y] - σ.intersectionIndex ![x]) • f σ :=
      Finset.sum_congr rfl fun σ hσ => congrArg (fun z : ℤ => z • f σ)
        (σ.sum_intersectionIndex_boundaryFacets_eq_sub (htrans σ hσ))
    _ = _ := by
      simp only [OrientedCell.intersectionPairing_apply, Finsupp.sum, sub_smul,
        Finset.sum_sub_distrib]

/-- Pairing any representative of a full-dimensional potential's boundary with a
segment transverse to the representative and to the potential's facets gives the
difference of the potential's endpoint values. -/
theorem intersectionPairing_eq_sub_of_coboundaryPresentation
    {g : OrientedCell h 1 →₀ E} {f : OrientedCell h 0 →₀ E} {x y : V}
    (heq : ofFinsupp (R := R) g = ofFinsupp (coboundaryPresentation (R := R) f))
    (hg : ∀ τ ∈ g.support, τ.IsWeaklyTransverse ![x, y])
    (hf : ∀ σ ∈ f.support, ∀ τ ∈ σ.boundaryFacets, τ.IsTransverse ![x, y]) :
    OrientedCell.intersectionPairing (R := R) ![x, y] g =
      OrientedCell.intersectionPairing (R := R) ![y] f -
        OrientedCell.intersectionPairing (R := R) ![x] f := by
  classical
  rw [intersectionPairing_eq_of_ofFinsupp_eq heq hg]
  · exact intersectionPairing_coboundaryPresentation_eq_sub f hf
  · intro τ hτ
    have hsum : coboundaryPresentation (R := R) f =
        ∑ σ ∈ f.support, ∑ υ ∈ σ.boundaryFacets, Finsupp.single υ (f σ) := by
      conv_lhs => rw [← Finsupp.sum_single f]
      simp only [map_sum, coboundaryPresentation_single, Finsupp.sum]
    rw [hsum] at hτ
    obtain ⟨σ, hσ, hτ⟩ := Finsupp.mem_support_finsetSum τ hτ
    obtain ⟨υ, hυ, hτ⟩ := Finsupp.mem_support_finsetSum τ hτ
    obtain ⟨rfl, _⟩ := (Finsupp.mem_support_single _ _ _).mp hτ
    exact (hf σ hσ τ hυ).toIsWeaklyTransverse

end TauCeti.PolyhedralCochain
