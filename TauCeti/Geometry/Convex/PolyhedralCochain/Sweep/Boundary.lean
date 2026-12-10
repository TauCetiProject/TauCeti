/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Boundary
public import TauCeti.Geometry.Convex.PolyhedralCochain.Sweep.Cochain
import TauCeti.Analysis.Convex.Sweep.Face

/-!
# The boundary of a transverse polyhedral sweep

The signed facets of a transverse negative-ray sweep are the original cell and the
sweeps of its facets, all with reversed orientations. This gives
`OrientedCell.cellCoboundary_sweep`, the identity on generators underlying the sweep
homotopy. The formula extends to finite transverse presentations, using the sweep map on
transverse cochains for the boundary term. When that term vanishes because the signed facets
cancel in the cochain quotient, the swept boundary is the negative source cochain.

## Attribution

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Prism.lean` and
`Mei/Geometry/Convex/PolyhedralCochain/Sweep/{SideFacet,Boundary}.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Module Set

noncomputable section

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}

/-- The base of a transverse sweep occurs as a boundary facet with the reverse orientation. -/
theorem reverse_mem_boundaryFacets_sweep (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) :
    σ.reverse ∈ (σ.sweep n hn).boundaryFacets := by
  have := h.finiteDimensional
  have hnP : i n ∉ vectorSpan ℝ σ.carrier := by simpa only [direction_affineSpan] using hn
  obtain ⟨l, hln, hl⟩ := (IsExposed.refl σ.carrier).exists_eq_toExposed_of_transverse
    σ.nonempty hnP 1
  have hpos : 0 < l (i n) := by rw [hln]; exact zero_lt_one
  have hl' : σ.reverse.carrier = l.toExposed (σ.sweep n hn).carrier := by
    simpa only [reverse_carrier, sweep_carrier, l.toExposed_sweep_of_pos _ hpos] using hl
  have hF : IsExposed ℝ (σ.sweep n hn).carrier σ.reverse.carrier := by
    rw [hl']
    exact ContinuousLinearMap.toExposed.isExposed
  have hd : finrank ℝ (vectorSpan ℝ σ.reverse.carrier) + 1 =
      finrank ℝ (vectorSpan ℝ (σ.sweep n hn).carrier) := by
    rw [reverse_carrier, sweep_carrier, finrank_vectorSpan_sweep σ.nonempty hnP]
  have hv : i n ∈ (affineSpan ℝ (σ.sweep n hn).carrier).direction := by
    rw [sweep_direction]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have he := (σ.sweep n hn).eq_boundaryFacet_of_contract σ.reverse hF hd hl' hv hpos
  refine ((σ.sweep n hn).mem_boundaryFacets _).mpr ⟨_, hF, _, hd, he ?_⟩
  rw [sweep_orientation]
  exact (Module.Ray.contract_congr _ (-σ.orientation) σ.reverse.isConormal
    (Module.Ray.isConormal_neg_iff.mpr σ.isConormal) _ σ.finrank_quotient_direction
    _ _ hn σ.reverse_orientation).trans (Module.Ray.contract_neg _ _ _ _ _)

private theorem side_contract (σ : OrientedCell h (k + 1)) (τ : OrientedCell h (k + 2))
    (n : N) (hn : i n ∉ (affineSpan ℝ σ.carrier).direction)
    (hnτ : i n ∉ (affineSpan ℝ τ.carrier).direction)
    {v : V} (hvτ : v ∉ (affineSpan ℝ τ.carrier).direction)
    (hvS : v ∉ (affineSpan ℝ ((τ.sweep n hnτ).reverse).carrier).direction)
    (hdir : (affineSpan ℝ τ.carrier).direction ⊔ ℝ ∙ v =
      (affineSpan ℝ σ.carrier).direction)
    (hv : τ.orientation.contract τ.isConormal τ.finrank_quotient_direction v hvτ =
      -σ.orientation) :
    ((τ.sweep n hnτ).reverse).orientation.contract ((τ.sweep n hnτ).reverse).isConormal
      ((τ.sweep n hnτ).reverse).finrank_quotient_direction v hvS = -(σ.sweep n hn).orientation := by
  let D := (affineSpan ℝ τ.carrier).direction
  let o := τ.orientation
  have hdS : (affineSpan ℝ ((τ.sweep n hnτ).reverse).carrier).direction = D ⊔ ℝ ∙ i n := by
    rw [reverse_carrier, sweep_direction]
  have hnV : i n ∉ D ⊔ ℝ ∙ v := hdir.symm ▸ hn
  have hvN : v ∉ D ⊔ ℝ ∙ i n := hdS ▸ hvS
  have hdV : finrank ℝ (V ⧸ (D ⊔ ℝ ∙ v)) = k + 1 :=
    hdir.symm ▸ σ.finrank_quotient_direction
  have hdN : finrank ℝ (V ⧸ (D ⊔ ℝ ∙ i n)) = k + 1 :=
    hdS ▸ ((τ.sweep n hnτ).reverse).finrank_quotient_direction
  have hoN := o.isConormal_contract τ.isConormal τ.finrank_quotient_direction (i n) hnτ
  have hoV := o.isConormal_contract τ.isConormal τ.finrank_quotient_direction v hvτ
  have hswap := o.contract_contract_eq_neg τ.isConormal τ.finrank_quotient_direction
    (i n) v hnτ hvτ hdN hdV hvN hnV
  -- The sign of the reversed side cancels the sign from exchanging the contractions.
  rw [sweep_orientation]
  calc
    _ = (-(o.contract τ.isConormal τ.finrank_quotient_direction (i n) hnτ)).contract
        (Module.Ray.isConormal_neg_iff.mpr hoN) hdN v hvN :=
      Module.Ray.contract_congr _ _ _ _ _ _ _ _ _ (by rw [reverse_orientation, sweep_orientation])
    _ = (o.contract τ.isConormal τ.finrank_quotient_direction v hvτ).contract
        hoV hdV (i n) hnV := by
      rw [Module.Ray.contract_neg _ hoN, hswap]
      exact neg_neg (_ : Ray ℝ (V [⋀^Fin k]→ₗ[ℝ] ℝ))
    _ = (-σ.orientation).contract (Module.Ray.isConormal_neg_iff.mpr σ.isConormal)
        σ.finrank_quotient_direction (i n) hn :=
      Module.Ray.contract_congr _ _ _ _ _ _ _ _ _ hv
    _ = _ := Module.Ray.contract_neg _ _ _ _ _

private theorem boundaryFacet_sweep_side (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) {F : Set V}
    (hF : IsExposed ℝ σ.carrier F) (hne : F.Nonempty)
    (hd : finrank ℝ (vectorSpan ℝ F) + 1 = finrank ℝ (vectorSpan ℝ σ.carrier))
    (hnτ : i n ∉ (affineSpan ℝ (σ.boundaryFacet hF hne hd).carrier).direction) :
    ((σ.boundaryFacet hF hne hd).sweep n hnτ).reverse ∈ (σ.sweep n hn).boundaryFacets := by
  have := h.finiteDimensional
  let τ := σ.boundaryFacet hF hne hd
  let υ := (τ.sweep n hnτ).reverse
  have hnP : i n ∉ vectorSpan ℝ σ.carrier := by simpa only [direction_affineSpan] using hn
  have hτ : τ.carrier = F := σ.boundaryFacet_carrier hF hne hd
  have hc : υ.carrier = Set.sweep ℝ F (i n) := by
    simp only [υ, reverse_carrier, sweep_carrier, hτ]
  obtain ⟨l, hln, hl⟩ := hF.exists_eq_toExposed_of_transverse hne hnP 0
  have hl' : υ.carrier = l.toExposed (σ.sweep n hn).carrier := by
    rw [hc, sweep_carrier, l.toExposed_sweep_of_eq_zero _ hln, ← hl]
  have hF' : IsExposed ℝ (σ.sweep n hn).carrier υ.carrier := by
    rw [hl']
    exact ContinuousLinearMap.toExposed.isExposed
  have hd' : finrank ℝ (vectorSpan ℝ υ.carrier) + 1 =
      finrank ℝ (vectorSpan ℝ (σ.sweep n hn).carrier) := by
    have := υ.finrank_vectorSpan_add
    have := (σ.sweep n hn).finrank_vectorSpan_add
    omega
  obtain ⟨x, hx, y, hy, hxF, hv⟩ := σ.exists_outward (F := F) hF.subset hne (by omega)
  let v := y - x
  -- The same functional exposes the original facet and the swept side.
  have hpos : 0 < l v := l.apply_sub_pos_of_notMem_toExposed hx (hl ▸ hxF) (hl ▸ hy)
  have hv' : v ∈ (affineSpan ℝ (σ.sweep n hn).carrier).direction := by
    rw [sweep_direction]
    exact Submodule.mem_sup_left hv
  have hvτ : v ∉ (affineSpan ℝ τ.carrier).direction := by
    rw [hτ]
    exact l.notMem_direction_affineSpan_of_eq_toExposed hl hpos.ne'
  have hdir : (affineSpan ℝ τ.carrier).direction ⊔ ℝ ∙ v =
      (affineSpan ℝ σ.carrier).direction := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine sup_le ?_ ((Submodule.span_singleton_le_iff_mem _ _).mpr hv)
      rw [hτ]
      exact AffineSubspace.direction_le (affineSpan_mono ℝ hF.subset)
    · rw [Submodule.finrank_sup_span_singleton hvτ, hτ, direction_affineSpan,
        direction_affineSpan]
      exact hd
  refine ((σ.sweep n hn).mem_boundaryFacets _).mpr ⟨_, hF', _, hd',
    (σ.sweep n hn).eq_boundaryFacet_of_contract υ hF' hd' hl' hv' hpos ?_⟩
  exact σ.side_contract τ n hn hnτ hvτ _ hdir (σ.contract_boundaryFacet hF hne hd hl hv hpos)

/-- Reversing the sweep of a signed boundary facet gives a signed facet of the swept cell. -/
theorem reverse_sweep_mem_boundaryFacets_sweep (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) {τ : OrientedCell h (k + 2)}
    (hτ : τ ∈ σ.boundaryFacets) :
    (τ.sweep n (σ.notMem_direction_of_mem_boundaryFacets hτ hn)).reverse ∈
      (σ.sweep n hn).boundaryFacets := by
  obtain ⟨F, hF, hne, hd, rfl⟩ := (σ.mem_boundaryFacets τ).mp hτ
  exact σ.boundaryFacet_sweep_side n hn hF hne hd _

/-- Every facet of a transverse sweep is indexed once, by the base or by a
boundary facet of the original cell. -/
def boundaryFacetsSweepEquiv (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) :
    (Unit ⊕ σ.boundaryFacets) ≃ (σ.sweep n hn).boundaryFacets :=
  haveI := h.finiteDimensional
  ((Equiv.sumCongr (Equiv.refl Unit) σ.boundaryFacetsEquiv).trans
    (Set.sweepFacetsEquiv σ.carrier (i n) σ.nonempty
      (by simpa only [direction_affineSpan] using hn))).trans
    ((Equiv.subtypeEquivRight (fun _ => by
      have hd := congrArg (fun P : Set V => finrank ℝ (vectorSpan ℝ P)) (σ.sweep_carrier n hn)
      simp only [hd, sweep_carrier])).trans
      (σ.sweep n hn).boundaryFacetsEquiv.symm)

/-- The left index of the sweep facet equivalence gives the reversed base. -/
@[simp]
theorem coe_boundaryFacetsSweepEquiv_inl (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (u : Unit) :
    (σ.boundaryFacetsSweepEquiv n hn (.inl u)).val = σ.reverse := by
  cases u
  let τ : (σ.sweep n hn).boundaryFacets := ⟨σ.reverse, σ.reverse_mem_boundaryFacets_sweep n hn⟩
  suffices he : σ.boundaryFacetsSweepEquiv n hn (.inl ()) = τ from congrArg Subtype.val he
  apply (σ.sweep n hn).boundaryFacetsEquiv.injective
  apply Subtype.ext
  simp [boundaryFacetsSweepEquiv, τ]

/-- The right indices give the reversed sweeps of the original signed facets. -/
@[simp]
theorem coe_boundaryFacetsSweepEquiv_inr (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (τ : σ.boundaryFacets) :
    (σ.boundaryFacetsSweepEquiv n hn (.inr τ)).val =
      (τ.val.sweep n (σ.notMem_direction_of_mem_boundaryFacets τ.property hn)).reverse := by
  let υ : (σ.sweep n hn).boundaryFacets :=
    ⟨_, σ.reverse_sweep_mem_boundaryFacets_sweep n hn τ.property⟩
  suffices he : σ.boundaryFacetsSweepEquiv n hn (.inr τ) = υ from congrArg Subtype.val he
  apply (σ.sweep n hn).boundaryFacetsEquiv.injective
  apply Subtype.ext
  simp [boundaryFacetsSweepEquiv, υ]

/-- The signed boundary facets of a transverse sweep are the reversed base and the
reversed sweeps of the original signed boundary facets. -/
theorem mem_boundaryFacets_sweep_iff (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (υ : OrientedCell h (k + 1)) :
    υ ∈ (σ.sweep n hn).boundaryFacets ↔ υ = σ.reverse ∨
      ∃ (τ : OrientedCell h (k + 2)) (hτ : τ ∈ σ.boundaryFacets),
        υ = (τ.sweep n (σ.notMem_direction_of_mem_boundaryFacets hτ hn)).reverse := by
  constructor
  · intro hυ
    obtain ⟨u | τ, hu⟩ := (σ.boundaryFacetsSweepEquiv n hn).surjective ⟨υ, hυ⟩
    · exact Or.inl ((congrArg Subtype.val hu).symm.trans
        (σ.coe_boundaryFacetsSweepEquiv_inl n hn u))
    · exact Or.inr ⟨τ.val, τ.property, (congrArg Subtype.val hu).symm.trans
        (σ.coe_boundaryFacetsSweepEquiv_inr n hn τ)⟩
  · rintro (rfl | ⟨τ, hτ, rfl⟩)
    · exact σ.reverse_mem_boundaryFacets_sweep n hn
    · exact σ.reverse_sweep_mem_boundaryFacets_sweep n hn hτ

variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- A transverse cell's signed boundary is a transverse cochain in the same direction. -/
theorem cellCoboundary_mem_transverseSubmodule (σ : OrientedCell h k) {v : V}
    (hv : v ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    σ.cellCoboundary (R := R) c ∈ PolyhedralCochain.transverseSubmodule v := by
  rw [cellCoboundary_apply]
  exact Submodule.sum_mem _ fun τ hτ => PolyhedralCochain.mk_mem_transverseSubmodule v τ
    (σ.notMem_direction_of_mem_boundaryFacets hτ hv) c

/-- Sweeping the signed boundary of a transverse cell sums the swept facets,
with the signed orientation inherited from the boundary. -/
theorem sweep_cellCoboundary (σ : OrientedCell h k) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    PolyhedralCochain.sweep n
        ⟨σ.cellCoboundary (R := R) c, σ.cellCoboundary_mem_transverseSubmodule hn c⟩ =
      ∑ τ : σ.boundaryFacets, PolyhedralCochain.mk
        (τ.val.sweep n (σ.notMem_direction_of_mem_boundaryFacets τ.property hn)) c := by
  classical
  have he : (⟨σ.cellCoboundary (R := R) c, σ.cellCoboundary_mem_transverseSubmodule hn c⟩ :
      PolyhedralCochain.transverseSubmodule (i n)) =
      ∑ τ : σ.boundaryFacets, ⟨PolyhedralCochain.mk τ.val c,
        PolyhedralCochain.mk_mem_transverseSubmodule (i n) τ.val
          (σ.notMem_direction_of_mem_boundaryFacets τ.property hn) c⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, cellCoboundary_apply, Finset.univ_eq_attach,
      ← Finset.sum_attach σ.boundaryFacets]
  rw [he, map_sum]
  apply Finset.sum_congr rfl
  intro τ _
  exact PolyhedralCochain.sweep_mk n τ.val _ c

/-- The boundary of a swept generator is the negative of the generator minus
the sweep of its boundary. -/
theorem cellCoboundary_sweep (σ : OrientedCell h (k + 1)) (n : N)
    (hn : i n ∉ (affineSpan ℝ σ.carrier).direction) (c : E) :
    (σ.sweep n hn).cellCoboundary (R := R) c =
      -PolyhedralCochain.mk σ c - PolyhedralCochain.sweep n
        ⟨σ.cellCoboundary c, σ.cellCoboundary_mem_transverseSubmodule hn c⟩ := by
  classical
  rw [cellCoboundary_apply, ← Finset.sum_attach (σ.sweep n hn).boundaryFacets,
    ← Finset.univ_eq_attach, ← Equiv.sum_comp (σ.boundaryFacetsSweepEquiv n hn),
    Fintype.sum_sum_type, σ.sweep_cellCoboundary n hn c]
  simp [PolyhedralCochain.mk_reverse, Finset.sum_neg_distrib, sub_eq_add_neg]

end TauCeti.OrientedCell

namespace TauCeti.PolyhedralCochain

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {R E ι : Type*} [Ring R] [AddCommGroup E] [Module R E] [Fintype ι]

/-- The boundary of a finite transverse presentation is a transverse cochain in the same
direction. -/
theorem ofFinsupp_coboundaryPresentation_sum_mem_transverseSubmodule
    (σ : ι → OrientedCell h k) {v : V}
    (hv : ∀ j, v ∉ (affineSpan ℝ (σ j).carrier).direction) (c : ι → E) :
    ofFinsupp (R := R) (coboundaryPresentation (R := R) (∑ j, Finsupp.single (σ j) (c j))) ∈
      transverseSubmodule v := by
  simp only [ofFinsupp_coboundaryPresentation, map_sum, Finsupp.lsum_single]
  exact Submodule.sum_mem _ fun j _ => (σ j).cellCoboundary_mem_transverseSubmodule (hv j) (c j)

/-- The boundary of a swept finite transverse presentation represents the negative of
the source cochain minus the sweep of its boundary cochain. -/
theorem ofFinsupp_coboundaryPresentation_sum_sweep
    (n : N) (σ : ι → OrientedCell h (k + 1))
    (hn : ∀ j, i n ∉ (affineSpan ℝ (σ j).carrier).direction) (c : ι → E) :
    ofFinsupp (R := R)
        (coboundaryPresentation (R := R) (∑ j, Finsupp.single ((σ j).sweep n (hn j)) (c j))) =
      -(∑ j, mk (σ j) (c j)) - sweep n
        ⟨ofFinsupp (R := R) (coboundaryPresentation (R := R) (∑ j, Finsupp.single (σ j) (c j))),
          ofFinsupp_coboundaryPresentation_sum_mem_transverseSubmodule σ hn c⟩ := by
  classical
  let d : ι → transverseSubmodule (R := R) (h := h) (E := E) (k := k + 2) (i n) :=
    fun j => ⟨(σ j).cellCoboundary (c j), (σ j).cellCoboundary_mem_transverseSubmodule (hn j) (c j)⟩
  have hd : (∑ j, d j) =
      ⟨_, ofFinsupp_coboundaryPresentation_sum_mem_transverseSubmodule σ hn c⟩ := by
    apply Subtype.ext
    simp only [Submodule.coe_sum, d, ofFinsupp_coboundaryPresentation, map_sum,
      Finsupp.lsum_single]
  calc
    _ = ∑ j, ((σ j).sweep n (hn j)).cellCoboundary (c j) := by
      simp only [ofFinsupp_coboundaryPresentation, map_sum, Finsupp.lsum_single]
    _ = ∑ j, (-mk (σ j) (c j) - sweep n (d j)) :=
      Finset.sum_congr rfl fun j _ => (σ j).cellCoboundary_sweep n (hn j) (c j)
    _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← map_sum, hd]

/-- Sweeping a finite indexed transverse presentation with vanishing boundary cochain
gives a presentation whose boundary represents the negative of the source. -/
theorem ofFinsupp_coboundaryPresentation_sum_sweep_of_eq_zero
    (n : N) (σ : ι → OrientedCell h (k + 1))
    (hn : ∀ j, i n ∉ (affineSpan ℝ (σ j).carrier).direction) (c : ι → E)
    (hclosed : ofFinsupp (R := R)
      (coboundaryPresentation (R := R) (∑ j, Finsupp.single (σ j) (c j))) = 0) :
    ofFinsupp (R := R)
        (coboundaryPresentation (R := R) (∑ j, Finsupp.single ((σ j).sweep n (hn j)) (c j))) =
      -∑ j, mk (σ j) (c j) := by
  rw [ofFinsupp_coboundaryPresentation_sum_sweep n σ hn c, sub_eq_self]
  exact (congrArg (sweep n) (Subtype.ext hclosed)).trans (map_zero _)

end TauCeti.PolyhedralCochain
