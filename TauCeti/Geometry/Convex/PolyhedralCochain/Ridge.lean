/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Convex.PolyhedralCochain.Boundary
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Polyhedron.Face.Ridge
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Cancellation at polyhedral ridges

Each ridge of a signed boundary facet occurs with the opposite orientation in the
boundary of a unique other facet. Evaluating the two orientations on a frame
exchanges the two outward displacement vectors, so their signs are opposite.
Pairing the two incidences proves that the signed facet sum of a boundary
presentation represents zero as a polyhedral cochain. The cancellation applies
to arbitrary coefficient modules, including those with two-torsion.

## Attribution

Adapted from `Mei/Geometry/Convex/PolyhedralCochain/Ridge.lean`,
`Mei/Geometry/Convex/PolyhedralCochain/SquareZero.lean` and
`Mei/Analysis/Convex/Exposed/Ridge.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original authors: Claude and Codex. Original copyright: Mei contributors.
-/

public section

open Module Set

namespace TauCeti.OrientedCell

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}

private theorem exists_ridge_displacement (σ : OrientedCell h k)
    {τ υ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets) (hυ : υ ∈ σ.boundaryFacets)
    {r : OrientedCell h (k + 2)} (hr : r ∈ τ.boundaryFacets)
    (hc : r.carrier = τ.carrier ∩ υ.carrier) :
    ∃ v : V,
      (∀ a : Fin (k + 1) → V,
        r.orientation.evalSign (Matrix.vecCons v a) = -τ.orientation.evalSign a) ∧
      (∀ u : Fin k → V,
        υ.orientation.evalSign (Matrix.vecCons v u) = -σ.orientation.evalSign u) := by
  have hτsub : τ.carrier ⊆ σ.carrier :=
    (σ.isExposed_of_mem_boundaryFacets hτ).subset
  have hnot : ¬ τ.carrier ⊆ υ.carrier := by
    intro hsub
    have he := hc.trans (Set.inter_eq_left.mpr hsub)
    have hrank := r.finrank_vectorSpan_add
    have ht := τ.finrank_vectorSpan_add
    rw [he] at hrank
    omega
  obtain ⟨x, hx, hxυ⟩ := Set.not_subset.mp hnot
  obtain ⟨z, hz⟩ := r.nonempty
  have hzτ := (hc ▸ hz).1
  have hzυ := (hc ▸ hz).2
  have hxmiss : x ∉ r.carrier := fun hx' => hxυ (hc ▸ hx').2
  obtain ⟨F, hF, hneF, hdF, rfl⟩ := (σ.mem_boundaryFacets υ).mp hυ
  obtain ⟨Q, hQ, hneQ, hdQ, rfl⟩ := (τ.mem_boundaryFacets r).mp hr
  simp only [boundaryFacet_carrier] at hzυ hz hxυ hxmiss
  obtain ⟨l, hl⟩ : ∃ l : V →L[ℝ] ℝ, F = l.toExposed σ.carrier := hF hneF
  obtain ⟨m, hm⟩ : ∃ m : V →L[ℝ] ℝ, Q = m.toExposed τ.carrier := hQ hneQ
  refine ⟨z - x, τ.evalSign_boundaryFacet_vecCons hQ hneQ hdQ hm ?_
    (m.apply_sub_pos_of_notMem_toExposed hx (hm ▸ hxmiss) (hm ▸ hz)),
    σ.evalSign_boundaryFacet_vecCons hF hneF hdF hl ?_
    (l.apply_sub_pos_of_notMem_toExposed (hτsub hx) (hl ▸ hxυ) (hl ▸ hzυ))⟩
  · exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ _ hzτ) (subset_affineSpan ℝ _ hx)
  · exact AffineSubspace.vsub_mem_direction
      (subset_affineSpan ℝ _ (hτsub hzτ)) (subset_affineSpan ℝ _ (hτsub hx))

/-- The ridge common to two signed boundary facets occurs with opposite signs in
their boundaries. -/
theorem reverse_mem_boundaryFacets_of_carrier_eq_inter (σ : OrientedCell h k)
    {τ υ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets) (hυ : υ ∈ σ.boundaryFacets)
    {r : OrientedCell h (k + 2)} (hr : r ∈ τ.boundaryFacets)
    (hc : r.carrier = τ.carrier ∩ υ.carrier) :
    r.reverse ∈ υ.boundaryFacets := by
  have hF : IsExposed ℝ σ.carrier τ.carrier :=
    σ.isExposed_of_mem_boundaryFacets hτ
  have hGsub : υ.carrier ⊆ σ.carrier :=
    (σ.isExposed_of_mem_boundaryFacets hυ).subset
  have hQ : IsExposed ℝ υ.carrier r.carrier := hc ▸ hF.inter_of_subset hGsub
  have hd : finrank ℝ (vectorSpan ℝ r.carrier) + 1 = finrank ℝ (vectorSpan ℝ υ.carrier) := by
    have := r.finrank_vectorSpan_add
    have := υ.finrank_vectorSpan_add
    omega
  let s := υ.boundaryFacet hQ r.nonempty hd
  have hs : s ∈ υ.boundaryFacets := υ.boundaryFacet_mem_boundaryFacets hQ r.nonempty hd
  have hsr : s.carrier = r.carrier := υ.boundaryFacet_carrier hQ r.nonempty hd
  obtain ⟨v, hrv, hυv⟩ := σ.exists_ridge_displacement hτ hυ hr hc
  obtain ⟨w, hsw, hτw⟩ := σ.exists_ridge_displacement hυ hτ hs
    (by rw [hsr, hc, inter_comm])
  rcases s.eq_or_eq_reverse_of_carrier_eq r hsr with he | he
  · -- The two outward frames induce the same sign from the parent, but swapping
    -- their first two vectors changes the sign if their ridge orientations agree.
    obtain ⟨u, hu⟩ : ∃ u, σ.orientation.someVector u ≠ 0 :=
      DFunLike.ne_iff.mp σ.orientation.someVector_ne_zero
    have hswap := congrArg (fun (f : V [⋀^Fin k]→ₗ[ℝ] ℝ) => f u)
      (AlternatingMap.curryLeft_curryLeft_eq_neg r.orientation.someVector v w)
    simp only [AlternatingMap.curryLeft_apply_apply, neg_apply] at hswap
    have hsigne : r.orientation.evalSign (Matrix.vecCons v (Matrix.vecCons w u)) =
        -r.orientation.evalSign (Matrix.vecCons w (Matrix.vecCons v u)) := by
      rw [← Ray.someVector_ray r.orientation,
        Ray.evalSign_rayOfNeZero, Ray.evalSign_rayOfNeZero]
      simpa only [Left.sign_neg] using congrArg (SignType.sign : ℝ → SignType) hswap
    have hsw' := hsw (Matrix.vecCons v u)
    rw [he] at hsw'
    rw [hrv, hτw, hsw', hυv] at hsigne
    have hne : σ.orientation.evalSign u ≠ 0 := by
      rwa [← Ray.someVector_ray σ.orientation, Ray.evalSign_rayOfNeZero,
        ne_eq, sign_eq_zero_iff]
    cases heval : σ.orientation.evalSign u <;> simp_all
  · exact he ▸ hs

/-- A distinct signed boundary facet containing a given ridge carries that ridge with
the opposite orientation. -/
theorem reverse_mem_boundaryFacets_of_subset (σ : OrientedCell h k)
    {τ υ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets)
    (hυ : υ ∈ σ.boundaryFacets) (hne : τ ≠ υ)
    {r : OrientedCell h (k + 2)} (hr : r ∈ τ.boundaryFacets) (hsub : r.carrier ⊆ υ.carrier) :
    r.reverse ∈ υ.boundaryFacets := by
  have := h.finiteDimensional
  have hF : IsExposed ℝ σ.carrier τ.carrier :=
    σ.isExposed_of_mem_boundaryFacets hτ
  have hG : IsExposed ℝ σ.carrier υ.carrier :=
    σ.isExposed_of_mem_boundaryFacets hυ
  have hQ : IsExposed ℝ τ.carrier r.carrier :=
    τ.isExposed_of_mem_boundaryFacets hr
  have hne' : τ.carrier ≠ υ.carrier := fun he => hne
    (σ.carrier_injOn_boundaryFacets hτ hυ he)
  have he := hF.inter_eq_of_common_facet hG hQ r.nonempty hsub hne'
    (by have := τ.finrank_vectorSpan_add; have := υ.finrank_vectorSpan_add; omega)
    (by have := τ.finrank_vectorSpan_add; have := r.finrank_vectorSpan_add; omega)
  exact σ.reverse_mem_boundaryFacets_of_carrier_eq_inter hτ hυ hr he.symm

/-- Every ridge of a signed boundary facet occurs with reversed orientation in
the boundary of exactly one other facet. -/
theorem existsUnique_reverse_mem_boundaryFacets (σ : OrientedCell h k)
    {τ : OrientedCell h (k + 1)} (hτ : τ ∈ σ.boundaryFacets)
    {r : OrientedCell h (k + 2)} (hr : r ∈ τ.boundaryFacets) :
    ∃! υ : OrientedCell h (k + 1),
      υ ∈ σ.boundaryFacets ∧ υ ≠ τ ∧ r.reverse ∈ υ.boundaryFacets := by
  have := h.finiteDimensional
  have hF : IsExposed ℝ σ.carrier τ.carrier :=
    σ.isExposed_of_mem_boundaryFacets hτ
  have hQ : IsExposed ℝ τ.carrier r.carrier :=
    τ.isExposed_of_mem_boundaryFacets hr
  obtain ⟨G, hG, hdG, hneG, hGQ⟩ := hF.exists_second_facet_at_ridge hQ
    σ.rational.isConvexPolyhedron r.nonempty
    (by have := σ.finrank_vectorSpan_add; have := τ.finrank_vectorSpan_add; omega)
    (by have := τ.finrank_vectorSpan_add; have := r.finrank_vectorSpan_add; omega)
  have hGn : G.Nonempty := r.nonempty.mono (hGQ ▸ inter_subset_right)
  let υ := σ.boundaryFacet hG hGn hdG
  have hυ : υ ∈ σ.boundaryFacets := σ.boundaryFacet_mem_boundaryFacets hG hGn hdG
  have hυc : υ.carrier = G := σ.boundaryFacet_carrier hG hGn hdG
  have hne : υ ≠ τ := fun he => hneG (hυc.symm.trans (congrArg carrier he))
  have hrυ := σ.reverse_mem_boundaryFacets_of_carrier_eq_inter hτ hυ hr (by rw [hυc, hGQ])
  refine ⟨υ, ⟨hυ, hne, hrυ⟩, fun η ⟨hη, _, hrη⟩ => ?_⟩
  by_contra hηυ
  have hsub : r.carrier ⊆ η.carrier := by
    rw [← reverse_carrier]
    exact (η.isExposed_of_mem_boundaryFacets hrη).subset
  -- A third facet would carry both orientations of the same exposed face.
  have hrr := σ.reverse_mem_boundaryFacets_of_subset hυ hη (Ne.symm hηυ) hrυ
    (by simpa only [reverse_carrier] using hsub)
  rw [reverse_reverse] at hrr
  exact r.reverse_ne_self (η.carrier_injOn_boundaryFacets hrη hrr r.reverse_carrier)

/-- The iterated signed facet sum cancels for any additive-group-valued function
that changes sign under reversal. -/
theorem sum_boundaryFacets_boundaryFacets_eq_zero (σ : OrientedCell h k)
    {A : Type*} [AddCommGroup A] (f : OrientedCell h (k + 2) → A)
    (hf : ∀ r, f r.reverse = -f r) :
    (∑ τ ∈ σ.boundaryFacets, ∑ r ∈ τ.boundaryFacets, f r) = 0 := by
  classical
  rw [Finset.sum_sigma']
  let partner (p : Σ _ : OrientedCell h (k + 1), OrientedCell h (k + 2))
      (hp : p ∈ σ.boundaryFacets.sigma boundaryFacets) :=
    σ.existsUnique_reverse_mem_boundaryFacets (Finset.mem_sigma.mp hp).1
      (Finset.mem_sigma.mp hp).2
  let other p hp := (partner p hp).exists.choose
  have hother (p) (hp) : other p hp ∈ σ.boundaryFacets ∧ other p hp ≠ p.1 ∧
      p.2.reverse ∈ (other p hp).boundaryFacets := (partner p hp).exists.choose_spec
  let swap p hp := (⟨other p hp, p.2.reverse⟩ :
    Σ _ : OrientedCell h (k + 1), OrientedCell h (k + 2))
  have hmem p hp : swap p hp ∈ σ.boundaryFacets.sigma boundaryFacets :=
    Finset.mem_sigma.mpr ⟨(hother p hp).1, (hother p hp).2.2⟩
  refine Finset.sum_involution swap (fun p _ => ?_) (fun p hp _ he => ?_) hmem (fun p hp => ?_)
  · simp only [swap, hf, add_neg_cancel]
  · exact (hother p hp).2.1 (congrArg Sigma.fst he)
  · apply Sigma.ext
    · exact (partner (swap p hp) (hmem p hp)).unique
        (hother (swap p hp) (hmem p hp))
        ⟨(Finset.mem_sigma.mp hp).1, (hother p hp).2.1.symm, by
          simpa only [swap, reverse_reverse] using (Finset.mem_sigma.mp hp).2⟩
    · exact heq_of_eq p.2.reverse_reverse

end TauCeti.OrientedCell

namespace TauCeti.PolyhedralCochain

variable {N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {h : Toric.IsIntegralLattice i} {k : ℕ}
  {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]

/-- Taking the signed boundary twice gives a presentation of zero in polyhedral
cochains. Each ridge cancels with the same ridge carrying the opposite orientation. -/
@[simp]
theorem ofFinsupp_coboundaryPresentation_coboundaryPresentation (x : OrientedCell h k →₀ E) :
    ofFinsupp (R := R) (coboundaryPresentation (R := R) (coboundaryPresentation (R := R) x)) =
      0 := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  | single σ c =>
    simp only [coboundaryPresentation_single, map_sum, ofFinsupp_single]
    exact σ.sum_boundaryFacets_boundaryFacets_eq_zero (fun r => mk r c) (fun r => mk_reverse r c)

end TauCeti.PolyhedralCochain
