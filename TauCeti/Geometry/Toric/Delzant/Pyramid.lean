/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure
public import TauCeti.Geometry.Toric.Delzant.Edge

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Topology
import TauCeti.MeasureTheory.Measure.Lebesgue.Weighted.Orthant

/-!
# Pyramid decompositions of polytopes

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a bounded polyhedron, for instance a Delzant
polytope, and `x₀` a point lying on none of its facets, so that `d j = ⟨x₀, u j⟩ - c j > 0` for
every `j`. The *pyramid* over the facet
`F j = {x ∈ Δ | ⟨x, u j⟩ = c j}` with apex `x₀` is the union of the segments from `x₀` to the points
of `F j`, Mathlib's `convexJoin ℝ {x₀} (F j)`. This file cuts `Δ` into these pyramids and computes
their volumes for polygons. This is the pyramid formula for the volume of a polytope, from which
the volume of a Delzant polygon is read off its edges.

**The pyramids.** In the gauge coordinates `g j y = ⟨x₀ - y, u j⟩ / d j` the polytope is
`{y | g j y ≤ 1 for every j}`, and the facet `F j` is where moreover `g j y = 1`. A point `y` of
the segment from `x₀` to a point of `F j` has `g j y` equal to its parameter along the segment and
`g k y` at most this parameter. Conversely a point of `Δ` at which `g j` is the largest gauge
coordinate lies on the segment from `x₀` to the point `x₀ + (g j y)⁻¹ (y - x₀)` of `F j`, or is `x₀`
itself when the largest gauge coordinate is not positive, since `Δ` is bounded. So the pyramid
over a nonempty facet `F j` is the set of points of `Δ` at which `g j` is the largest gauge
coordinate (`TauCeti.Toric.mem_convexJoin_facetFace_iff`).

**The decomposition.** Every point of `Δ` has a largest gauge coordinate, so the pyramids cover
`Δ`. Two pyramids over distinct facets `j ≠ k` meet inside the affine hyperplane `g j = g k`
through `x₀`: the functional `g j - g k` is not zero when the facet `j` has a point lying on no
other facet, as every facet of a Delzant polytope does. Hence the pyramids overlap in a null set
for the lattice-normalized measure, and `vol(Δ) = ∑ j, vol(pyramid over F j)`
(`TauCeti.Toric.dualMeasure_facetPolyhedron_eq_sum_dualMeasure_convexJoin`).

**Polygons.** In rank two the facet `F j` through a vertex `v`, at which the facets `j` and `m`
meet, is the edge `[v, w]` from `v` to the other end `w = v + t ε_m` of the edge leaving `v` off
the facet `m` (`TauCeti.Toric.IsDelzant.edgeEnd`), with lattice length
`t = ⟨w, u m⟩ - c m > 0`. The pyramid over `F j` is then the triangle with vertices `x₀`, `v` and
`w`. In the coordinates `(⟨·, u j⟩, ⟨·, u m⟩)`, which carry the lattice-normalized measure to
Lebesgue measure since `u j` and `u m` form a basis of the lattice, it is the image of the standard
triangle under an affine map with determinant `(c j - ⟨x₀, u j⟩) t`. So its area is
`|⟨x₀, u j⟩ - c j| t / 2` (`TauCeti.Toric.IsDelzant.dualMeasure_convexJoin_facetFace`): half the
lattice length of the edge times the lattice distance of the apex from its line.

## Main results

* `TauCeti.Toric.mem_convexJoin_facetFace_iff`: the pyramid over a facet is the set of points of
  the polyhedron at which the gauge coordinate of that facet is the largest.
* `TauCeti.Toric.dualMeasure_facetPolyhedron_eq_sum_dualMeasure_convexJoin`: the volume of a
  bounded polyhedron whose facets each have a point on no other facet is the sum of the volumes of
  the pyramids over its facets.
* `TauCeti.Toric.IsSmoothVertex.activeSet_eq_pair`: in rank two, exactly two facets pass through a
  smooth vertex.
* `TauCeti.Toric.IsDelzant.dualMeasure_convexJoin_facetFace`: in rank two, the pyramid over an
  edge of lattice length `t`, with apex at lattice distance `d` from the line of the edge, has area
  `d t / 2`.

## References

* A. Barvinok, *Integer Points in Polyhedra*, Zurich Lectures in Advanced Mathematics, European
  Mathematical Society, 2008, Section 5 (the pyramid decomposition and volumes of polytopes).
* W. Fulton, *Introduction to Toric Varieties*, Annals of Mathematics Studies 131, Princeton
  University Press, 1993, Section 5.3 (the volume of a polytope from its facets).
-/

public section

noncomputable section

open MeasureTheory Module Set
open scoped ENNReal

namespace TauCeti.Toric

variable {ι N V : Type*} [AddCommGroup N] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {i : N →+ V} {u : ι → N} {c : ι → ℝ} {x₀ y : StrongDual ℝ V}

/-! ### Gauge coordinates -/

/-- For `c k < ⟨x₀, u k⟩`, the constraint `c k ≤ ⟨y, u k⟩` says that the gauge coordinate
`⟨x₀ - y, u k⟩ / (⟨x₀, u k⟩ - c k)` is at most one. -/
private theorem le_apply_iff_div_le_one {k : ι} (hk : c k < x₀ (i (u k))) :
    c k ≤ y (i (u k)) ↔ (x₀ - y) (i (u k)) / (x₀ (i (u k)) - c k) ≤ 1 := by
  rw [div_le_one (sub_pos.2 hk), sub_apply]
  constructor <;> intro h <;> linarith

/-- A bounded polyhedron containing `x₀` contains no ray from `x₀`: if every constraint is
nondecreasing from `x₀` towards `y`, then `y = x₀`. -/
private theorem eq_of_forall_apply_sub_le_zero (hb : Bornology.IsBounded (facetPolyhedron i u c))
    (hx₀ : x₀ ∈ facetPolyhedron i u c) (hy : ∀ k, (x₀ - y) (i (u k)) ≤ 0) : y = x₀ := by
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.1 hb
  -- Every point `x₀ + t (y - x₀)`, `t ≥ 0`, lies in the polyhedron.
  have hray (t : ℝ) (ht : 0 ≤ t) : x₀ + t • (y - x₀) ∈ facetPolyhedron i u c := by
    refine mem_facetPolyhedron.2 fun k ↦ ?_
    have h0 := mem_facetPolyhedron.1 hx₀ k
    have h1 := hy k
    simp only [sub_apply] at h1
    simp only [add_apply, smul_apply, sub_apply, smul_eq_mul]
    nlinarith
  by_contra hne
  have hpos : 0 < ‖y - x₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set t := (R + ‖x₀‖ + 1) / ‖y - x₀‖
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ hx₀)
  have ht : 0 ≤ t := div_nonneg (by linarith [norm_nonneg x₀]) hpos.le
  have h1 := hR _ (hray t ht)
  have h2 : ‖t • (y - x₀)‖ ≤ ‖x₀ + t • (y - x₀)‖ + ‖x₀‖ := by
    simpa using norm_sub_le (x₀ + t • (y - x₀)) x₀
  rw [norm_smul, Real.norm_of_nonneg ht, div_mul_cancel₀ _ hpos.ne'] at h2
  linarith

/-- The pyramid with apex `x₀` over the segment `[v, w]` is the image of the standard triangle
`{z ≥ 0, z 0 + z 1 ≤ 1}` under `z ↦ x₀ + z 0 (v - x₀) + z 1 (w - x₀)`. -/
private theorem convexJoin_segment_eq_image (x₀ v w : StrongDual ℝ V) :
    convexJoin ℝ {x₀} (segment ℝ v w) =
      (fun z : Fin 2 → ℝ ↦ x₀ + z 0 • (v - x₀) + z 1 • (w - x₀)) ''
        {z | (∀ k, 0 ≤ z k) ∧ ∑ k, 1 * z k ≤ 1} := by
  ext y
  rw [convexJoin_singleton_left, mem_iUnion₂]
  constructor
  · rintro ⟨p, ⟨a', b', ha', hb', hab', rfl⟩, ⟨a, b, ha, hb, hab, rfl⟩⟩
    refine ⟨![b * a', b * b'], ⟨fun k ↦ ?_, ?_⟩, ?_⟩
    · fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one] <;> positivity
    · simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
      nlinarith
    · obtain rfl : a = 1 - b := by linarith
      obtain rfl : a' = 1 - b' := by linarith
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      module
  · rintro ⟨z, ⟨hz0, hz1⟩, rfl⟩
    simp only [Fin.sum_univ_two, one_mul] at hz1
    have h0 := hz0 0
    have h1 := hz0 1
    rcases (add_nonneg h0 h1).eq_or_lt with hs | hs
    · -- The apex itself.
      obtain ⟨hz0', hz1'⟩ : z 0 = 0 ∧ z 1 = 0 := ⟨by linarith, by linarith⟩
      refine ⟨v, left_mem_segment ℝ v w, ?_⟩
      simp only [hz0', hz1', zero_smul, add_zero]
      exact left_mem_segment ℝ x₀ v
    · -- The point `x₀ + s (p - x₀)` for `s = z 0 + z 1` and `p` on the segment `[v, w]`.
      set s := z 0 + z 1
      refine ⟨(z 0 / s) • v + (z 1 / s) • w,
        ⟨z 0 / s, z 1 / s, div_nonneg h0 hs.le, div_nonneg h1 hs.le,
          by rw [← add_div, div_self hs.ne'], rfl⟩,
        ⟨1 - s, s, by linarith, hs.le, by ring, ?_⟩⟩
      rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hs.ne', mul_div_cancel₀ _ hs.ne']
      simp only [s]
      module

/-- At a smooth vertex `y` in a lattice of rank two, the facets through `y` are exactly two: any
two distinct facets `j` and `m` through `y`. -/
theorem IsSmoothVertex.activeSet_eq_pair (hx : IsSmoothVertex i u c y)
    (hn : finrank ℤ N = 2) {j m : ι} (hj : j ∈ activeSet (facetPairing i u) c y)
    (hm : m ∈ activeSet (facetPairing i u) c y) (hjm : j ≠ m) :
    activeSet (facetPairing i u) c y = {j, m} :=
  (eq_of_subset_of_ncard_le (insert_subset hj (singleton_subset_iff.2 hm))
    (by rw [hx.ncard_activeSet, hn, ncard_pair hjm])
    (finite_of_ncard_ne_zero (by rw [hx.ncard_activeSet, hn]; norm_num))).symm

/-! ### The pyramid decomposition -/

/-- **The pyramid over a facet.** Let `x₀` lie on none of the facets of a bounded polyhedron `Δ`,
and write `g k y = ⟨x₀ - y, u k⟩ / (⟨x₀, u k⟩ - c k)` for the gauge coordinates, so that `Δ` is the
set where every `g k` is at most one. If the facet `j` is nonempty, the union of the segments from
`x₀` to its points is the set of points of `Δ` at which `g j` is the largest gauge coordinate. -/
theorem mem_convexJoin_facetFace_iff (hb : Bornology.IsBounded (facetPolyhedron i u c))
    (hx₀ : ∀ k, c k < x₀ (i (u k))) {j : ι} (hj : (facetFace i u c {j}).Nonempty) :
    y ∈ convexJoin ℝ {x₀} (facetFace i u c {j}) ↔ y ∈ facetPolyhedron i u c ∧
      ∀ k, (x₀ - y) (i (u k)) / (x₀ (i (u k)) - c k) ≤
        (x₀ - y) (i (u j)) / (x₀ (i (u j)) - c j) := by
  have hx₀P : x₀ ∈ facetPolyhedron i u c := mem_facetPolyhedron.2 fun k ↦ (hx₀ k).le
  have hd (k : ι) : x₀ (i (u k)) - c k ≠ 0 := (sub_pos.2 (hx₀ k)).ne'
  rw [convexJoin_singleton_left, mem_iUnion₂]
  constructor
  · -- On the segment `x₀ + θ (p - x₀)`, `g k = θ g k p ≤ θ`, with equality for `k = j`.
    rintro ⟨p, hp, hy⟩
    rw [segment_eq_image', mem_image] at hy
    obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
    have hpP := facetFace_subset_facetPolyhedron _ hp
    have hpj : p (i (u j)) = c j := (mem_facetFace.1 hp).2 j rfl
    have hsub : x₀ - (x₀ + θ • (p - x₀)) = θ • (x₀ - p) := by module
    refine ⟨convex_facetPolyhedron.add_smul_sub_mem hx₀P hpP ⟨hθ0, hθ1⟩, fun k ↦ ?_⟩
    have hk := (le_apply_iff_div_le_one (hx₀ k)).1 (mem_facetPolyhedron.1 hpP k)
    simp only [hsub, smul_apply, smul_eq_mul, mul_div_assoc,
      sub_apply, hpj, div_self (hd j), mul_one] at hk ⊢
    exact mul_le_of_le_one_right hθ0 hk
  · rintro ⟨hyP, hmax⟩
    set s := (x₀ - y) (i (u j)) / (x₀ (i (u j)) - c j)
    obtain ⟨q, hqF⟩ := hj
    rcases le_or_gt s 0 with hs | hs
    · -- If every gauge coordinate is at most zero, the ray from `x₀` through `y` stays in `Δ`, so
      -- `y = x₀`.
      have hy : y = x₀ := eq_of_forall_apply_sub_le_zero hb hx₀P fun k ↦ by
        by_contra h
        linarith [(hmax k).trans hs, div_pos (not_le.1 h) (sub_pos.2 (hx₀ k))]
      exact ⟨q, hqF, hy ▸ left_mem_segment ℝ x₀ q⟩
    · -- Otherwise `y` lies on the segment from `x₀` to `p = x₀ + s⁻¹ (y - x₀)`, a point of the
      -- facet `j`.
      set p := x₀ + s⁻¹ • (y - x₀)
      have hgp (k : ι) : (x₀ - p) (i (u k)) / (x₀ (i (u k)) - c k) =
          s⁻¹ * ((x₀ - y) (i (u k)) / (x₀ (i (u k)) - c k)) := by
        have : x₀ - p = s⁻¹ • (x₀ - y) := by simp only [p]; module
        rw [this, smul_apply, smul_eq_mul, mul_div_assoc]
      have hpP : p ∈ facetPolyhedron i u c := mem_facetPolyhedron.2 fun k ↦ by
        rw [le_apply_iff_div_le_one (hx₀ k), hgp, inv_mul_le_iff₀ hs, mul_one]
        exact hmax k
      have hpj : p (i (u j)) = c j := by
        have h := hgp j
        rw [inv_mul_cancel₀ hs.ne', div_eq_one_iff_eq (hd j), sub_apply] at h
        linarith
      have hs1 : s ≤ 1 := (le_apply_iff_div_le_one (hx₀ j)).1 (mem_facetPolyhedron.1 hyP j)
      refine ⟨p, mem_facetFace.2 ⟨hpP, fun l hl ↦ (mem_singleton_iff.1 hl) ▸ hpj⟩, ?_⟩
      rw [segment_eq_image', mem_image]
      refine ⟨s, ⟨hs.le, hs1⟩, ?_⟩
      simp only [p, add_sub_cancel_left, smul_smul, mul_inv_cancel₀ hs.ne', one_smul,
        add_sub_cancel]

/-- A facet with a point on no other facet is nonempty. -/
private theorem nonempty_facetFace_singleton {j : ι}
    (hj : ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j}) :
    (facetFace i u c {j}).Nonempty :=
  let ⟨q, hqP, hq⟩ := hj
  ⟨q, mem_facetFace.2 ⟨hqP, fun _ hl ↦ mem_activeSet_facetPairing.1 (hq ▸ hl)⟩⟩

variable [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]

/-- Pyramids over distinct facets meet in a null set: they meet inside the affine hyperplane through
`x₀` on which the two gauge coordinates agree, a proper one since the facet `j` has a point on no
other facet. -/
private theorem dualMeasure_convexJoin_inter_eq_zero (hi : IsIntegralLattice i)
    (hb : Bornology.IsBounded (facetPolyhedron i u c))
    (hirr : ∀ j, ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j})
    (hx₀ : ∀ k, c k < x₀ (i (u k))) {j k : ι} (hjk : j ≠ k) :
    hi.dualMeasure (convexJoin ℝ {x₀} (facetFace i u c {j}) ∩
      convexJoin ℝ {x₀} (facetFace i u c {k})) = 0 := by
  have := hi.finiteDimensional
  set φ : StrongDual ℝ V →ₗ[ℝ] ℝ := (x₀ (i (u k)) - c k)⁻¹ • facetPairing i u k -
    (x₀ (i (u j)) - c j)⁻¹ • facetPairing i u j
  have hφ (z : StrongDual ℝ V) : φ z = z (i (u k)) / (x₀ (i (u k)) - c k) -
      z (i (u j)) / (x₀ (i (u j)) - c j) := by
    simp [φ, div_eq_inv_mul]
  -- The functional `g k - g j` is not zero: the facet `j` has a point on no other facet.
  have hφ0 : φ ≠ 0 := by
    intro h
    obtain ⟨q, -, hq⟩ := hirr j
    have hqj : q (i (u j)) = c j := mem_activeSet_facetPairing.1 (hq ▸ mem_singleton j)
    have h0 := hφ (x₀ - q)
    rw [h, LinearMap.zero_apply, sub_apply, sub_apply, hqj, div_self (sub_pos.2 (hx₀ j)).ne',
      eq_comm, sub_eq_zero, div_eq_one_iff_eq (sub_pos.2 (hx₀ k)).ne'] at h0
    have hqk : k ∈ activeSet (facetPairing i u) c q := mem_activeSet_facetPairing.2 (by linarith)
    rw [hq] at hqk
    exact hjk (mem_singleton_iff.1 hqk).symm
  have hA : AffineSubspace.mk' x₀ (LinearMap.ker φ) ≠ ⊤ := fun h ↦ hφ0 (LinearMap.ker_eq_top.1 (by
    simpa only [AffineSubspace.direction_mk', AffineSubspace.direction_top] using
      congrArg AffineSubspace.direction h))
  refine measure_mono_null (fun y hy ↦ ?_) (Measure.addHaar_affineSubspace _ _ hA)
  rw [mem_inter_iff, mem_convexJoin_facetFace_iff hb hx₀ (nonempty_facetFace_singleton (hirr j)),
    mem_convexJoin_facetFace_iff hb hx₀ (nonempty_facetFace_singleton (hirr k))] at hy
  have h1 := hy.1.2 k
  have h2 := hy.2.2 j
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, hφ]
  have hneg (l : ι) : (y - x₀) (i (u l)) = -(x₀ - y) (i (u l)) := by
    rw [← neg_apply, neg_sub]
  rw [hneg, hneg, neg_div, neg_div]
  linarith

/-- **The pyramid decomposition.** Let `Δ` be a bounded polyhedron in an integral lattice, each of
whose facets has a point lying on no other facet, and let `x₀` lie on none of its facets. The volume
of `Δ` is the sum over its facets `F j` of the volumes of the pyramids `convexJoin ℝ {x₀} (F j)`
with apex `x₀`. This applies to every Delzant polytope (`TauCeti.Toric.IsDelzant`). -/
theorem dualMeasure_facetPolyhedron_eq_sum_dualMeasure_convexJoin [Fintype ι] [Nonempty ι]
    (hi : IsIntegralLattice i) (hb : Bornology.IsBounded (facetPolyhedron i u c))
    (hirr : ∀ j, ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j})
    (hx₀ : ∀ k, c k < x₀ (i (u k))) :
    hi.dualMeasure (facetPolyhedron i u c) =
      ∑ j, hi.dualMeasure (convexJoin ℝ {x₀} (facetFace i u c {j})) := by
  have := hi.finiteDimensional
  have hF (j : ι) := nonempty_facetFace_singleton (hirr j)
  -- Every point of `Δ` lies in the pyramid of a facet with the largest gauge coordinate.
  have hcover : facetPolyhedron i u c = ⋃ j, convexJoin ℝ {x₀} (facetFace i u c {j}) := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ
        (fun k ↦ (x₀ - y) (i (u k)) / (x₀ (i (u k)) - c k)) Finset.univ_nonempty
      exact mem_iUnion.2 ⟨j, (mem_convexJoin_facetFace_iff hb hx₀ (hF j)).2
        ⟨hy, fun k ↦ hj k (Finset.mem_univ k)⟩⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hy
      exact ((mem_convexJoin_facetFace_iff hb hx₀ (hF j)).1 hj).1
  -- The pyramids are compact, being convex joins of compact sets.
  have hK (j : ι) : IsCompact (convexJoin ℝ {x₀} (facetFace i u c {j})) :=
    isCompact_singleton.convexJoin ((isCompact_facetPolyhedron_of_isBounded hb).of_isClosed_subset
      (isClosed_facetFace _) (facetFace_subset_facetPolyhedron _))
  rw [hcover,
    measure_iUnion₀ (fun j k hjk ↦ dualMeasure_convexJoin_inter_eq_zero hi hb hirr hx₀ hjk)
      fun j ↦ (hK j).measurableSet.nullMeasurableSet,
    tsum_fintype]

namespace IsDelzant

variable (hΔ : IsDelzant i u c)
include hΔ

/-! ### Polygons -/

/-- **The area of a pyramid over an edge.** Let `v` be a vertex of a Delzant polygon at which the
facets `j` and `m` meet, and let `w` be the other end of the edge leaving `v` off the facet `m`,
which runs along the facet `j` and has lattice length `t = ⟨w, u m⟩ - c m`. For every `x₀`, the
triangle with apex `x₀` over this edge has area `|⟨x₀, u j⟩ - c j| t / 2` for the
lattice-normalized measure: half its base, measured in the lattice, times the lattice distance of
`x₀` from the line of the facet `j`. -/
theorem dualMeasure_convexJoin_facetFace [Finite ι] (hi : IsIntegralLattice i)
    (hn : finrank ℤ N = 2) (v : (facetPolyhedron i u c).extremePoints ℝ)
    (m : activeSet (facetPairing i u) c v) {j : ι} (hj : j ∈ activeSet (facetPairing i u) c v)
    (hjm : j ≠ m) (x₀ : StrongDual ℝ V) :
    hi.dualMeasure (convexJoin ℝ {x₀} (facetFace i u c {j})) =
      ENNReal.ofReal (|x₀ (i (u j)) - c j| *
        ((hΔ.edgeEnd hi v m : StrongDual ℝ V) (i (u m)) - c m) / 2) := by
  classical
  have := hi.finiteDimensional
  set hv := hΔ.isSmoothVertex v v.property
  set w : StrongDual ℝ V := ↑(hΔ.edgeEnd hi v m)
  set t := w (i (u m)) - c m
  have ht : 0 < t := sub_pos.2 (hΔ.lt_apply_edgeEnd hi)
  have hact := (hΔ.isSmoothVertex v v.property).activeSet_eq_pair hn hj m.property hjm
  -- The facet `j` is the edge `[v, w]`.
  have hdiff : activeSet (facetPairing i u) c v \ {(m : ι)} = {j} :=
    (congrArg (· \ {(m : ι)}) hact).trans (pair_sdiff_right hjm)
  have hF : facetFace i u c {j} = segment ℝ (v : StrongDual ℝ V) w := by
    rw [← hdiff, hΔ.facetFace_sdiff_singleton_eq_segment hi]
  have hvj : (v : StrongDual ℝ V) (i (u j)) = c j := mem_activeSet_facetPairing.1 hj
  have hvm : (v : StrongDual ℝ V) (i (u m)) = c m := mem_activeSet_facetPairing.1 m.property
  have hwj : w (i (u j)) = c j := mem_activeSet_facetPairing.1
    (hΔ.sdiff_singleton_subset_activeSet_edgeEnd hi (hdiff ▸ mem_singleton j))
  -- The normals `u j`, `u m` form a basis of the lattice, whose dual coordinates
  -- `(⟨·, u j⟩, ⟨·, u m⟩)` carry the lattice-normalized measure to Lebesgue measure.
  set f : Fin 2 → activeSet (facetPairing i u) c v := ![⟨j, hj⟩, m]
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun l ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [f, Subtype.ext_iff, Ne.symm hjm]
    · rcases (hact.subset l.property : (l : ι) ∈ ({j, (m : ι)} : Set ι)) with h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
  set b := hv.basis.reindex (Equiv.ofBijective f hf).symm
  set E := (hi.dualBasis b).equivFun
  have hE (y : StrongDual ℝ V) : E y = ![y (i (u j)), y (i (u m))] := by
    ext k
    fin_cases k <;> simp [E, b, f]
  -- In these coordinates the pyramid is an affine image of the standard triangle.
  set A : Matrix (Fin 2) (Fin 2) ℝ :=
    !![c j - x₀ (i (u j)), c j - x₀ (i (u j)); c m - x₀ (i (u m)), w (i (u m)) - x₀ (i (u m))]
  have hEF : (fun z : Fin 2 → ℝ ↦ E (x₀ + z 0 • (v - x₀) + z 1 • (w - x₀))) =
      (fun z ↦ E x₀ +ᵥ z) ∘ A.mulVecLin := by
    ext z k
    fin_cases k <;>
      simp [hE, A, dotProduct, Fin.sum_univ_two, hvj, hvm, hwj] <;> ring
  have hdet : |LinearMap.det A.mulVecLin| = |x₀ (i (u j)) - c j| * t := by
    have hA : A.det = -((x₀ (i (u j)) - c j) * t) := by
      simp only [A, Matrix.det_fin_two_of, t]
      ring
    rw [Matrix.det_mulVecLin, hA, abs_neg, abs_mul, abs_of_pos ht]
  have hvol : volume {z : Fin 2 → ℝ | (∀ k, 0 ≤ z k) ∧ ∑ k, 1 * z k ≤ 1} =
      ENNReal.ofReal (1 / 2) := by
    rw [volume_setOf_forall_nonneg_and_sum_mul_le (fun _ ↦ one_pos) zero_le_one]
    norm_num
  rw [hF, convexJoin_segment_eq_image, ← preimage_image_eq (_ '' _) E.injective,
    hi.dualMeasure_preimage_dualBasis_equivFun, image_image, hEF, image_comp, image_vadd,
    measure_vadd, Measure.addHaar_image_linearMap, hvol, hdet,
    ← ENNReal.ofReal_mul (by positivity)]
  ring_nf

end IsDelzant

end TauCeti.Toric
