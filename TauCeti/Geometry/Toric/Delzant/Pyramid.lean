/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Join
public import TauCeti.Geometry.Toric.Algebraic.Lattice.Measure
public import TauCeti.Geometry.Toric.Delzant.Face.Quotient
public import TauCeti.Geometry.Toric.Delzant.Edge

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Normed.Module.FiniteDimension
import TauCeti.MeasureTheory.Measure.Lebesgue.Cone.Unimodular
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Pyramid decompositions of polytopes

Let `Δ = {x | c j ≤ ⟨x, u j⟩ for every j}` be a bounded polyhedron, for instance a Delzant
polytope, and `x₀` an interior point of `Δ`, lying strictly inside every constraint, so that
`d j = ⟨x₀, u j⟩ - c j > 0` for every `j`. The *pyramid* over the facet
`F j = {x ∈ Δ | ⟨x, u j⟩ = c j}` with apex `x₀` is the union of the segments from `x₀` to the points
of `F j`, Mathlib's `convexJoin ℝ {x₀} (F j)`. This file cuts `Δ` into these pyramids and computes
their volumes in every rank. This is the pyramid formula for the volume of a polytope, which
reduces the volume of a polytope to the volumes of its facets, and from which the volume of a
Delzant polygon is read off its edges.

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
for every Haar measure on `V*`, in particular for the lattice-normalized one, and
`vol(Δ) = ∑ j, vol(pyramid over F j)`
(`TauCeti.Toric.measure_facetPolyhedron_eq_sum_measure_convexJoin`).
Neither the normals nor the measure need come from a lattice here.

**Pyramids in any rank.** Let the lattice `N` have rank `n + 1`, and let `b` be an integral basis
of `N` whose first vector is `u j`, as the normals at any vertex of a Delzant polytope on `F j`
provide. Its dual coordinates carry the lattice-normalized measure to Lebesgue measure, the first
coordinate `⟨·, u j⟩` is constant on the hyperplane of `F j`, and the others,
`⟨·, b (k + 1)⟩`, identify that hyperplane with `ℝⁿ`. In these coordinates the pyramid over
`F j` is the cone with apex `x₀` over a subset of the hyperplane `{c j} × ℝⁿ`, of volume
`|⟨x₀, u j⟩ - c j| vol(F j) / (n + 1)`, where `vol(F j)` is the Lebesgue measure of `F j` read in
the coordinates `⟨·, b (k + 1)⟩`
(`MeasureTheory.Measure.volume_convexJoin_singleton_eq_of_forall_apply_zero_eq`,
`TauCeti.Toric.dualMeasure_convexJoin_facetFace_eq_mul_volume`): the lattice distance of the apex
from the hyperplane of the facet times the lattice-normalized volume of the facet, divided by the
rank. When the vectors `b (k + 1)` map to an integral basis of the quotient lattice `N ⧸ ℤ u j`,
this `vol(F j)` is the lattice-normalized volume of `F j` presented as a polyhedron of that
quotient lattice (`TauCeti.Toric.volume_image_facetFace_eq_dualMeasure`).

**Polygons.** In rank two the facet `F j` through a vertex `v`, at which the facets `j` and `m`
meet, is the edge `[v, w]` from `v` to the other end `w = v + t ε_m` of the edge leaving `v` off
the facet `m` (`TauCeti.Toric.IsDelzant.edgeEnd`), with lattice length
`t = ⟨w, u m⟩ - c m > 0`. Since `u j` and `u m` form a basis of the lattice, the edge read in the
coordinate `⟨·, u m⟩` of its line is the interval `[c m, c m + t]`, of length `t`. So the pyramid
over `F j` has area `|⟨x₀, u j⟩ - c j| t / 2`
(`TauCeti.Toric.IsDelzant.dualMeasure_convexJoin_facetFace`): half the lattice length of the edge
times the lattice distance of the apex from its line.

## Main results

* `TauCeti.Toric.mem_convexJoin_facetFace_iff`: the pyramid over a facet is the set of points of
  the polyhedron at which the gauge coordinate of that facet is the largest.
* `TauCeti.Toric.measure_facetPolyhedron_eq_sum_measure_convexJoin`: the volume of a
  bounded polyhedron whose facets each have a point on no other facet, for any Haar measure, is the
  sum of the volumes of the pyramids over its facets.
* `TauCeti.Toric.volume_setOf_forall_le_eq_sum_volume_convexJoin`: the same decomposition for
  Lebesgue measure on `ℝᴷ` and a polyhedron given by normals in `ℝᴷ`.
* `TauCeti.Toric.dualMeasure_convexJoin_facetFace_eq_mul_volume`: the pyramid over a facet with
  apex at lattice distance `d` from its hyperplane has volume `d vol(F j) / (n + 1)` in rank
  `n + 1`, with `vol(F j)` the volume of the facet in the dual coordinates of its hyperplane.
* `TauCeti.Toric.volume_image_facetFace_eq_dualMeasure`: that volume of the facet, read in the
  coordinates `⟨·, b (k + 1)⟩` of its hyperplane, is the lattice-normalized volume of the facet
  presented in the quotient lattice `N ⧸ ℤ u j`.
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

/-! ### The pyramid decomposition -/

/-- At a point of the pyramid over the facet `j`, the gauge coordinate of `j` is the largest. This
is the part of `TauCeti.Toric.mem_convexJoin_facetFace_iff` which needs no boundedness. -/
private theorem mem_facetPolyhedron_and_div_le_of_mem_convexJoin
    (hx₀ : ∀ k, c k < x₀ (i (u k))) {j : ι} (hy : y ∈ convexJoin ℝ {x₀} (facetFace i u c {j})) :
    y ∈ facetPolyhedron i u c ∧ ∀ k, (x₀ - y) (i (u k)) / (x₀ (i (u k)) - c k) ≤
      (x₀ - y) (i (u j)) / (x₀ (i (u j)) - c j) := by
  have hx₀P : x₀ ∈ facetPolyhedron i u c := mem_facetPolyhedron.2 fun k ↦ (hx₀ k).le
  -- On the segment `x₀ + θ (p - x₀)`, `g k = θ g k p ≤ θ`, with equality for `k = j`.
  rw [convexJoin_singleton_left, mem_iUnion₂] at hy
  obtain ⟨p, hp, hy⟩ := hy
  rw [segment_eq_image', mem_image] at hy
  obtain ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩ := hy
  have hpP := facetFace_subset_facetPolyhedron _ hp
  have hpj : p (i (u j)) = c j := (mem_facetFace.1 hp).2 j rfl
  have hsub : x₀ - (x₀ + θ • (p - x₀)) = θ • (x₀ - p) := by module
  refine ⟨convex_facetPolyhedron.add_smul_sub_mem hx₀P hpP ⟨hθ0, hθ1⟩, fun k ↦ ?_⟩
  have hk := (le_apply_iff_div_le_one (hx₀ k)).1 (mem_facetPolyhedron.1 hpP k)
  simp only [hsub, smul_apply, smul_eq_mul, mul_div_assoc,
    sub_apply, hpj, div_self (sub_pos.2 (hx₀ j)).ne', mul_one] at hk ⊢
  exact mul_le_of_le_one_right hθ0 hk

/-- **The pyramid over a facet.** Let `x₀` be an interior point of a bounded polyhedron `Δ`, with
`c k < ⟨x₀, u k⟩` for every `k`, and write `g k y = ⟨x₀ - y, u k⟩ / (⟨x₀, u k⟩ - c k)` for the
gauge coordinates, so that `Δ` is the set where every `g k` is at most one. If the facet `j` is
nonempty, the union of the segments from `x₀` to its points is the set of points of `Δ` at which
`g j` is the largest gauge coordinate. -/
theorem mem_convexJoin_facetFace_iff (hb : Bornology.IsBounded (facetPolyhedron i u c))
    (hx₀ : ∀ k, c k < x₀ (i (u k))) {j : ι} (hj : (facetFace i u c {j}).Nonempty) :
    y ∈ convexJoin ℝ {x₀} (facetFace i u c {j}) ↔ y ∈ facetPolyhedron i u c ∧
      ∀ k, (x₀ - y) (i (u k)) / (x₀ (i (u k)) - c k) ≤
        (x₀ - y) (i (u j)) / (x₀ (i (u j)) - c j) := by
  have hx₀P : x₀ ∈ facetPolyhedron i u c := mem_facetPolyhedron.2 fun k ↦ (hx₀ k).le
  have hd (k : ι) : x₀ (i (u k)) - c k ≠ 0 := (sub_pos.2 (hx₀ k)).ne'
  constructor
  · exact mem_facetPolyhedron_and_div_le_of_mem_convexJoin hx₀
  · rintro ⟨hyP, hmax⟩
    rw [convexJoin_singleton_left, mem_iUnion₂]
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

/-- Finitely many constraints cut out a bounded nonempty polyhedron only in finite dimension: a
direction on which all the normals vanish spans a line in the polyhedron. -/
private theorem finiteDimensional_of_isBounded_facetPolyhedron [Finite ι]
    (hb : Bornology.IsBounded (facetPolyhedron i u c)) (hx₀ : x₀ ∈ facetPolyhedron i u c) :
    FiniteDimensional ℝ V := by
  rw [← SeparatingDual.finiteDimensional_strongDual_iff (𝕜 := ℝ)]
  refine FiniteDimensional.of_injective (LinearMap.pi (facetPairing i u))
    ((injective_iff_map_eq_zero _).2 fun z hz ↦ ?_)
  have h := eq_of_forall_apply_sub_le_zero (y := x₀ + z) hb hx₀ fun k ↦ by
    simpa using (congrFun hz k).ge
  simpa using h

variable [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)]

/-- Pyramids over distinct facets meet in a null set: they meet inside the affine hyperplane through
`x₀` on which the two gauge coordinates agree, a proper one since the facet `j` has a point on no
other facet. -/
private theorem measure_convexJoin_inter_eq_zero [FiniteDimensional ℝ V]
    (μ : Measure (StrongDual ℝ V)) [μ.IsAddHaarMeasure]
    (hx₀ : ∀ k, c k < x₀ (i (u k))) {j k : ι} (hjk : j ≠ k)
    (hj : ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j}) :
    μ (convexJoin ℝ {x₀} (facetFace i u c {j}) ∩
      convexJoin ℝ {x₀} (facetFace i u c {k})) = 0 := by
  set φ : StrongDual ℝ V →ₗ[ℝ] ℝ := (x₀ (i (u k)) - c k)⁻¹ • facetPairing i u k -
    (x₀ (i (u j)) - c j)⁻¹ • facetPairing i u j
  have hφ (z : StrongDual ℝ V) : φ z = z (i (u k)) / (x₀ (i (u k)) - c k) -
      z (i (u j)) / (x₀ (i (u j)) - c j) := by
    simp [φ, div_eq_inv_mul]
  -- The functional `g k - g j` is not zero: the facet `j` has a point on no other facet.
  have hφ0 : φ ≠ 0 := by
    intro h
    obtain ⟨q, -, hq⟩ := hj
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
  have h1 := (mem_facetPolyhedron_and_div_le_of_mem_convexJoin hx₀ hy.1).2 k
  have h2 := (mem_facetPolyhedron_and_div_le_of_mem_convexJoin hx₀ hy.2).2 j
  rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, hφ]
  have hneg (l : ι) : (y - x₀) (i (u l)) = -(x₀ - y) (i (u l)) := by
    rw [← neg_apply, neg_sub]
  rw [hneg, hneg, neg_div, neg_div]
  linarith

/-- **The pyramid decomposition.** Let `Δ` be a bounded polyhedron in `V*` with finitely many
facets, each of which has a point lying on no other facet, and let `x₀` be an interior point of `Δ`,
with `c k < ⟨x₀, u k⟩` for every `k`. For every Haar measure on `V*`, the volume of `Δ` is the sum
over its facets `F j` of the volumes of the pyramids `convexJoin ℝ {x₀} (F j)` with apex `x₀`. This
applies to every Delzant polytope (`TauCeti.Toric.IsDelzant`) and the lattice-normalized measure
(`TauCeti.Toric.IsIntegralLattice.dualMeasure`). -/
theorem measure_facetPolyhedron_eq_sum_measure_convexJoin [Fintype ι] [Nonempty ι]
    (μ : Measure (StrongDual ℝ V)) [μ.IsAddHaarMeasure]
    (hb : Bornology.IsBounded (facetPolyhedron i u c))
    (hirr : ∀ j, ∃ x ∈ facetPolyhedron i u c, activeSet (facetPairing i u) c x = {j})
    (hx₀ : ∀ k, c k < x₀ (i (u k))) :
    μ (facetPolyhedron i u c) = ∑ j, μ (convexJoin ℝ {x₀} (facetFace i u c {j})) := by
  have := finiteDimensional_of_isBounded_facetPolyhedron hb
    (mem_facetPolyhedron.2 fun k ↦ (hx₀ k).le)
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
    measure_iUnion₀ (fun j k hjk ↦ measure_convexJoin_inter_eq_zero μ hx₀ hjk (hirr j))
      fun j ↦ (hK j).measurableSet.nullMeasurableSet,
    tsum_fintype]

/-! ### Polytopes in coordinates -/

/-- **The pyramid decomposition in `ℝᴷ`.** Let `P = {y | ∀ j, c j ≤ ⟨u j, y⟩}` be a bounded
polyhedron in `ℝᴷ`, for a finite index type `K` and normals `u j` in `ℝᴷ`, each of whose facets
`{y ∈ P | ⟨u j, y⟩ = c j}` has a point lying on no other facet, and let `p` be an interior point,
with `c j < ⟨u j, p⟩` for every `j`. The volume of `P` is the sum over the facets of the volumes of
the pyramids with apex `p`. This is
`TauCeti.Toric.measure_facetPolyhedron_eq_sum_measure_convexJoin` read in the coordinates of
`ℝᴷ`. -/
theorem volume_setOf_forall_le_eq_sum_volume_convexJoin {K : Type*} [Fintype K] [Fintype ι]
    [Nonempty ι] {u : ι → K → ℝ} {c : ι → ℝ} {P : Set (K → ℝ)}
    (hP : P = {y | ∀ j, c j ≤ ∑ k, u j k * y k}) (hb : Bornology.IsBounded P)
    (hirr : ∀ j, ∃ q ∈ P, ∑ k, u j k * q k = c j ∧ ∀ l ≠ j, c l < ∑ k, u l k * q k)
    {p : K → ℝ} (hp : ∀ j, c j < ∑ k, u j k * p k) :
    volume P = ∑ j, volume (convexJoin ℝ {p} {y ∈ P | ∑ k, u j k * y k = c j}) := by
  classical
  borelize (StrongDual ℝ (K → ℝ))
  set i := AddMonoidHom.id (K → ℝ)
  -- The coordinates `E y k = y (e k)`, in which the pairing with a vector is the dot product.
  set E : StrongDual ℝ (K → ℝ) ≃L[ℝ] (K → ℝ) := ContinuousLinearEquiv.piRing K
  have hE (y : StrongDual ℝ (K → ℝ)) (v : K → ℝ) : y (i v) = ∑ k, v k * E y k := by
    simp only [i, E, AddMonoidHom.id_apply, ContinuousLinearEquiv.piRing_apply,
      y.apply_eq_sum_smul_single v, smul_eq_mul]
  have hPE : facetPolyhedron i u c = E ⁻¹' P := by
    ext y
    simp [hP, hE]
  have hFE (j : ι) : facetFace i u c {j} = E ⁻¹' {y ∈ P | ∑ k, u j k * y k = c j} := by
    ext y
    simp only [mem_facetFace_singleton, hPE, hE, mem_preimage, mem_ofPred_eq]
  have hEJ (F : Set (StrongDual ℝ (K → ℝ))) :
      E '' convexJoin ℝ {E.symm p} F = convexJoin ℝ {p} (E '' F) := by
    simpa using AffineMap.image_convexJoin E.toLinearMap.toAffineMap {E.symm p} F
  have hJE (j : ι) : convexJoin ℝ {E.symm p} (facetFace i u c {j}) =
      E ⁻¹' convexJoin ℝ {p} {y ∈ P | ∑ k, u j k * y k = c j} := by
    refine E.injective.image_injective ?_
    rw [hEJ, hFE, image_preimage_eq _ E.surjective, image_preimage_eq _ E.surjective]
  have hbE : Bornology.IsBounded (facetPolyhedron i u c) := by
    rw [hPE]
    exact E.antilipschitzWith.isBounded_preimage hb
  -- Lebesgue measure in these coordinates is a Haar measure on the dual space.
  have hμ (F : Set (K → ℝ)) : volume.map E.symm (E ⁻¹' F) = volume F :=
    (E.symm.toHomeomorph.measurableEmbedding.map_apply volume _).trans <| by
      simp [← preimage_comp, Function.comp_def]
  have h := measure_facetPolyhedron_eq_sum_measure_convexJoin (volume.map E.symm) hbE (fun j ↦ ?_)
    (x₀ := E.symm p) fun j ↦ by simpa [hE] using hp j
  · simpa only [hJE, hPE, hμ] using h
  · obtain ⟨q, hqP, hqj, hq⟩ := hirr j
    refine ⟨E.symm q, by simpa [hPE] using hqP, ?_⟩
    ext l
    rw [mem_activeSet_facetPairing, hE, E.apply_symm_apply, mem_singleton_iff]
    refine ⟨fun h ↦ by_contra fun hl ↦ (hq l hl).ne' h, ?_⟩
    rintro rfl
    exact hqj

/-! ### Pyramids in any rank -/

omit [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)] in
/-- For an integral basis `b` whose first vector is the normal `u j`, the coordinates of `y` in
the dual basis are `⟨y, u j⟩` followed by the coordinates `⟨y, b (k + 1)⟩`. -/
private theorem dualBasis_equivFun_eq_cons {n : ℕ} (hi : IsIntegralLattice i)
    (b : Basis (Fin (n + 1)) ℤ N) {j : ι} (hb : b 0 = u j) (y : StrongDual ℝ V) :
    (hi.dualBasis b).equivFun y = Fin.cons (y (i (u j))) (fun k : Fin n ↦ y (i (b k.succ))) := by
  ext k
  refine Fin.cases ?_ (fun k ↦ ?_) k <;> simp [hi.dualBasis_equivFun, hb]

/-- **The volume of a pyramid over a facet.** Let `b` be an integral basis of the lattice `N`, of
rank `n + 1`, whose first vector is the normal `u j` of the facet `F j`. In the dual coordinates
`⟨·, b (k + 1)⟩`, `k < n`, the hyperplane `⟨·, u j⟩ = c j` of the facet is a copy of `ℝⁿ`, and
for every apex `x₀` the pyramid `convexJoin ℝ {x₀} (F j)` has lattice-normalized volume

`|⟨x₀, u j⟩ - c j| vol(F j) / (n + 1)`,

where `vol(F j)` is the Lebesgue measure of the facet read in these coordinates: the lattice
distance of `x₀` from the hyperplane of the facet times the lattice-normalized volume of the facet,
divided by the rank. No boundedness of the polyhedron is needed; if the facet has infinite volume,
so does the pyramid, unless `x₀` lies on the hyperplane of the facet. -/
theorem dualMeasure_convexJoin_facetFace_eq_mul_volume {n : ℕ} (hi : IsIntegralLattice i)
    (b : Basis (Fin (n + 1)) ℤ N) {j : ι} (hb : b 0 = u j) (x₀ : StrongDual ℝ V) :
    hi.dualMeasure (convexJoin ℝ {x₀} (facetFace i u c {j})) =
      ENNReal.ofReal (|x₀ (i (u j)) - c j| / (n + 1)) *
        volume ((fun y (k : Fin n) ↦ y (i (b k.succ))) '' facetFace i u c {j}) := by
  have := hi.finiteDimensional
  set F := facetFace i u c {j}
  set E := (hi.dualBasis b).equivFun
  have hE (y : StrongDual ℝ V) :
      E y = Fin.cons (y (i (u j))) (fun k : Fin n ↦ y (i (b k.succ))) :=
    dualBasis_equivFun_eq_cons hi b hb y
  have hEF : MeasurableSet (E '' F) :=
    E.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.measurableSet_image.2
      (isClosed_facetFace _).measurableSet
  -- The first coordinate `⟨·, u j⟩` is constant, equal to `c j`, on the facet.
  have hEFc : ∀ z ∈ E '' F, z 0 = c j :=
    forall_mem_image.2 fun y hy ↦ by simpa [hE] using (mem_facetFace.1 hy).2 j rfl
  have hEP : E '' convexJoin ℝ {x₀} F = convexJoin ℝ {E x₀} (E '' F) := by
    simpa using AffineMap.image_convexJoin E.toLinearMap.toAffineMap {x₀} F
  -- The lattice-normalized measure is Lebesgue measure in the dual-basis coordinates `E`, in which
  -- the pyramid is a cone over a base in the hyperplane `z 0 = c j`.
  rw [← preimage_image_eq (convexJoin ℝ {x₀} F) E.injective,
    hi.dualMeasure_preimage_dualBasis_equivFun b, hEP,
    Measure.volume_convexJoin_singleton_eq_of_forall_apply_zero_eq _ hEF hEFc, image_image,
    abs_sub_comm]
  simp only [hE, Fin.cons_zero, Fin.cons_succ]

omit [MeasurableSpace (StrongDual ℝ V)] [BorelSpace (StrongDual ℝ V)] in
variable {N' V' : Type*} [AddCommGroup N'] [NormedAddCommGroup V'] [NormedSpace ℝ V']
  {i' : N' →+ V'} {f : N →+ N'} {g : V →L[ℝ] V'} {j : ι} in
/-- **The volume of a facet.** Present the facet `F j` in a quotient lattice `i' : N' →+ V'` as in
`TauCeti.Toric.facetFace_eq_image_facetPolyhedron`, with `f (u j) = 0`, `g ∘ i = i' ∘ f` and a
point `x₀` on `F j`. Let `b` be an integral basis of `N` indexed by `Fin (n + 1)` whose last
vectors `b (k + 1)` map under `f` to an integral basis `b'` of `N'`. Read in the coordinates
`⟨·, b (k + 1)⟩` of its hyperplane, `F j` has Lebesgue measure equal to the lattice-normalized
volume of its quotient presentation. -/
theorem volume_image_facetFace_eq_dualMeasure [Finite ι] [FiniteDimensional ℝ V']
    [MeasurableSpace (StrongDual ℝ V')] [BorelSpace (StrongDual ℝ V')] {n : ℕ}
    (hi' : IsIntegralLattice i') (b : Basis (Fin (n + 1)) ℤ N) (b' : Basis (Fin n) ℤ N')
    (hb' : ∀ k, b' k = f (b k.succ)) (hfg : ∀ n, g (i n) = i' (f n)) (hf : f (u j) = 0)
    (hg : LinearMap.ker g.toLinearMap ≤ Submodule.span ℝ ((fun l ↦ i (u l)) '' {j}))
    (hF : (facetFace i u c {j}).Nonempty) (hx₀ : x₀ (i (u j)) = c j) :
    volume ((fun y (k : Fin n) ↦ y (i (b k.succ))) '' facetFace i u c {j}) =
      hi'.dualMeasure (facetPolyhedron i' (fun m : faceFacets i u c {j} ↦ f (u m))
        fun m ↦ c m - x₀ (i (u m))) := by
  set E := (hi'.dualBasis b').equivFun
  -- In the coordinates of `F j`, the point `x₀ + y ∘ g` is a translate of the dual coordinates
  -- of `y` for `b'`.
  have hcomp : (fun y : StrongDual ℝ V' ↦ fun k : Fin n ↦ (x₀ + y.comp g) (i (b k.succ))) =
      (fun z ↦ (fun k : Fin n ↦ x₀ (i (b k.succ))) + z) ∘ E := by
    ext y k
    simp [E, hb', hfg]
  rw [facetFace_eq_image_facetPolyhedron hfg (forall_mem_singleton.2 hf) hg hF
      (forall_mem_singleton.2 hx₀), image_image, hcomp,
    image_comp, image_add_left, measure_preimage_add,
    ← hi'.dualMeasure_preimage_dualBasis_equivFun b', preimage_image_eq _ E.injective]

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
  have hact := hv.activeSet_eq_pair hn hj m.property hjm
  -- The facet `j` is the edge `[v, w]`.
  have hdiff := hv.activeSet_sdiff_singleton_eq hn hj m.property hjm
  have hF : facetFace i u c {j} = segment ℝ (v : StrongDual ℝ V) w := by
    rw [← hdiff, hΔ.facetFace_sdiff_singleton_eq_segment hi]
  have hvm : (v : StrongDual ℝ V) (i (u m)) = c m := mem_activeSet_facetPairing.1 m.property
  -- The normals `u j`, `u m` form a basis of the lattice.
  set f : Fin 2 → activeSet (facetPairing i u) c v := ![⟨j, hj⟩, m]
  have hf : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun l ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [f, Subtype.ext_iff, Ne.symm hjm]
    · rcases (hact.subset l.property : (l : ι) ∈ ({j, (m : ι)} : Set ι)) with h | h
      · exact ⟨0, Subtype.ext h.symm⟩
      · exact ⟨1, Subtype.ext h.symm⟩
  set b := hv.basis.reindex (Equiv.ofBijective f hf).symm
  have hb0 : b 0 = u j := by simp [b, f]
  have hb1 : b 1 = u m := by simp [b, f]
  -- Read in the coordinate `⟨·, u m⟩` of the line of the facet `j`, the edge `[v, w]` is the
  -- interval `[c m, c m + t]`, of length `t`.
  have hG : volume ((fun y (k : Fin 1) ↦ y (i (b k.succ))) '' facetFace i u c {j}) =
      ENNReal.ofReal t := by
    have himage : MeasurableEquiv.funUnique (Fin 1) ℝ ''
        ((fun y (k : Fin 1) ↦ y (i (b k.succ))) '' facetFace i u c {j}) =
          Icc (c m) (w (i (u m))) := by
      trans (facetPairing i u m).toAffineMap '' segment ℝ (v : StrongDual ℝ V) w
      · rw [image_image, hF]
        congr 1
        ext y
        simp [hb1]
      · rw [image_segment, segment_eq_Icc (by simp [hvm]; linarith)]
        simp [hvm, w]
    have h := (volume_preserving_funUnique (Fin 1) ℝ).measure_preimage_equiv
      (MeasurableEquiv.funUnique (Fin 1) ℝ ''
        ((fun y (k : Fin 1) ↦ y (i (b k.succ))) '' facetFace i u c {j}))
    rwa [preimage_image_eq _ (MeasurableEquiv.funUnique (Fin 1) ℝ).injective, himage,
      Real.volume_Icc] at h
  rw [dualMeasure_convexJoin_facetFace_eq_mul_volume hi b hb0, hG,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end IsDelzant

end TauCeti.Toric
