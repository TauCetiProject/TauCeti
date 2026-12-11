/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic
import Mathlib.LinearAlgebra.AffineSpace.MidpointZero

/-!
# Regular wall crossings

Near a point outside the singular support of finitely many closed walls, only the walls
through that point can be met. Short transverse segments centered at the point are
admissible and meet all those walls at their midpoint. These crossings isolate the
incident wall indices for computing the jump of chamber transport.

Adapted from Mei (Apache-2.0, copyright 2026 Mei contributors), in
[Polyhedron/Path/LocalCrossing](https://github.com/yuma-mizuno-lean/Mei/blob/b8e87a259d4a511370e5f8365cc9bc604614d979/Mei/Geometry/Convex/Polyhedron/Path/LocalCrossing.lean).
-/

public section

open Set Filter Topology

namespace TauCeti.WallComplement

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {W : ι → Set V}

/-- If the ball misses a wall whenever its center is off that wall, a crossing of
the wall by a segment with both endpoints in the ball forces the center onto the wall. -/
theorem mem_of_mem_crossings_of_mem_ball {p : V} {r : ℝ} {x y : WallComplement W}
    {i : ι} {t : ℝ} (hmiss : p ∉ W i → Metric.ball p r ⊆ (W i)ᶜ)
    (hx : x.val ∈ Metric.ball p r) (hy : y.val ∈ Metric.ball p r)
    (ht : (i, t) ∈ crossings x y) : p ∈ W i := by
  by_contra hp
  exact notMem_crossings_of_disjoint (convex_ball p r) hx hy
    (subset_compl_iff_disjoint_right.mp (hmiss hp)) ht

variable [Finite ι]

/-- Sufficiently short segments centered at a regular point are admissible in any
direction transverse to all the walls through the point. They meet exactly those
wall indices, all at the midpoint. -/
theorem eventually_exists_crossings_midpoint [FiniteDimensional ℝ V]
    (hclosed : ∀ i, IsClosed (W i)) {p v : V} (hp : p ∉ singularSupport W)
    (hv : ∀ i, p ∈ W i → v ∉ (affineSpan ℝ (W i)).direction) :
    ∀ᶠ a : ℝ in 𝓝[>] 0,
      ∃ (x y : WallComplement W) (_ : x ⟶ y),
        x.val = p - a • v ∧ y.val = p + a • v ∧
          ∀ i t, (i, t) ∈ crossings x y ↔ p ∈ W i ∧ t = (1 / 2 : ℝ) := by
  obtain ⟨r, hr, hregular, hmiss⟩ := exists_ball_subset_compl_singularSupport_and_walls hclosed hp
  have hnear : ∀ᶠ a : ℝ in 𝓝 0,
      (p - a • v, p + a • v) ∈ Metric.ball p r ×ˢ Metric.ball p r := by
    have hc : Continuous fun a : ℝ => (p - a • v, p + a • v) := by fun_prop
    have hball := Metric.ball_mem_nhds p hr
    exact hc.continuousAt.eventually_mem
      (by simpa only [zero_smul, sub_zero, add_zero, nhds_prod_eq] using prod_mem_prod hball hball)
  filter_upwards [nhdsWithin_le_nhds hnear, self_mem_nhdsWithin] with a haBall ha
  have haPos : 0 < a := ha
  have hoff {b : ℝ} (hb : b ≠ 0) {i : ι} (hpi : p ∈ W i) : p + b • v ∉ W i := by
    intro hq
    have hdir := (affineSpan ℝ (W i)).vsub_mem_direction
      (subset_affineSpan ℝ (W i) hq) (subset_affineSpan ℝ (W i) hpi)
    exact hv i hpi ((Submodule.smul_mem_iff _ hb).mp (by simpa using hdir))
  let x : WallComplement W := ⟨p - a • v, fun i => by
    by_cases hpi : p ∈ W i
    · simpa only [neg_smul, sub_eq_add_neg] using hoff (neg_ne_zero.mpr haPos.ne') hpi
    · exact hmiss i hpi haBall.1⟩
  let y : WallComplement W := ⟨p + a • v, fun i => by
    by_cases hpi : p ∈ W i
    · exact hoff haPos.ne' hpi
    · exact hmiss i hpi haBall.2⟩
  let e : x ⟶ y := ⟨(convex_ball p r).admissibleSegment_of_disjoint_singularSupport
    (Set.subset_compl_iff_disjoint_right.mp hregular) haBall.1 haBall.2⟩
  have hmid : AffineMap.lineMap x.val y.val (1 / 2 : ℝ) = p := by
    simpa only [lineMap_one_half, x, y] using midpoint_sub_add (R := ℝ) p (a • v)
  have hmid_cross {i : ι} (hi : p ∈ W i) : (i, (1 / 2 : ℝ)) ∈ crossings x y :=
    (mem_crossings x y i _).mpr ⟨by norm_num, hmid ▸ hi⟩
  refine ⟨x, y, e, rfl, rfl, fun i t => ⟨?_, ?_⟩⟩
  · intro ht
    obtain ⟨htI, hi⟩ := (mem_crossings x y i t).mp ht
    have hpi := mem_of_mem_crossings_of_mem_ball (hmiss i) haBall.1 haBall.2 ht
    exact ⟨hpi, e.down.subsingleton_crossing i ⟨htI, hi⟩
      ((mem_crossings x y i _).mp (hmid_cross hpi))⟩
  · rintro ⟨hi, rfl⟩
    exact hmid_cross hi

end TauCeti.WallComplement
