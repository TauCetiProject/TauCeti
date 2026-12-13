/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.LinearAlgebra.AffineSpace.Triangle.Basic
import TauCeti.Analysis.Normed.Affine.Generic
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Centered triangles avoiding linear arrangements

In a real space of dimension at least two, a triangle can be chosen arbitrarily close to
its centroid, with vertices outside a prescribed countable union of proper linear subspaces
through the centroid. This lets a triangle in a transverse slice avoid wall incidences at
its vertices.

Adapted from `Mei/Geometry/Affine/Triangle/Basic.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

namespace TauCeti

open Affine Set

variable {V ι : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [Countable ι]

section Linear

variable [FiniteDimensional ℝ V]

/-- Choose arbitrarily small independent vectors whose centered triangle avoids the given
directions at its vertices. -/
private theorem exists_small_centered_vertices (D : ι → Submodule ℝ V)
    (hD : ∀ i, D i ≠ ⊤) (hdim : 2 ≤ Module.finrank ℝ V) {r : ℝ} (hr : 0 < r) :
    ∃ u v : V, LinearIndependent ℝ ![u, v] ∧ ‖u‖ < r ∧ ‖v‖ < r ∧ ‖-u - v‖ < r ∧
      ∀ i, u ∉ D i ∧ v ∉ D i ∧ -u - v ∉ D i := by
  let A (i : Option ι) : AffineSubspace ℝ V :=
    (i.elim (⊥ : Submodule ℝ V) D).toAffineSubspace
  have hproper {E : AffineSubspace ℝ V} (hE : E.direction ≠ ⊤) : E ≠ ⊤ := by
    intro he
    exact hE (by rw [he, AffineSubspace.direction_top])
  have hbot : (⊥ : Submodule ℝ V) ≠ ⊤ := by
    rw [← Submodule.span_empty]
    exact (span_lt_top_of_ncard_lt_finrank finite_empty (by simp; omega)).ne
  have hA (i : Option ι) : A i ≠ ⊤ := by
    apply hproper
    cases i with
    | none => simpa [A] using hbot
    | some i => simpa [A] using hD i
  have hr' : 0 < r / 3 := by positivity
  -- First choose a nonzero vertex outside the arrangement.
  obtain ⟨v, hv, hva⟩ := AffineSubspace.exists_dist_lt_genericLocus A hA 0 hr'
  have hv0 : v ≠ 0 := fun he => hva none (Submodule.mem_toAffineSubspace.mpr
    ((Submodule.mem_bot ℝ).mpr he))
  let B (i : Option (ι × Bool)) : AffineSubspace ℝ V :=
    i.elim (Submodule.span ℝ {v}).toAffineSubspace
      (fun a => AffineSubspace.mk' (if a.2 then -v else 0) (D a.1))
  have hspan : Submodule.span ℝ {v} ≠ ⊤ :=
    (span_lt_top_of_ncard_lt_finrank (finite_singleton v) (by simp; omega)).ne
  have hB (i : Option (ι × Bool)) : B i ≠ ⊤ := by
    apply hproper
    cases i with
    | none => simpa [B] using hspan
    | some a => simpa [B] using hD a.1
  have hBmem {i : ι} {b : Bool} {x : V} :
      x ∈ B (some (i, b)) ↔ x - (if b then -v else 0) ∈ D i := AffineSubspace.mem_mk'
  -- Choose the second vertex outside the span and both sets of forbidden translates.
  obtain ⟨u, hu, hub⟩ := AffineSubspace.exists_dist_lt_genericLocus B hB 0 hr'
  have hlin : LinearIndependent ℝ ![u, v] := by
    refine linearIndependent_fin2.mpr ⟨hv0, fun a ha => hub none ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at ha
    apply Submodule.mem_toAffineSubspace.mpr
    rw [← ha]
    exact (Submodule.span ℝ {v}).smul_mem a (Submodule.subset_span (mem_singleton v))
  simp only [dist_zero_right] at hu hv
  refine ⟨u, v, hlin, by linarith, by linarith, ?_, fun i => ⟨?_, ?_, ?_⟩⟩
  · linarith [norm_sub_le (-u) v, norm_neg u]
  · intro hm
    have hu' : u - 0 ∈ D i := by rwa [sub_zero]
    exact hub (some (i, false)) (hBmem.mpr hu')
  · exact fun hm => hva (some i) (Submodule.mem_toAffineSubspace.mpr hm)
  · intro hm
    have he : u - -v = -(-u - v) := by abel
    have hsum : u - -v ∈ D i := by simpa only [he] using (D i).neg_mem hm
    exact hub (some (i, true)) (hBmem.mpr hsum)

/-- In dimension at least two there is a triangle centered at zero in any prescribed ball,
whose vertices avoid all the subspaces of a countable proper linear arrangement. -/
theorem exists_small_triangle_centroid_eq_zero (D : ι → Submodule ℝ V)
    (hD : ∀ i, D i ≠ ⊤) (hdim : 2 ≤ Module.finrank ℝ V) {r : ℝ} (hr : 0 < r) :
    ∃ s : Triangle ℝ V, s.centroid = 0 ∧
      (∀ j, ‖s.points j‖ < r) ∧ ∀ j i, s.points j ∉ D i := by
  obtain ⟨u, v, huv, hu, hv, hw, havoid⟩ := exists_small_centered_vertices D hD hdim hr
  let s : Triangle ℝ V := ⟨![u, v, -u - v], huv.affineIndependent_vecCons_neg_sub⟩
  refine ⟨s, ?_, ?_, ?_⟩
  · simpa [s, Fin.sum_univ_three, add_assoc] using s.centroid_vsub_eq 0
  · intro j
    fin_cases j
    · exact hu
    · exact hv
    · exact hw
  · intro j i
    fin_cases j
    · exact (havoid i).1
    · exact (havoid i).2.1
    · exact (havoid i).2.2

end Linear

/-- Inside a slice of dimension at least two, a triangle centered at the given point
can be chosen with vertices avoiding a countable family of affine subspaces through that point.
Each forbidden direction must cut out a proper subspace of the slice. -/
theorem _root_.Submodule.exists_small_triangle_in_slice (T : Submodule ℝ V) [FiniteDimensional ℝ T]
    (hdim : 2 ≤ Module.finrank ℝ T) {p : V} {r : ℝ} (hr : 0 < r)
    (E : ι → AffineSubspace ℝ V) (hp : ∀ i, p ∈ E i) (hE : ∀ i, ¬ T ≤ (E i).direction) :
    ∃ s : Triangle ℝ V, s.centroid = p ∧
      convexHull ℝ (range s.points) ⊆ Metric.ball p r ∩ (AffineSubspace.mk' p T : Set V) ∧
      ∀ j i, s.points j ∉ E i := by
  let D (i : ι) : Submodule ℝ T := (E i).direction.comap T.subtype
  have hD (i : ι) : D i ≠ ⊤ := by
    intro he
    exact hE i (fun v hv => Submodule.eq_top_iff'.mp he ⟨v, hv⟩)
  obtain ⟨t, ht, hnorm, hav⟩ := exists_small_triangle_centroid_eq_zero D hD hdim hr
  let f : T →ᵃ[ℝ] V := (AffineEquiv.constVAdd ℝ V p).toAffineMap.comp T.subtype.toAffineMap
  have hf : Function.Injective f := (add_right_injective p).comp Subtype.coe_injective
  let s : Triangle ℝ V := t.map f hf
  have hs (j : Fin 3) : s.points j = p + (t.points j : V) := by
    simp [s, f, Affine.Simplex.map_points]
  have hcenter : s.centroid = p := by
    unfold s
    rw [Affine.Simplex.centroid_map, ht]
    simp [f]
  have hmem (j : Fin 3) : s.points j ∈ Metric.ball p r ∩ (AffineSubspace.mk' p T : Set V) := by
    refine ⟨?_, AffineSubspace.mem_mk'.mpr ?_⟩
    · simpa only [hs, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Submodule.norm_coe]
        using hnorm j
    · simpa only [hs, vsub_eq_sub, add_sub_cancel_left] using (t.points j).property
  refine ⟨s, hcenter, convexHull_min (range_subset_iff.mpr hmem)
    ((convex_ball p r).inter (AffineSubspace.mk' p T).convex), ?_⟩
  intro j i hj
  exact hav j i (by simpa only [D, Submodule.mem_comap, Submodule.subtype_apply, hs,
    vsub_eq_sub, add_sub_cancel_left] using (E i).vsub_mem_direction hj (hp i))

end TauCeti
