/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.ScatteringDiagram.Path.Basic

/-!
# Admissible edges on graphs with fixed vertices

A countable family of allowed endpoints can be joined to a new vertex in any nonempty open
set by admissible segments. Consequently a graph with finitely many free vertices admits
a placement with admissible edges, even when some vertices are fixed. Edges between
fixed vertices must already be admissible. This lets a polygonal mesh retain its boundary
while its interior vertices are varied.

Adapted from `Mei/Geometry/Convex/Polyhedron/GraphPerturbation.lean` and
`Mei/Geometry/Convex/Polyhedron/SimultaneousPath.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
Original copyright (c) 2026 Mei contributors. Original author: Codex.
-/

public section

open Set AffineSubspace

namespace TauCeti.WallComplement

variable {V ι A : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : ι → Set V}

/-- One vertex in a prescribed open set can be joined by admissible segments to every
vertex of a countable family. A prescribed endpoint may lie in an affine subspace covering
singular support, provided it avoids the walls themselves. -/
theorem exists_mem_open_admissible_spokes [Countable ι] [Countable A]
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (p : A → WallComplement W) {U : Set V} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ z : WallComplement W, z.val ∈ U ∧ ∀ a, AdmissibleSegment (p a) z := by
  classical
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain ⟨z, hz⟩ := hne
    exact ⟨⟨z, isEmptyElim⟩, hz, fun a => ⟨isEmptyElim, by simp [mem_singularSupport]⟩⟩
  let : FiniteDimensional ℝ V := .of_finrank_pos (by
    have := hdim (Classical.arbitrary ι)
    omega)
  obtain ⟨S, hcount, hcover, hS⟩ := exists_countable_singularSupport_cover W hpoly hdim
  let : Countable S := hcount.to_subtype
  let F : ι ⊕ ((A × ι) ⊕ (A × S)) → AffineSubspace ℝ V := Sum.elim
    (fun i => affineSpan ℝ (W i))
    (Sum.elim (fun (a, i) => mk' (p a).val (affineSpan ℝ (W i)).direction)
      (fun (a, s) => affineSpan ℝ (insert (p a).val (s.val : Set V))))
  have hF : ∀ i, F i ≠ ⊤ := by
    rintro (i | ⟨a, i⟩ | ⟨a, s⟩)
    · exact (affineSpan ℝ (W i)).ne_top_of_finrank_direction_add_one_eq (hdim i)
    · apply (mk' (p a).val (affineSpan ℝ (W i)).direction).ne_top_of_finrank_direction_add_one_eq
      rw [direction_mk']
      exact hdim i
    · exact s.val.affineSpan_insert_ne_top_of_finrank (hS s.val s.property) (p a).val
  obtain ⟨z, hz, hzF⟩ := exists_mem_open_genericLocus F hF hU hne
  refine ⟨⟨z, fun i hzi => hzF (.inl i) (subset_affineSpan ℝ (W i) hzi)⟩, hz, fun a => ?_⟩
  constructor
  · intro i _ h
    exact hzF (.inr (.inl (a, i))) (mem_mk'.mpr h)
  · intro t _ ht
    by_cases h0 : t = 0
    · simp only [h0, AffineMap.lineMap_apply_zero] at ht
      obtain ⟨i, hi⟩ := mem_iUnion.mp (singularSupport_subset_iUnion W
        (fun i => (hpoly i).isClosed) ht)
      exact (p a).notMem i hi
    · obtain ⟨s, hs, hts⟩ := mem_iUnion₂.mp (hcover ht)
      exact s.lineMap_not_mem_of_not_mem_affineSpan_insert_of_ne_zero
        (hzF (.inr (.inr (a, ⟨s, hs⟩)))) h0 hts

open Classical in
/-- Place the finitely many free vertices of a directed graph in prescribed nonempty open
sets, keeping the other vertices fixed and making every edge admissible. Edges between
fixed vertices are required to be admissible in the given placement. -/
theorem exists_admissible_graph_placement [Countable ι] [Countable A]
    (hpoly : ∀ i, IsConvexPolyhedron (W i))
    (hdim : ∀ i, Module.finrank ℝ (affineSpan ℝ (W i)).direction + 1 = Module.finrank ℝ V)
    (edge : A → A → Prop) (free : Finset A) (p : {a // a ∉ free} → WallComplement W)
    (hp : ∀ a b, edge a.val b.val → AdmissibleSegment (p a) (p b))
    (U : A → Set V) (hU : ∀ a ∈ free, IsOpen (U a)) (hne : ∀ a ∈ free, (U a).Nonempty) :
    ∃ v : A → WallComplement W, (∀ a (ha : a ∉ free), v a = p ⟨a, ha⟩) ∧
      (∀ a ∈ free, (v a).val ∈ U a) ∧
      ∀ a b, edge a b → AdmissibleSegment (v a) (v b) := by
  induction free using Finset.induction_on with
  | empty =>
    exact ⟨fun a => p ⟨a, by simp⟩, fun _ _ => rfl, by simp,
      fun a b => hp ⟨a, by simp⟩ ⟨b, by simp⟩⟩
  | @insert a free ha ih =>
    obtain ⟨z, hz, hspoke⟩ := exists_mem_open_admissible_spokes hpoly hdim p
      (hU a (Finset.mem_insert_self _ _)) (hne a (Finset.mem_insert_self _ _))
    let fixed (b : {b // b ∉ free}) : WallComplement W :=
      if h : b.val = a then z else p ⟨b.val, by simp [h, b.property]⟩
    have hfixed : ∀ b c, edge b.val c.val → AdmissibleSegment (fixed b) (fixed c) := by
      intro b c hbc
      by_cases hb : b.val = a <;> by_cases hc : c.val = a
      · simp only [fixed, hb, hc, dite_true]
        exact .refl z fun hs => by
          obtain ⟨i, hi⟩ := mem_iUnion.mp (singularSupport_subset_iUnion W
            (fun i => (hpoly i).isClosed) hs)
          exact z.notMem i hi
      · simpa only [fixed, hb, hc, dite_true, dite_false] using
          (hspoke ⟨c.val, by simp [hc, c.property]⟩).symm
      · simpa only [fixed, hb, hc, dite_true, dite_false] using
          hspoke ⟨b.val, by simp [hb, b.property]⟩
      · simpa only [fixed, hb, hc, dite_false] using
          hp ⟨b.val, by simp [hb, b.property]⟩ ⟨c.val, by simp [hc, c.property]⟩ hbc
    obtain ⟨v, hv, hvU, hedge⟩ := ih fixed hfixed
      (fun b hb => hU b (Finset.mem_insert_of_mem hb))
      (fun b hb => hne b (Finset.mem_insert_of_mem hb))
    refine ⟨v, fun b hb => ?_, fun b hb => ?_, hedge⟩
    · rw [hv b (fun h => hb (Finset.mem_insert_of_mem h))]
      have hba : b ≠ a := fun e => hb (e ▸ Finset.mem_insert_self a free)
      simp [fixed, hba]
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · simpa only [hv _ ha, fixed, dite_true] using hz
      · exact hvU b hb

end TauCeti.WallComplement
