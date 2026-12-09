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

open Set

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
  obtain ⟨z, hzU, hz, htrans, hreg⟩ := exists_mem_open_transverse_lineMaps W hpoly hdim
    (fun a => (p a).val) (fun a => (p a).notMem) hU hne
  exact ⟨⟨z, hz⟩, hzU, fun a => ⟨fun i _ => htrans a i, fun t _ => hreg a t⟩⟩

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
        exact .refl z (z.val_notMem_singularSupport fun i => (hpoly i).isClosed)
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
