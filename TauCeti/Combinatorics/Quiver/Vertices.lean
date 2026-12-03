/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Vertices

/-!
# Vertices of concatenated quiver paths

Membership in the vertex list of a concatenated quiver path `p.comp q` is membership in the vertex
list of `p` or of `q`, since the common meeting vertex ends `p` and starts `q`. The vertex list
of `p` is a prefix of that of the composite, so simplicity passes to prefixes. Concatenating
the arrows between consecutive entries of a list of vertices builds a path with that vertex list
(`Quiver.Path.exists_vertices_eq_of_isChain`).
-/

public section

namespace Quiver.Path

universe u v

variable {V : Type u} [Quiver.{v} V]

/-- A vertex lies on a concatenated path `p.comp q` if and only if it lies on `p` or on `q`. -/
theorem mem_vertices_comp {a b c : V} (p : Path a b) (q : Path b c) {v : V} :
    v ∈ (p.comp q).vertices ↔ v ∈ p.vertices ∨ v ∈ q.vertices := by
  rw [vertices_comp, List.mem_append]
  conv_rhs => rw [← p.dropLast_append_end_eq, List.mem_append, List.mem_singleton]
  refine ⟨by tauto, ?_⟩
  rintro ((hv | rfl) | hv)
  · exact .inl hv
  · exact .inr q.start_mem_vertices
  · exact .inr hv

/-- **Paths from chains of arrows.** A list of vertices in which each entry is joined to the next by
an arrow is the vertex list of a path starting at its first entry. -/
theorem exists_vertices_eq_of_isChain {a : V} {l : List V}
    (h : (a :: l).IsChain fun x y ↦ Nonempty (x ⟶ y)) :
    ∃ (b : V) (p : Path a b), p.vertices = a :: l := by
  induction l generalizing a with
  | nil => exact ⟨a, nil, rfl⟩
  | cons c l ih =>
    obtain ⟨⟨e⟩, h⟩ := List.isChain_cons_cons.mp h
    obtain ⟨b, p, hp⟩ := ih h
    exact ⟨b, e.toPath.comp p, by simp [hp]⟩

/-- The vertex list of the first path is a prefix of the vertex list of a composite. -/
theorem vertices_prefix_comp {a b c : V} (p : Path a b) (q : Path b c) :
    p.vertices <+: (p.comp q).vertices := by
  induction q with
  | nil => simp
  | cons q e ih =>
    apply ih.trans
    simp only [comp_cons, vertices_cons, List.concat_eq_append]
    exact List.prefix_append _ _

end Quiver.Path
