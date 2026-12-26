/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.Quiver.Path.Vertices
public import Mathlib.Combinatorics.Quiver.Symmetric
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Bounds.Defs
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Order.Bounds.Image

/-!
# Vertices and lengths of quiver paths

Membership in the vertex list of a concatenated quiver path `p.comp q` is membership in the vertex
list of `p` or of `q`, since the common meeting vertex ends `p` and starts `q`; in particular that
vertex lies on `p.comp q` (`Quiver.Path.junction_mem_vertices_comp`). Concatenating
the arrows between consecutive entries of a list of vertices builds a path with that vertex list
(`Quiver.Path.exists_vertices_eq_of_isChain`), and conversely consecutive vertices of a path are
joined by an arrow (`Quiver.Path.isChain_vertices`). When there is at most one arrow between any two
vertices, a path is determined by its vertex list (`Quiver.Path.vertices_injective`). Reversing a
path reverses its vertex list.

For paths without repeated vertices, `TauCeti.Quiver.nodupPathLengths` counts arrows and
`TauCeti.Quiver.nodupPathVertexCounts` counts vertices with zero adjoined. For a finite quiver,
`TauCeti.Quiver.isGreatest_nodupPathVertexCounts_of_card_le` finds the maximum by testing for
chains of distinct vertices up to any upper bound on the number of vertices.

A path without repeated vertices splits in at most one way through a given vertex
(`Quiver.Path.comp_inj_of_nodup`), and its two pieces share only that vertex
(`Quiver.Path.eq_of_mem_vertices_of_mem_vertices`). Every path through a vertex satisfying a
predicate splits through such a vertex `v` so that no vertex of the second piece other than `v`
satisfies the predicate (`Quiver.Path.exists_eq_comp_and_forall_not_of_mem_vertices`).

Finally, two paths whose vertex lists have equal images under maps to a common type have endpoints
with equal images (`Quiver.Path.map_end_eq_of_map_vertices_eq`), and such an equality for paths
ending in arrows splits into one for the prefixes and one for the final vertices
(`Quiver.Path.map_vertices_cons_eq_iff`). These two lemmas support the mapped-vertex weight
argument of `Mei/Combinatorics/Quiver/Path.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei),
commit `b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache 2.0).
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

/-- Reversing the direction of a path reverses the order of its vertices. -/
@[simp]
theorem vertices_reverse [HasReverse V] {a b : V} (p : Path a b) :
    p.reverse.vertices = p.vertices.reverse := by
  induction p with
  | nil => simp
  | cons p e ih =>
    simp [Path.reverse, ih, List.concat_eq_append]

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

/-- **Consecutive vertices of a path are joined by an arrow.** This is the converse of
`Quiver.Path.exists_vertices_eq_of_isChain`. -/
theorem isChain_vertices {a b : V} (p : Path a b) :
    p.vertices.IsChain fun x y ↦ Nonempty (x ⟶ y) := by
  induction p with
  | nil => exact .singleton a
  | cons p e ih =>
    rw [vertices_cons, List.concat_eq_append]
    refine ih.append (.singleton _) fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast p.vertices_ne_nil, vertices_getLast,
      Option.mem_some_iff] at hx
    rw [List.head?_singleton, Option.mem_some_iff] at hy
    exact hx ▸ hy ▸ ⟨e⟩

/-- Read backwards, the vertices of a path are its end followed by `Quiver.Path.toList`, which
lists the sources of the traversed arrows from last to first. -/
theorem reverse_vertices {a b : V} (p : Path a b) : p.vertices.reverse = b :: p.toList := by
  induction p with
  | nil => rfl
  | cons p e ih => simp [ih]

/-- When there is at most one arrow from any vertex to any other, a path is determined by its
vertices. -/
theorem vertices_injective [∀ x y : V, Subsingleton (x ⟶ y)] {a b : V} :
    Function.Injective (vertices : Path a b → List V) := by
  intro p q h
  have h' := congrArg List.reverse h
  rw [reverse_vertices, reverse_vertices] at h'
  exact toList_injective _ _ (List.cons_injective h')

/-- A relation holds on consecutive vertices of a concatenation exactly when
it holds on consecutive vertices of each constituent path.

Adapted from `Mei/Combinatorics/Quiver/Path.lean` in
[yuma-mizuno-lean/Mei](https://github.com/yuma-mizuno-lean/Mei), commit
`b8e87a259d4a511370e5f8365cc9bc604614d979` (Apache-2.0).
Original copyright (c) 2026 Mei contributors. Original author Codex. -/
theorem isChain_vertices_comp {x y z : V} {r : V → V → Prop}
    (p : Path x y) (q : Path y z) :
    (p.comp q).vertices.IsChain r ↔ p.vertices.IsChain r ∧ q.vertices.IsChain r := by
  rw [vertices_comp]
  have hq : y :: q.vertices.tail = q.vertices := List.cons_head?_tail (by simp)
  nth_rw 1 [← hq]
  rw [List.isChain_split, dropLast_append_end_eq, hq]

/-- The vertex where `p` and `q` meet lies on `p.comp q`. -/
theorem junction_mem_vertices_comp {a b c : V} (p : Path a b) (q : Path b c) :
    b ∈ (p.comp q).vertices :=
  (mem_vertices_comp p q).2 (.inr q.start_mem_vertices)

/-- If `p.comp q` has no repeated vertices, the only vertex of both `p` and `q` is the vertex
where they meet. -/
theorem eq_of_mem_vertices_of_mem_vertices {a b c : V} {p : Path a b} {q : Path b c}
    (h : (p.comp q).vertices.Nodup) {v : V} (hp : v ∈ p.vertices) (hq : v ∈ q.vertices) :
    v = b := by
  rw [vertices_comp, List.nodup_append] at h
  rw [← p.dropLast_append_end_eq, List.mem_append, List.mem_singleton] at hp
  exact hp.resolve_left fun hp ↦ h.2.2 v hp v hq rfl

/-- A path with no repeated vertices splits in at most one way through a given vertex. -/
theorem comp_inj_of_nodup {a b c : V} {p₁ q₁ : Path a b} {p₂ q₂ : Path b c}
    (hp : (p₁.comp p₂).vertices.Nodup) :
    p₁.comp p₂ = q₁.comp q₂ ↔ p₁ = q₁ ∧ p₂ = q₂ := by
  refine ⟨fun h ↦ (comp_inj' ?_).1 h, fun ⟨h₁, h₂⟩ ↦ h₁ ▸ h₂ ▸ rfl⟩
  generalize hP : p₁.comp p₂ = P at hp h
  have key (r₁ : Path a b) (r₂ : Path b c) (hr : r₁.comp r₂ = P)
      (hi : r₁.length < P.vertices.length) : P.vertices[r₁.length] = b := by
    subst hr
    simp
  exact (List.Nodup.getElem_inj_iff hp).1 ((key p₁ p₂ hP (by simp [← hP])).trans
    (key q₁ q₂ h.symm (by simp [h])).symm)

/-- **Splitting at a vertex with a property.** If some vertex of `p` satisfies `P`, then `p`
splits as `p₁.comp p₂` through a vertex `v` satisfying `P` such that no vertex of `p₂` other
than `v` satisfies `P`. -/
theorem exists_eq_comp_and_forall_not_of_mem_vertices (P : V → Prop) {a b : V} (p : Path a b)
    (h : ∃ u ∈ p.vertices, P u) :
    ∃ (v : V) (p₁ : Path a v) (p₂ : Path v b),
      p = p₁.comp p₂ ∧ P v ∧ ∀ u ∈ p₂.vertices, u ≠ v → ¬P u := by
  induction p with
  | nil =>
    obtain ⟨u, hu, hPu⟩ := h
    rw [vertices_nil, List.mem_singleton] at hu
    subst hu
    exact ⟨_, nil, nil, rfl, hPu, by simp⟩
  | @cons c d p e ih =>
    by_cases hd : P d
    · exact ⟨d, p.cons e, nil, rfl, hd, by simp⟩
    obtain ⟨u, hu, hPu⟩ := h
    have hu : u ∈ p.vertices := ((mem_vertices_cons p e).1 hu).resolve_right
      fun hud ↦ hd (hud ▸ hPu)
    obtain ⟨v, p₁, p₂, rfl, hv, hlast⟩ := ih ⟨u, hu, hPu⟩
    refine ⟨v, p₁, p₂.cons e, rfl, hv, fun u hu huv ↦ ?_⟩
    rcases (mem_vertices_cons p₂ e).1 hu with hu | rfl
    exacts [hlast u hu huv, hd]

/-- Equal images of vertex lists give equal images of the starting vertices. -/
theorem map_start_eq_of_map_vertices_eq {W X : Type*} [Quiver W] {φ : V → X} {ψ : W → X}
    {a b : V} {a' b' : W} {p : Path a b} {q : Path a' b'}
    (h : p.vertices.map φ = q.vertices.map ψ) : φ a = ψ a' := by
  simpa using congrArg List.head? h

/-- If two paths, possibly in different quivers, have vertex lists with equal images, then
their endpoints have equal images. -/
theorem map_end_eq_of_map_vertices_eq {W X : Type*} [Quiver W] {φ : V → X} {ψ : W → X}
    {a b : V} {a' b' : W} {p : Path a b} {q : Path a' b'}
    (h : p.vertices.map φ = q.vertices.map ψ) : φ b = ψ b' := by
  have hlast := congrArg List.getLast? h
  rw [List.getLast?_map, List.getLast?_map, List.getLast?_eq_some_getLast p.vertices_ne_nil,
    List.getLast?_eq_some_getLast q.vertices_ne_nil, vertices_getLast, vertices_getLast] at hlast
  exact Option.some.inj hlast

/-- Two paths ending in arrows have vertex lists with equal images exactly when their
prefixes do and their final vertices have equal images. -/
theorem map_vertices_cons_eq_iff {W X : Type*} [Quiver W] (φ : V → X) (ψ : W → X)
    {a b c : V} {a' b' c' : W} (p : Path a b) (e : b ⟶ c) (q : Path a' b') (e' : b' ⟶ c') :
    (p.cons e).vertices.map φ = (q.cons e').vertices.map ψ ↔
      p.vertices.map φ = q.vertices.map ψ ∧ φ c = ψ c' := by
  simp only [vertices_cons, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
    List.append_singleton_inj]

end Quiver.Path

namespace TauCeti.Quiver

open _root_.Quiver

variable {V : Type*} [_root_.Quiver V] {k : ℕ}

/-- The numbers of arrows in paths without repeated vertices in a quiver. -/
def nodupPathLengths (V : Type*) [_root_.Quiver V] : Set ℕ :=
  {k | ∃ (a b : V) (p : Path a b), p.vertices.Nodup ∧ p.length = k}

/-- `k ∈ nodupPathLengths V` exactly when a path with distinct vertices has `k` arrows. -/
@[simp]
theorem mem_nodupPathLengths_iff :
    k ∈ nodupPathLengths V ↔ ∃ (a b : V) (p : Path a b), p.vertices.Nodup ∧ p.length = k :=
  Iff.rfl

/-- A path on `k` distinct vertices exists exactly when a nonempty list of `k` distinct
vertices has an arrow between each pair of consecutive entries, in order. -/
theorem exists_nodup_path_vertices_length_iff_exists_nodup_isChain :
    (∃ (a b : V) (p : Path a b), p.vertices.Nodup ∧ p.vertices.length = k) ↔
      ∃ l : List V, l ≠ [] ∧ l.Nodup ∧ l.IsChain (fun x y ↦ Nonempty (x ⟶ y)) ∧ l.length = k := by
  constructor
  · rintro ⟨a, b, p, hd, hk⟩
    exact ⟨p.vertices, p.vertices_ne_nil, hd, p.isChain_vertices, hk⟩
  · rintro ⟨_ | ⟨a, l⟩, hn, hd, hc, hk⟩
    · exact (hn rfl).elim
    obtain ⟨b, p, hp⟩ := Path.exists_vertices_eq_of_isChain hc
    exact ⟨a, b, p, by rwa [hp], by rwa [hp]⟩

/-- The vertex counts of paths without repetitions, with zero adjoined for the empty quiver. -/
def nodupPathVertexCounts (V : Type*) [_root_.Quiver V] : Set ℕ :=
  insert 0 (Nat.succ '' nodupPathLengths V)

/-- The path vertex counts are zero and the successors of the path arrow counts. -/
theorem nodupPathVertexCounts_def :
    nodupPathVertexCounts V = insert 0 (Nat.succ '' nodupPathLengths V) := by
  rw [nodupPathVertexCounts]

/-- A path vertex count is zero or is attained by a path with distinct vertices. -/
@[simp]
theorem mem_nodupPathVertexCounts_iff :
    k ∈ nodupPathVertexCounts V ↔
      k = 0 ∨ ∃ (a b : V) (p : Path a b), p.vertices.Nodup ∧ p.vertices.length = k := by
  cases k <;> simp [nodupPathVertexCounts_def]

/-- If the longest paths without repeated vertices have `k` arrows, their maximum number
of vertices is `k + 1`. -/
theorem _root_.IsGreatest.nodupPathVertexCounts (h : IsGreatest (nodupPathLengths V) k) :
    IsGreatest (nodupPathVertexCounts V) (k + 1) := by
  have hs : Monotone Nat.succ := fun _ _ ↦ Nat.succ_le_succ
  simpa [TauCeti.Quiver.nodupPathVertexCounts_def] using (hs.map_isGreatest h).insert 0

/-- If a quiver has at most `n` vertices, the greatest vertex count of a path without
repetitions is the largest `k ≤ n` admitting a chain of `k` distinct vertices joined by arrows.
The empty chain gives zero when the quiver is empty. -/
theorem isGreatest_nodupPathVertexCounts_of_card_le [Fintype V] {n : ℕ}
    [DecidablePred fun k ↦ ∃ l : List V, l.length = k ∧ l.Nodup ∧
      l.IsChain (fun x y ↦ Nonempty (x ⟶ y))]
    (hV : Fintype.card V ≤ n) :
    IsGreatest (nodupPathVertexCounts V)
      (Nat.findGreatest (fun k ↦ ∃ l : List V, l.length = k ∧ l.Nodup ∧
        l.IsChain (fun x y ↦ Nonempty (x ⟶ y))) n) := by
  constructor
  · rw [mem_nodupPathVertexCounts_iff,
      exists_nodup_path_vertices_length_iff_exists_nodup_isChain]
    apply or_iff_not_imp_left.mpr
    intro h
    obtain ⟨l, hl, hd, hc⟩ := Nat.findGreatest_of_ne_zero rfl h
    exact ⟨l, by rintro rfl; exact h hl.symm, hd, hc, hl⟩
  · intro k hk
    rw [mem_nodupPathVertexCounts_iff,
      exists_nodup_path_vertices_length_iff_exists_nodup_isChain] at hk
    rcases hk with rfl | ⟨l, _, hd, hc, rfl⟩
    · exact Nat.zero_le _
    exact Nat.le_findGreatest (hd.length_le_card.trans hV) ⟨l, rfl, hd, hc⟩

end TauCeti.Quiver
