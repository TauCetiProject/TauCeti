/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Menger.Reduction.Vertex

/-!
# Menger's theorem for vertex-disjoint directed paths

Let `Q` be an arrow family on a finite vertex type `V`, let `s ≠ t` be vertices with no arrow from
`s` to `t`, and let `c v : ℕ` be a capacity on every vertex. A *packing* of `s`–`t` paths is a
finite indexed family of directed `s`–`t` paths, repetitions allowed, in which every vertex `v`
other than `s` and `t` lies on at most `c v` members. A *vertex separator* is a set `X` of
vertices, avoiding `s` and `t`, whose deletion leaves `t` unreachable from `s`; its weight is
`∑ v ∈ X, c v`.

This file proves the vertex-capacitated form of Menger's theorem: some packing has as many members
as some vertex separator has weight, and every packing has at most as many members as every vertex
separator has weight. For `c = 1` the members of a packing are distinct and internally
vertex-disjoint, which gives the local vertex form of Menger's theorem, also in predicate form: `t`
stays reachable from `s` after deleting any fewer than `k` vertices other than `s` and `t` exactly
when there are `k` internally vertex-disjoint `s`–`t` paths; the predicate form needs neither
`s ≠ t` nor the absence of an arrow from `s` to `t`. Without the hypothesis that no arrow
runs from `s` to `t`, no vertex separator exists, and with `c = 1` a direct arrow could be repeated
arbitrarily often in a packing.

The arrow types need not be finite, since the statements concern only the vertices visited by
walks.

## Main results

* `TauCeti.card_le_sum_of_not_reachableAvoiding`: **weak duality**, a family of `s`–`t` walks in
  which every vertex `v` other than `s` and `t` lies on at most `c v` members has at most as many
  members as the weight of any vertex separator.
* `TauCeti.exists_paths_vertexSeparator_sum_eq`: **vertex-capacitated Menger**, a packing and a
  vertex separator of equal size and weight.
* `TauCeti.card_le_card_of_not_reachableAvoiding`: weak duality for families of walks pairwise
  sharing no vertex other than `s` and `t`.
* `TauCeti.exists_paths_vertexSeparator_card_eq`: **Menger's theorem** for internally
  vertex-disjoint directed paths, in witness form.
* `TauCeti.forall_reachableAvoiding_iff_exists_paths`: its predicate form.

## Implementation notes

Weak duality is counting: each member of a packing visits a vertex of the separator, and the
separator vertex `v` is visited by at most `c v` members. For finite arrow types, apply
max-flow/min-cut to `TauCeti.vertexMengerCapacity`. A cut cheaper than the large capacity gives a
vertex separator of exactly its weight, and the path part of an integral flow projects to a packing
of its value (`TauCeti.PathCycleDecomposition.exists_paths_card_eq_val_vertexMenger`). For
possibly infinite arrow types, first replace the family by one with a single arrow from `v` to
`w` whenever `Q v w` is inhabited, which has walks with the same vertex sequences.

## References

* K. Menger, *Zur allgemeinen Kurventheorie*, Fund. Math. 10 (1927).
* L. R. Ford, D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962.
* A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*, Springer, 2003,
  Section 9.1.
-/

public section

namespace TauCeti

open Finset

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t : V}

/-! ### Vertex-capacitated Menger -/

/-- Vertex-capacitated Menger for finite arrow types. -/
private theorem exists_paths_vertexSeparator_sum_eq_of_finite [Finite V] [DecidableEq V]
    [∀ x y, Finite (Q x y)] (c : V → ℕ) (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Q s t) (X : Finset V), (∀ i, (P i).IsPath) ∧
      (∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) ∧
      s ∉ X ∧ t ∉ X ∧ ¬ReachableAvoiding Q (X : Set V) s t ∧ ∑ v ∈ X, c v = k := by
  have := Fintype.ofFinite V
  have (x y : V) : Fintype (Q x y) := Fintype.ofFinite _
  obtain ⟨f, S, hs, ht, hval⟩ := Flow.exists_val_eq_arrowSum
    (s := (s, true)) (t := (t, false)) (by simp) (vertexMengerCapacity_nonneg (Q := Q) c s t)
  obtain ⟨T, hsT, htT, hT⟩ := exists_arrowSum_vertexMengerCapacity_lt c hst hadj
  obtain ⟨hsX, htX, hX, hweight⟩ := vertexSeparator_of_arrowSum_vertexMengerCapacity_lt
    hst hs ht (hval ▸ (f.val_le_arrowSum hsT htT).trans_lt hT)
  obtain ⟨D⟩ := nonempty_pathCycleDecomposition (f := f.toFun) f.mem_Icc.1
  obtain ⟨k, P, hk, hp, -, husage⟩ := D.exists_paths_card_eq_val_vertexMenger hst
  refine ⟨k, P, SplitHom.cutVertices S, hp, fun v hvs hvt ↦ (husage v hvs hvt).2,
    hsX, htX, hX, ?_⟩
  exact_mod_cast (hk.trans (hval.trans hweight)).symm

/-- **Vertex-capacitated Menger's theorem for directed paths.** Let `s ≠ t` be vertices of an arrow
family on a finite vertex type, with no arrow from `s` to `t`, and let `c v` be a capacity on every
vertex. Some family of `k` directed `s`–`t` paths, in which every vertex `v` other than `s` and `t`
lies on at most `c v` members, and some set `X` of vertices avoiding `s` and `t`, whose deletion
leaves `t` unreachable from `s`, satisfy `∑ v ∈ X, c v = k`. By
`TauCeti.card_le_sum_of_not_reachableAvoiding`, the family is then largest and the separator of
least weight. -/
theorem exists_paths_vertexSeparator_sum_eq [Finite V] [DecidableEq V] (c : V → ℕ) (hst : s ≠ t)
    (hadj : IsEmpty (Q s t)) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Q s t) (X : Finset V), (∀ i, (P i).IsPath) ∧
      (∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) ∧
      s ∉ X ∧ t ∉ X ∧ ¬ReachableAvoiding Q (X : Set V) s t ∧ ∑ v ∈ X, c v = k := by
  -- Replace `Q` by the arrow family with one arrow from `v` to `w` whenever `Q v w` is inhabited,
  -- which has the same walks up to their vertex sequences.
  let R : V → V → Type := fun v w ↦ PLift (Nonempty (Q v w))
  let φ : @Prefunctor V ⟨Q⟩ V ⟨R⟩ := @Prefunctor.mk V ⟨Q⟩ V ⟨R⟩ id fun e ↦ ⟨⟨e⟩⟩
  let ψ : @Prefunctor V ⟨R⟩ V ⟨Q⟩ := @Prefunctor.mk V ⟨R⟩ V ⟨Q⟩ id fun e ↦ Classical.choice e.down
  obtain ⟨k, P, X, hP, hPv, hs, ht, hX, hk⟩ := exists_paths_vertexSeparator_sum_eq_of_finite
    (Q := R) c hst ⟨fun e ↦ hadj.false (Classical.choice e.down)⟩
  refine ⟨k, fun i ↦ @Prefunctor.mapPath V ⟨R⟩ V ⟨Q⟩ ψ s t (P i), X, fun i ↦ ?_,
    fun v hvs hvt ↦ ?_, hs, ht, fun h ↦ hX ?_, hk⟩
  · rw [ArrowWalk.isPath_def, ArrowWalk.vertices_mapPath_of_obj_eq_id ψ rfl]
    exact (ArrowWalk.isPath_def _).1 (hP i)
  · simpa only [ArrowWalk.vertices_mapPath_of_obj_eq_id ψ rfl] using hPv v hvs hvt
  · obtain ⟨p, hp⟩ := reachableAvoiding_def.1 h
    exact reachableAvoiding_def.2 ⟨@Prefunctor.mapPath V ⟨Q⟩ V ⟨R⟩ φ s t p,
      by rwa [ArrowWalk.vertices_mapPath_of_obj_eq_id φ rfl]⟩

/-! ### Internally vertex-disjoint paths -/

/-- **Weak duality for internally vertex-disjoint walks.** A family of `s`–`t` walks whose members
pairwise share no vertex other than `s` and `t` has at most `#X` members, for every set `X` of
vertices avoiding `s` and `t` whose deletion leaves `t` unreachable from `s`. -/
theorem card_le_card_of_not_reachableAvoiding {ι : Type*} [Fintype ι] {P : ι → ArrowWalk Q s t}
    (hP : Pairwise fun i j ↦ (P i).InternallyDisjoint (P j))
    {X : Finset V} (hs : s ∉ X) (ht : t ∉ X) (hX : ¬ReachableAvoiding Q (X : Set V) s t) :
    Fintype.card ι ≤ #X := by
  classical
  simpa using card_le_sum_of_not_reachableAvoiding (c := 1)
    (pairwise_internallyDisjoint_iff_card_filter_le_one.1 hP) hs ht hX

/-- **Menger's theorem for internally vertex-disjoint directed paths.** Let `s ≠ t` be vertices of
an arrow family on a finite vertex type, with no arrow from `s` to `t`. Some family of `k` distinct
directed `s`–`t` paths, pairwise sharing no vertex other than `s` and `t`, and some set of `k`
vertices avoiding `s` and `t`, whose deletion leaves `t` unreachable from `s`, exist. By
`TauCeti.card_le_card_of_not_reachableAvoiding`, the family is then largest and the separator
smallest. -/
theorem exists_paths_vertexSeparator_card_eq [Finite V] (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Q s t) (X : Finset V), Function.Injective P ∧
      (∀ i, (P i).IsPath) ∧
      (Pairwise fun i j ↦ (P i).InternallyDisjoint (P j)) ∧
      s ∉ X ∧ t ∉ X ∧ ¬ReachableAvoiding Q (X : Set V) s t ∧ #X = k := by
  classical
  obtain ⟨k, P, X, hP, hPv, hs, ht, hX, hk⟩ := exists_paths_vertexSeparator_sum_eq (Q := Q) 1 hst
    hadj
  have hdisj := pairwise_internallyDisjoint_iff_card_filter_le_one.2 hPv
  exact ⟨k, P, X, injective_of_pairwise_internallyDisjoint hdisj
    fun i ↦ (P i).exists_mem_vertices_ne_ne hst hadj, hP, hdisj, hs, ht, hX, by simpa using hk⟩

/-- **Menger's theorem for internally vertex-disjoint directed paths, predicate form.** Let `s` and
`t` be vertices of an arrow family on a finite vertex type. Then `t` stays reachable from `s` after
deleting any fewer than `k` vertices other than `s` and `t` exactly when there are `k` directed
`s`–`t` paths pairwise sharing no vertex other than `s` and `t`. For `s = t`, and when there is an
arrow from `s` to `t`, both sides hold, the paths being the trivial walk or `k` copies of the
one-arrow path. -/
theorem forall_reachableAvoiding_iff_exists_paths [Finite V] (k : ℕ) :
    (∀ X : Finset V, s ∉ X → t ∉ X → #X < k → ReachableAvoiding Q (X : Set V) s t) ↔
      ∃ P : Fin k → ArrowWalk Q s t, (∀ i, (P i).IsPath) ∧
        Pairwise fun i j ↦ (P i).InternallyDisjoint (P j) := by
  refine ⟨fun h ↦ ?_, fun ⟨P, _, hP⟩ X hs ht hX ↦ ?_⟩
  · rcases eq_or_ne s t with rfl | hst
    · exact ⟨fun _ ↦ .nil s, fun _ ↦ ArrowWalk.isPath_nil s, fun _ _ _ ↦
        ArrowWalk.internallyDisjoint_def.2 fun v hv _ ↦ Or.inl (by simpa using hv)⟩
    rcases isEmpty_or_nonempty (Q s t) with hadj | hne
    · obtain ⟨m, P, X, -, hP, hdisj, hs, ht, hX, hXm⟩ :=
        exists_paths_vertexSeparator_card_eq (Q := Q) hst hadj
      have hkm : k ≤ m := hXm ▸ not_lt.1 fun hlt ↦ hX (h X hs ht hlt)
      exact ⟨fun i ↦ P (Fin.castLE hkm i), fun i ↦ hP _,
        fun i j hij ↦ hdisj fun h ↦ hij (Fin.castLE_injective hkm h)⟩
    · refine ⟨fun _ ↦ (ArrowWalk.nil s).cons hne.some, fun _ ↦ ?_, fun _ _ _ ↦
        ArrowWalk.internallyDisjoint_def.2 fun v hv _ ↦ by simpa using hv⟩
      rw [ArrowWalk.isPath_def]
      simp [hst]
  · by_contra h
    exact hX.not_ge (by simpa using card_le_card_of_not_reachableAvoiding hP hs ht h)

end TauCeti
