/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Decomposition
public import TauCeti.Combinatorics.Network.MixedCapacity
import Mathlib.Tactic.Positivity

/-!
# The max-flow reduction for vertex-capacitated Menger

This file packages the standard reduction of vertex-capacitated path packing to max-flow. For
vertex capacities `c : V → ℕ`, every original arrow receives the integer capacity

`M = (∑ v, c v) + 1`.

A flow is additionally required to respect `c` at every nonterminal vertex. Vertex splitting
turns this into an ordinary flow problem: the split arrow of a nonterminal vertex `v` has capacity
`c v`, while original arrows receive capacity `M`. The mixed-capacity max-flow theorem then gives
a flow and a mixed separator of equal weight.

When there is no arrow directly from `s` to `t`, all nonterminal vertices form a separator of
weight at most `M - 1`. Hence the extremal value is below `M`. Every arrow in a mixed separator
costs `M`, so an attaining separator contains no arrows and is an ordinary vertex separator. This
is the cut certificate used in the vertex-capacitated form of Menger's theorem.

An integral flow for these capacities decomposes into paths and cycles. Discarding the cycles gives
as many `s`–`t` paths as the flow value, and the split-capacity constraint bounds the number of
paths through every nonterminal vertex by `c v`.

## Main definitions and results

* `TauCeti.vertexMengerBound`: the large capacity `(∑ v, c v) + 1`.
* `TauCeti.vertexMengerCapacity`: the constant capacity `vertexMengerBound c` on original arrows.
* `TauCeti.exists_vertexMengerFlow_vertexSeparator`: the max-flow reduction, producing an integral
  flow and an ordinary vertex separator of equal weight.
* `TauCeti.vertexMengerFlowOfPaths`: a vertex-capacity-respecting path packing gives a feasible
  flow of the same value.
* `TauCeti.Flow.exists_paths_card_eq_val_vertexMenger`: decomposition of such a flow into a
  vertex-capacity-respecting path packing of the same value.

## References

* J. Bang-Jensen and G. Gutin, *Digraphs: Theory, Algorithms and Applications*, Springer, 2000,
  Section 3.2.4.
* L. R. Ford and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962.
-/

public section

namespace TauCeti

open Finset

universe u v

variable {V : Type u} {Q : V → V → Type v} {s t : V}

/-! ### Weak duality -/

/-- **Weak duality for vertex-capacitated packings.** A family of `s`–`t` walks in which every
vertex `v` other than `s` and `t` lies on at most `c v` members has at most `∑ v ∈ X, c v`
members, for every set `X` of vertices avoiding `s` and `t` whose deletion leaves `t` unreachable
from `s`. -/
theorem card_le_sum_of_not_reachableAvoiding [DecidableEq V] {ι : Type*} [Fintype ι]
    {P : ι → ArrowWalk Q s t} {c : V → ℕ}
    (hP : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v) {X : Finset V} (hs : s ∉ X)
    (ht : t ∉ X) (hX : ¬ReachableAvoiding Q (X : Set V) s t) :
    Fintype.card ι ≤ ∑ v ∈ X, c v := by
  have h (i : ι) : ∃ v ∈ (P i).vertices, v ∈ X := by
    by_contra! h
    exact hX (reachableAvoiding_def.2 ⟨P i, fun v hv hvX ↦ h v hv hvX⟩)
  choose g hg hgX using h
  rw [← card_univ, card_eq_sum_card_fiberwise fun i _ ↦ hgX i]
  refine sum_le_sum fun v hv ↦ (card_le_card fun i hi ↦ ?_).trans
    (hP v (ne_of_mem_of_not_mem hv hs) (ne_of_mem_of_not_mem hv ht))
  simp only [mem_filter, mem_univ, true_and] at hi ⊢
  exact hi ▸ hg i

/-! ### The large arrow capacity -/

/-- One more than the sum of all vertex capacities, used as the capacity of every original arrow
in the vertex-Menger reduction. -/
def vertexMengerBound [Fintype V] (c : V → ℕ) : ℤ :=
  ∑ v, (c v : ℤ) + 1

/-- The large capacity in the vertex-Menger reduction is the sum of the vertex capacities plus
one. -/
theorem vertexMengerBound_def [Fintype V] (c : V → ℕ) :
    vertexMengerBound c = ∑ v, (c v : ℤ) + 1 :=
  (rfl)

/-- The large capacity in the vertex-Menger reduction is positive. -/
theorem vertexMengerBound_pos [Fintype V] (c : V → ℕ) : 0 < vertexMengerBound c := by
  rw [vertexMengerBound_def]
  positivity

/-- The sum of the capacities on any vertex set is smaller than the large capacity. -/
theorem sum_lt_vertexMengerBound [Fintype V] (c : V → ℕ) (X : Finset V) :
    ∑ v ∈ X, (c v : ℤ) < vertexMengerBound c := by
  rw [vertexMengerBound_def, Int.lt_add_one_iff]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ X) fun _ _ _ ↦ by positivity

/-- The capacity assignment that puts `vertexMengerBound c` on every original arrow. -/
def vertexMengerCapacity [Fintype V] (Q : V → V → Type v) (c : V → ℕ) :
    Assignment Q ℤ :=
  fun _ _ _ ↦ vertexMengerBound c

/-- Every original arrow has capacity `vertexMengerBound c`. -/
@[simp]
theorem vertexMengerCapacity_apply [Fintype V] (c : V → ℕ) {x y : V} (e : Q x y) :
    vertexMengerCapacity Q c e = vertexMengerBound c :=
  (rfl)

/-- The capacities on original arrows in the vertex-Menger reduction are nonnegative. -/
theorem vertexMengerCapacity_nonneg [Fintype V] (c : V → ℕ) :
    0 ≤ vertexMengerCapacity Q c :=
  fun _ _ _ ↦ (vertexMengerBound_pos c).le

/-! ### Cut certificates -/

/-- If there is no arrow directly from `s` to `t`, the set of all nonterminal vertices is a mixed
separator with no deleted arrows. -/
theorem isMixedSeparator_internalVertices_empty [Fintype V] [DecidableEq V]
    (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    IsMixedSeparator {v | v ≠ s ∧ v ≠ t} (∅ : Finset (Σ v w, Q v w)) s t := by
  refine isMixedSeparator_empty_iff.2 ⟨by simp, by simp, fun h ↦ ?_⟩
  obtain ⟨p, hp⟩ := reachableAvoiding_def.1 h
  obtain ⟨v, hv, hvs, hvt⟩ := p.exists_mem_vertices_ne_ne hst hadj
  exact hp v hv (by simp [hvs, hvt])

/-- A vertex-and-arrow set of weight below `vertexMengerBound c` contains no original arrow,
because each original arrow alone has that weight. -/
theorem eq_empty_of_vertexMengerWeight_lt [Fintype V] {c : V → ℕ}
    {X : Finset V} {F : Finset (Σ v w, Q v w)}
    (hlt : ∑ v ∈ X, (c v : ℤ) +
      ∑ a ∈ F, vertexMengerCapacity Q c a.2.2 < vertexMengerBound c) :
    F = ∅ := by
  by_contra hne
  obtain ⟨a, ha⟩ := ne_empty_iff_nonempty.1 hne
  have hM : 0 ≤ vertexMengerBound c := (vertexMengerBound_pos c).le
  have hMF : vertexMengerBound c ≤
      ∑ a ∈ F, vertexMengerCapacity Q c a.2.2 := by
    simpa using single_le_sum (f := fun _ : Σ v w, Q v w ↦ vertexMengerBound c)
      (fun _ _ ↦ hM) ha
  have hX : 0 ≤ ∑ v ∈ X, (c v : ℤ) := by positivity
  omega

/-- **The local vertex-Menger max-flow reduction.** For distinct vertices with no direct arrow,
there is an integral flow with capacity `vertexMengerBound c` on every arrow, respecting the
vertex capacities `c`, and an ordinary vertex separator whose weight equals the flow value.

The mixed-capacity max-flow theorem constructs a mixed separator. The nonterminal vertices give a
certificate below the large arrow capacity, forcing every arrow part of an attaining separator to
be empty. -/
theorem exists_vertexMengerFlow_vertexSeparator [Fintype V]
    [∀ x y, Fintype (Q x y)] (c : V → ℕ) (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    ∃ f : Flow (vertexMengerCapacity Q c) s t,
      f.RespectsVertexCapacity (fun v ↦ (c v : ℤ)) ∧
      ∃ X : Finset V, s ∉ X ∧ t ∉ X ∧
        ¬ReachableAvoiding Q (X : Set V) s t ∧ f.val = ∑ v ∈ X, (c v : ℤ) := by
  classical
  obtain ⟨f, hf, X, F, hXF, hval⟩ := Flow.exists_respectsVertexCapacity_val_eq
    (Q := Q) (cap := vertexMengerCapacity Q c) (c := fun v ↦ (c v : ℤ)) hst
    (vertexMengerCapacity_nonneg c) fun _ _ _ ↦ by positivity
  have hsep := isMixedSeparator_internalVertices_empty (Q := Q) hst hadj
  have hlt : f.val < vertexMengerBound c := by
    refine (hf.val_le hsep).trans_lt ?_
    simpa using sum_lt_vertexMengerBound c {v | v ≠ s ∧ v ≠ t}
  have hF : F = ∅ := eq_empty_of_vertexMengerWeight_lt (hval ▸ hlt)
  subst F
  obtain ⟨hs, ht, hX⟩ := isMixedSeparator_empty_iff.1 hXF
  refine ⟨f, hf, X, hs, ht, hX, ?_⟩
  simpa using hval

/-! ### Path packings and flows -/

/-- A capacity-respecting family of paths between nonadjacent distinct terminals has cardinality
at most the sum of all vertex capacities. -/
theorem card_le_sum_vertexCapacity_of_paths [Fintype V] [DecidableEq V] {c : V → ℕ} {k : ℕ}
    (P : Fin k → ArrowWalk Q s t)
    (husage : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v)
    (hst : s ≠ t) (hadj : IsEmpty (Q s t)) : k ≤ ∑ v, c v := by
  have hsep := isMixedSeparator_internalVertices_empty (Q := Q) hst hadj
  obtain ⟨hs, ht, hX⟩ := isMixedSeparator_empty_iff.1 hsep
  have hcard : k ≤ ∑ v ∈ {v | v ≠ s ∧ v ≠ t}, c v := by
    simpa using card_le_sum_of_not_reachableAvoiding husage hs ht hX
  refine hcard.trans ?_
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ Nat.zero_le _

/-- The flow carried by a vertex-capacity-respecting path packing in the vertex-Menger network.
Each path carries one unit, so the underlying assignment is the sum of its walk assignments. -/
noncomputable def vertexMengerFlowOfPaths [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] {c : V → ℕ} {k : ℕ}
    (P : Fin k → ArrowWalk Q s t) (hP : ∀ i, (P i).IsPath)
    (husage : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v)
    (hst : s ≠ t) (hadj : IsEmpty (Q s t)) : Flow (vertexMengerCapacity Q c) s t where
  toFun := ∑ i, walkAssignment (P i) (1 : ℤ)
  mem_Icc := ⟨
    fun x y e ↦ by
      simp only [Pi.zero_apply, Fintype.sum_apply]
      exact sum_nonneg fun i _ ↦
        walkAssignment_nonneg (P i) (q := (1 : ℤ)) zero_le_one x y e,
    fun x y e ↦ by
      simp only [Fintype.sum_apply]
      calc
        ∑ i, walkAssignment (P i) (1 : ℤ) e ≤ ∑ _i : Fin k, (1 : ℤ) :=
          sum_le_sum fun i _ ↦ walkAssignment_le (hP i).nodup_arrows zero_le_one e
        _ = k := by simp
        _ ≤ ∑ v, (c v : ℤ) := by
          exact_mod_cast card_le_sum_vertexCapacity_of_paths P husage hst hadj
        _ ≤ vertexMengerBound c := by rw [vertexMengerBound_def]; omega ⟩
  conserve v hvs hvt := by
    rw [excessAt_sum_walkAssignment]
    simp [hvs, hvt]
  excessAt_sink_nonneg := by
    rw [excessAt_sum_walkAssignment]
    simp [hst.symm]

/-- The assignment underlying the flow of a vertex-capacity-respecting path packing is the sum of
the unit walk assignments. -/
@[simp]
theorem vertexMengerFlowOfPaths_toFun [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] {c : V → ℕ} {k : ℕ}
    (P : Fin k → ArrowWalk Q s t) (hP : ∀ i, (P i).IsPath)
    (husage : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v)
    (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    (vertexMengerFlowOfPaths (Q := Q) (c := c) P hP husage hst hadj).toFun =
      ∑ i, walkAssignment (P i) (1 : ℤ) :=
  (rfl)

/-- The flow carried by a vertex-capacity-respecting path packing respects the prescribed vertex
capacities. -/
theorem respectsVertexCapacity_vertexMengerFlowOfPaths [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] {c : V → ℕ} {k : ℕ}
    (P : Fin k → ArrowWalk Q s t) (hP : ∀ i, (P i).IsPath)
    (husage : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v)
    (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    (vertexMengerFlowOfPaths P hP husage hst hadj).RespectsVertexCapacity
      (fun v ↦ (c v : ℤ)) := by
  rw [Flow.respectsVertexCapacity_iff]
  intro v hvs hvt
  rw [vertexMengerFlowOfPaths_toFun, arrowSum_sum]
  calc
    ∑ i, arrowSum (walkAssignment (P i) (1 : ℤ)) univ {v} =
        ∑ i, if v ∈ (P i).vertices then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro i _
      rw [arrowSum_walkAssignment_univ_singleton]
      split
      · rename_i hi
        rw [← ArrowWalk.map_target_arrows, List.count_eq_one_of_mem, one_nsmul]
        · rw [ArrowWalk.map_target_arrows]
          exact ((ArrowWalk.isPath_def _).1 (hP i)).tail
        · rw [ArrowWalk.vertices_eq_cons_map_target_arrows, List.mem_cons] at hi
          exact hi.resolve_left hvs
      · rename_i hi
        rw [List.count_eq_zero_of_not_mem, zero_nsmul]
        exact fun hv ↦ hi (List.mem_of_mem_tail hv)
    _ = (#{i | v ∈ (P i).vertices} : ℤ) := by simp
    _ ≤ c v := by exact_mod_cast husage v hvs hvt

/-- A vertex-capacity-respecting path packing gives a vertex-Menger flow whose value is the number
of paths. -/
@[simp]
theorem val_vertexMengerFlowOfPaths [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] {c : V → ℕ} {k : ℕ}
    (P : Fin k → ArrowWalk Q s t) (hP : ∀ i, (P i).IsPath)
    (husage : ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v)
    (hst : s ≠ t) (hadj : IsEmpty (Q s t)) :
    (vertexMengerFlowOfPaths P hP husage hst hadj).val = k := by
  rw [BoundedFlow.val_def, vertexMengerFlowOfPaths_toFun, excessAt_sum_walkAssignment]
  simp [hst.symm]

/-- An integral flow for the vertex-Menger arrow capacities that respects `c` decomposes into a
family of paths of the same value, with every nonterminal vertex `v` occurring on at most `c v`
members. -/
theorem Flow.exists_paths_card_eq_val_vertexMenger [Fintype V] [DecidableEq V]
    [∀ x y, Fintype (Q x y)] {c : V → ℕ}
    (f : Flow (vertexMengerCapacity Q c) s t)
    (hf : f.RespectsVertexCapacity (fun v ↦ (c v : ℤ))) :
    ∃ (k : ℕ) (P : Fin k → ArrowWalk Q s t), (k : ℤ) = f.val ∧
      (∀ i, (P i).IsPath) ∧
      ∀ v, v ≠ s → v ≠ t → #{i | v ∈ (P i).vertices} ≤ c v := by
  obtain ⟨k, P, hk, hP, -, hPv⟩ := f.exists_paths_card_eq_val_card_filter_le
  refine ⟨k, P, hk, hP, fun v hvs hvt ↦ ?_⟩
  exact_mod_cast (hPv v hvs).trans (hf.le hvs hvt)

end TauCeti
