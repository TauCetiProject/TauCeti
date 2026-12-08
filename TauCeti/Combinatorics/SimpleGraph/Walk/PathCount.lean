/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting paths in a graph of bounded degree

Let `G` be a graph whose vertices all have at most `k` neighbours. A path of length
`n ≥ 1` starting at `x` has at most `k` choices for its first step, and each later step must avoid
the vertex just left, which leaves at most `k - 1` choices. So at most `k (k - 1) ^ (n - 1)` paths
of length `n` start at `x`, and at most `(k - 1) ^ (n - 1)` of them have a prescribed second vertex.
The subtraction `k - 1` is the truncated subtraction of `ℕ`. A path starting at `x` is recorded as
an element of `Σ y, G.Walk x y`.

If the connected component of `x` is infinite and the ball of radius `n` around `x` is finite, then
a shortest path from `x` to a vertex outside this ball has length at least `n`, and its first `n`
steps form a path of length `n`.

## Main results

* `SimpleGraph.encard_setOf_isPath_length_getVert_one_le`: at most `(k - 1) ^ (n - 1)` paths of
  length `n` start at `x` and have second vertex `y`.
* `SimpleGraph.encard_setOf_isPath_length_le`: for `n ≠ 0`, at most `k (k - 1) ^ (n - 1)` paths
  of length `n` start at `x`.
* `SimpleGraph.exists_isPath_length_eq_of_infinite_supp`: if the connected component of `x` is
  infinite and the ball of radius `n` around `x` is finite, then some path of length `n` starts
  at `x`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, Section 3.1,
  inequality (3.5).
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- No walk of positive length from `x` has a second vertex `y` that is not a neighbour of `x`. -/
private theorem setOf_length_getVert_one_eq_empty {x y : V} (h : ¬G.Adj x y)
    (P : (Σ z, G.Walk x z) → Prop) (n : ℕ) :
    {q : Σ z, G.Walk x z | P q ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = y} = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro ⟨z, p⟩ ⟨-, hlen, hy⟩
  exact h (by simpa [hy] using p.adj_getVert_succ (i := 0) (lt_of_lt_of_eq n.succ_pos hlen.symm))

/-- A path of length `n + 1` from `x` with second vertex `y` is the step from `x` to `y` followed
by a path of length `n` from `y` that avoids `x`, so there are at most as many of the first kind as
of the second. -/
private theorem encard_setOf_isPath_getVert_one_le_encard (x y : V) (n : ℕ) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = y}.encard ≤
      {q : Σ z, G.Walk y z | q.2.IsPath ∧ q.2.length = n ∧ x ∉ q.2.support}.encard := by
  by_cases h : G.Adj x y
  swap
  · simp [setOf_length_getVert_one_eq_empty h]
  refine (Set.encard_le_encard ?_).trans
    (Set.encard_image_le (fun q : Σ z, G.Walk y z => (⟨q.1, .cons h q.2⟩ : Σ z, G.Walk x z)) _)
  rintro ⟨z, _ | ⟨h', q⟩⟩ ⟨hp, hlen, hy⟩
  · simp at hlen
  · simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hy
    subst hy
    rw [Walk.cons_isPath_iff] at hp
    exact ⟨⟨z, q⟩, ⟨hp.1, by simpa using hlen, hp.2⟩, rfl⟩

/-- The only walk of length `0` from `x` is the empty walk at `x`. -/
private theorem setOf_length_eq_zero_subset (x : V) :
    {q : Σ z, G.Walk x z | q.2.length = 0} ⊆ {⟨x, .nil⟩} := by
  rintro ⟨z, _ | _⟩ hp
  · rfl
  · simp at hp

/-- The second vertex of a walk of positive length from `y` is a neighbour of `y`. -/
private theorem setOf_length_succ_subset [G.LocallyFinite] (y : V) (P : (Σ z, G.Walk y z) → Prop)
    (n : ℕ) : {q : Σ z, G.Walk y z | P q ∧ q.2.length = n + 1} ⊆
      ⋃ z ∈ G.neighborFinset y, {q | P q ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = z} := by
  rintro ⟨w, q⟩ ⟨hP, hlen⟩
  refine Set.mem_biUnion (x := q.getVert 1) ?_ ⟨hP, hlen, rfl⟩
  simpa using q.adj_getVert_succ (i := 0) (lt_of_lt_of_eq n.succ_pos hlen.symm)

/-- In a locally finite graph, a vertex with at most `k` neighbours has degree at most `k`. -/
private theorem degree_le_of_encard_neighborSet_le [G.LocallyFinite] {k : ℕ} {v : V}
    (h : (G.neighborSet v).encard ≤ k) : G.degree v ≤ k := by
  simpa using h

/-- If all vertices have at most `k` neighbours, then at most `(k - 1) ^ n` paths of length
`n + 1` start at `x` and have second vertex `y`. -/
private theorem encard_setOf_isPath_length_succ_getVert_one_le [G.LocallyFinite] {k : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (n : ℕ) (x y : V) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = y}.encard ≤
      ((k - 1) ^ n : ℕ) := by
  classical
  induction n generalizing x y with
  | zero =>
    calc _ ≤ ({⟨y, .nil⟩} : Set (Σ z, G.Walk y z)).encard :=
          (encard_setOf_isPath_getVert_one_le_encard x y 0).trans <|
            Set.encard_le_encard fun q hq => setOf_length_eq_zero_subset y hq.2.1
      _ = ((k - 1) ^ 0 : ℕ) := by simp
  | succ n ih =>
    by_cases h : G.Adj x y
    swap
    · simp [setOf_length_getVert_one_eq_empty h]
    -- The second vertex `z` of a path from `y` that avoids `x` is a neighbour of `y` other than
    -- `x`, and the paths with second vertex `z` are counted by the induction hypothesis.
    have hsub : {q : Σ z, G.Walk y z | q.2.IsPath ∧ q.2.length = n + 1 ∧ x ∉ q.2.support} ⊆
        ⋃ z ∈ (G.neighborFinset y).erase x,
          {q | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = z} := by
      rintro ⟨w, q⟩ ⟨hq, hlen, hx⟩
      obtain ⟨z, hz, hq'⟩ := Set.mem_iUnion₂.1 <|
        setOf_length_succ_subset y (fun q => q.2.IsPath) n ⟨hq, hlen⟩
      refine Set.mem_biUnion (mem_erase.2 ⟨?_, hz⟩) hq'
      rintro rfl
      exact hx (hq'.2.2 ▸ q.getVert_mem_support 1)
    calc _ ≤ ∑ z ∈ (G.neighborFinset y).erase x,
          {q : Σ w, G.Walk y w | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = z}.encard :=
          (encard_setOf_isPath_getVert_one_le_encard x y (n + 1)).trans <|
            (Set.encard_le_encard hsub).trans (set_encard_biUnion_le _ _)
      _ ≤ #((G.neighborFinset y).erase x) • (((k - 1) ^ n : ℕ) : ℕ∞) :=
          sum_le_card_nsmul _ _ _ fun z _ => ih y z
      _ ≤ ((k - 1) ^ (n + 1) : ℕ) := by
          rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le, pow_succ',
            card_erase_of_mem ((mem_neighborFinset G y x).2 h.symm),
            card_neighborFinset_eq_degree]
          gcongr
          exact degree_le_of_encard_neighborSet_le (hdeg y)

/-- If all vertices have at most `k` neighbours, then at most `(k - 1) ^ (n - 1)` paths of length
`n` start at `x` and have second vertex `y`. For `n = 0` the only such path is the empty walk,
whose vertex number `1` is `x`. -/
theorem encard_setOf_isPath_length_getVert_one_le {k : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (x y : V) (n : ℕ) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n ∧ q.2.getVert 1 = y}.encard ≤
      ((k - 1) ^ (n - 1) : ℕ) := by
  cases n with
  | zero =>
    have hsub : {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = 0 ∧ q.2.getVert 1 = y} ⊆
        {⟨x, .nil⟩} := fun q hq => setOf_length_eq_zero_subset x hq.2.1
    exact (Set.encard_le_encard hsub).trans (by simp)
  | succ n =>
    let : G.LocallyFinite := fun v => (Set.finite_of_encard_le_coe (hdeg v)).fintype
    exact encard_setOf_isPath_length_succ_getVert_one_le hdeg n x y

/-- If all vertices have at most `k` neighbours, then for `n ≠ 0` at most `k (k - 1) ^ (n - 1)`
paths of length `n` start at `x`. -/
theorem encard_setOf_isPath_length_le {k : ℕ} (hdeg : ∀ v, (G.neighborSet v).encard ≤ k)
    (x : V) {n : ℕ} (hn : n ≠ 0) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n}.encard ≤ (k * (k - 1) ^ (n - 1) : ℕ) := by
  let : G.LocallyFinite := fun v => (Set.finite_of_encard_le_coe (hdeg v)).fintype
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  calc _ ≤ ∑ y ∈ G.neighborFinset x,
        {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = y}.encard :=
        (Set.encard_le_encard (setOf_length_succ_subset x _ n)).trans (set_encard_biUnion_le _ _)
    _ ≤ #(G.neighborFinset x) • (((k - 1) ^ n : ℕ) : ℕ∞) :=
        sum_le_card_nsmul _ _ _ fun y _ => encard_setOf_isPath_length_succ_getVert_one_le hdeg n x y
    _ ≤ (k * (k - 1) ^ (n + 1 - 1) : ℕ) := by
        rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.cast_le, card_neighborFinset_eq_degree,
          Nat.add_sub_cancel]
        gcongr
        exact degree_le_of_encard_neighborSet_le (hdeg x)

/-- If the connected component of `x` is infinite and the ball of radius `n` around `x` is
finite, then some path of length `n` starts at `x`: the first `n` steps of a shortest path from `x`
to a vertex of the component outside the ball. -/
theorem exists_isPath_length_eq_of_infinite_supp {x : V} {n : ℕ}
    (hball : (G.ball x n).Finite) (h : (G.connectedComponentMk x).supp.Infinite) :
    ∃ q : Σ y, G.Walk x y, q.2.IsPath ∧ q.2.length = n := by
  obtain ⟨v, hv, hvb⟩ := (h.sdiff hball).nonempty
  have hr : G.Reachable x v := by
    simpa [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, reachable_comm] using hv
  obtain ⟨p, hp, hlen⟩ := hr.exists_path_of_dist
  rw [mem_ball, not_lt, edist_comm, ← hr.coe_dist_eq_edist] at hvb
  have hn : n ≤ G.dist x v := by exact_mod_cast hvb
  exact ⟨⟨_, p.take n⟩, hp.take n, by simp only [Walk.take_length]; omega⟩

end SimpleGraph
