/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import TauCeti.Combinatorics.SimpleGraph.Walk.Counting

import TauCeti.Data.Set.Card

/-!
# Counting paths and cycles in a graph of bounded degree

Let `G` be a graph whose vertices all have at most `k` neighbours. A path of length
`n ≥ 1` starting at `x` has at most `k` choices for its first step, and each later step must avoid
the vertex just left, which leaves at most `k - 1` choices. So at most `k (k - 1) ^ (n - 1)` paths
of length `n` start at `x`, and at most `(k - 1) ^ (n - 1)` of them have a prescribed second vertex.
The subtraction `k - 1` is the truncated subtraction of `ℕ`. A path starting at `x` is recorded as
an element of `Σ y, G.Walk x y`. Dropping the closing edge of a cycle gives a path with the
same first step, and the path determines the cycle.

## Main results

* `SimpleGraph.encard_setOfPred_isPath_length_getVert_one_le`: at most `(k - 1) ^ (n - 1)` paths of
  length `n` start at `x` and have second vertex `y`.
* `SimpleGraph.encard_setOfPred_isPath_length_le`: for `n ≠ 0`, at most `k (k - 1) ^ (n - 1)` paths
  of length `n` start at `x`.
* `SimpleGraph.encard_setOfPred_isCycle_length_snd_le`: at most `(k - 1) ^ (n - 2)` cycles of
  length `n` start at `x` and have second vertex `y`.

## References

* G. Grimmett, *Probability on Graphs*, 2nd ed., Cambridge University Press, 2018, inequality
  (3.5), p. 41.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A path of length `n + 1` from `x` with second vertex `y` is the step from `x` to `y` followed
by a path of length `n` from `y` that avoids `x`, so there are at most as many of the first kind as
of the second. -/
private theorem encard_setOfPred_isPath_getVert_one_le_encard (x y : V) (n : ℕ) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = y}.encard ≤
      {q : Σ z, G.Walk y z | q.2.IsPath ∧ q.2.length = n ∧ x ∉ q.2.support}.encard := by
  by_cases h : G.Adj x y
  swap
  · simp [Walk.setOfPred_sigma_getVert_one_eq_empty_of_not_adj h]
  refine (Set.encard_le_encard ?_).trans
    (Set.encard_image_le (fun q : Σ z, G.Walk y z => (⟨q.1, .cons h q.2⟩ : Σ z, G.Walk x z)) _)
  rintro ⟨z, _ | ⟨h', q⟩⟩ ⟨hp, hlen, hy⟩
  · simp at hlen
  · simp only [Walk.getVert_cons_succ, Walk.getVert_zero] at hy
    subst hy
    rw [Walk.cons_isPath_iff] at hp
    exact ⟨⟨z, q⟩, ⟨hp.1, by simpa using hlen, hp.2⟩, rfl⟩

/-- If all vertices have at most `k` neighbours, then at most `(k - 1) ^ n` paths of length
`n + 1` start at `x` and have second vertex `y`. -/
private theorem encard_setOfPred_isPath_length_succ_getVert_one_le {k : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (n : ℕ) (x y : V) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = y}.encard ≤
      ((k - 1) ^ n : ℕ) := by
  let : G.LocallyFinite := fun v => (Set.finite_of_encard_le_coe (hdeg v)).fintype
  classical
  induction n generalizing x y with
  | zero =>
    calc _ ≤ ({⟨y, .nil⟩} : Set (Σ z, G.Walk y z)).encard :=
          (encard_setOfPred_isPath_getVert_one_le_encard x y 0).trans <|
            Set.encard_le_encard fun q hq =>
              (Walk.setOfPred_sigma_length_eq_zero y).subset hq.2.1
      _ = ((k - 1) ^ 0 : ℕ) := by simp
  | succ n ih =>
    by_cases h : G.Adj x y
    swap
    · simp [Walk.setOfPred_sigma_getVert_one_eq_empty_of_not_adj h]
    -- The second vertex `z` of a path from `y` that avoids `x` is a neighbour of `y` other than
    -- `x`, and the paths with second vertex `z` are counted by the induction hypothesis.
    have hsub : {q : Σ z, G.Walk y z | q.2.IsPath ∧ q.2.length = n + 1 ∧ x ∉ q.2.support} ⊆
        ⋃ z ∈ (G.neighborFinset y).erase x,
          {q | q.2.IsPath ∧ q.2.length = n + 1 ∧ q.2.getVert 1 = z} := by
      rintro ⟨w, q⟩ ⟨hq, hlen, hx⟩
      obtain ⟨z, hz, hq'⟩ := Set.mem_iUnion₂.1 <|
        (Walk.setOfPred_sigma_length_eq_add_one y (fun q => q.2.IsPath) n).subset ⟨hq, hlen⟩
      refine Set.mem_biUnion (mem_erase.2 ⟨?_, (G.mem_neighborFinset y z).2 hz⟩) hq'
      rintro rfl
      exact hx (hq'.2.2 ▸ q.getVert_mem_support 1)
    have hcard : #((G.neighborFinset y).erase x) ≤ k - 1 := by
      rw [card_erase_of_mem ((mem_neighborFinset G y x).2 h.symm), card_neighborFinset_eq_degree]
      gcongr
      simpa [encard_neighborSet] using hdeg y
    rw [pow_succ']
    exact (encard_setOfPred_isPath_getVert_one_le_encard x y (n + 1)).trans <|
      (Set.encard_le_encard hsub).trans <| set_encard_biUnion_le_mul hcard fun z _ => ih y z

/-- If all vertices have at most `k` neighbours, then at most `(k - 1) ^ (n - 1)` paths of length
`n` start at `x` and have second vertex `y`. For `n = 0` the only such path is the empty walk,
whose vertex number `1` is `x`. -/
theorem encard_setOfPred_isPath_length_getVert_one_le {k : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (x y : V) (n : ℕ) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n ∧ q.2.getVert 1 = y}.encard ≤
      ((k - 1) ^ (n - 1) : ℕ) := by
  cases n with
  | zero =>
    have hsub : {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = 0 ∧ q.2.getVert 1 = y} ⊆
        {⟨x, .nil⟩} := fun q hq => (Walk.setOfPred_sigma_length_eq_zero x).subset hq.2.1
    exact (Set.encard_le_encard hsub).trans (by simp)
  | succ n => exact encard_setOfPred_isPath_length_succ_getVert_one_le hdeg n x y

/-- If all vertices have at most `k` neighbours, then for `n ≠ 0` at most `k (k - 1) ^ (n - 1)`
paths of length `n` start at `x`. -/
theorem encard_setOfPred_isPath_length_le {k : ℕ} (hdeg : ∀ v, (G.neighborSet v).encard ≤ k)
    (x : V) {n : ℕ} (hn : n ≠ 0) :
    {q : Σ z, G.Walk x z | q.2.IsPath ∧ q.2.length = n}.encard ≤ (k * (k - 1) ^ (n - 1) : ℕ) := by
  let : G.LocallyFinite := fun v => (Set.finite_of_encard_le_coe (hdeg v)).fintype
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hcard : #(G.neighborFinset x) ≤ k := by
    simpa [encard_neighborSet] using hdeg x
  exact (Set.encard_le_encard <| (Walk.setOfPred_sigma_length_eq_add_one x _ n).subset.trans <|
    Set.iUnion₂_mono' fun y hy => ⟨y, (G.mem_neighborFinset x y).2 hy, le_rfl⟩).trans <|
      set_encard_biUnion_le_mul hcard fun y _ =>
        encard_setOfPred_isPath_length_succ_getVert_one_le hdeg n x y

/-- If all vertices have at most `k` neighbours, then at most `(k - 1) ^ (n - 2)` cycles of
length `n` start with the step from `x` to `y`. -/
theorem encard_setOfPred_isCycle_length_snd_le {k : ℕ}
    (hdeg : ∀ v, (G.neighborSet v).encard ≤ k) (x y : V) (n : ℕ) :
    {c : G.Walk x x | c.IsCycle ∧ c.length = n ∧ c.snd = y}.encard ≤
      ((k - 1) ^ (n - 2) : ℕ) := by
  have h := encard_setOfPred_isPath_length_getVert_one_le hdeg x y (n - 1)
  rw [Nat.sub_sub] at h
  refine le_trans (Set.encard_le_encard_of_injOn
    (f := fun c => (⟨c.penultimate, c.dropLast⟩ : Σ z, G.Walk x z)) ?_ ?_) h
  · rintro c ⟨hc, rfl, hsnd⟩
    refine ⟨hc.isPath_dropLast, Walk.length_dropLast c, ?_⟩
    rw [← hsnd]
    exact Walk.snd_dropLast_eq_snd c.length_ne_one
  · rintro c₁ ⟨hc₁, -⟩ c₂ ⟨hc₂, -⟩ he
    have hs : c₁.dropLast.support = c₂.dropLast.support :=
      congrArg (fun q : Σ z, G.Walk x z => q.2.support) he
    apply Walk.support_injective
    rw [← Walk.support_dropLast_concat hc₁.not_nil, ← Walk.support_dropLast_concat hc₂.not_nil, hs]

end SimpleGraph
