/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import TauCeti.Combinatorics.PlanarMatching.Counting
public import TauCeti.Combinatorics.SimpleGraph.EndpointWalk
public import TauCeti.Combinatorics.SimpleGraph.WalkFrom
import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic

/-!
# Walk counts on a path graph

On the path graph with vertices `0, …, N`, the number of `n`-step walks from `0` to `k`
is the ballot number `TauCeti.halfCount n k`, provided `n ≤ N`. Thus the sum of the
squares of the endpoint multiplicities is `catalan n`. These are the block sizes and
total dimension of the path algebra used in the Temperley–Lieb half-line model: a
cutoff at least `n` does not affect walks of length `n` starting at zero.

The proof uses the adjacency-matrix walk-counting theorem and the existing ballot
recurrence, including the vanishing of the upper boundary term.

On the five-vertex path `A_5 = pathGraph 5`, walks with more than four steps feel the upper end,
and the walk counts from `0` instead grow like powers of `3`: after two steps the multiplicity
vector `(x, y, z)` on the even vertices `0, 2, 4` becomes `(x + y, x + 2y + z, y + z)`, and
similarly on the odd vertices.

## Main results

* `TauCeti.card_walk_length_pathGraph`: the `n`-step walks from `0` to `v` are counted by a ballot
  number.
* `TauCeti.sum_sq_card_walk_length_pathGraph`: the squared endpoint multiplicities of `n`-step
  walks from `0` sum to `catalan n`.
* `SimpleGraph.card_endpointWalk_pathGraph_two`: enumeration of `n`-step walks on `pathGraph 2`.
* `SimpleGraph.card_endpointWalk_pathGraph_five_odd`,
  `SimpleGraph.card_endpointWalk_pathGraph_five_even` and
  `SimpleGraph.sum_sq_card_endpointWalk_pathGraph_five`: on `A_5 = pathGraph 5` the walks from `0`
  of length `2k + 1` end at `1` and `3` with multiplicities `(3 ^ k ± 1) / 2`, those of length
  `2k + 2` end at `0`, `2` and `4` with multiplicities `(3 ^ k + 1) / 2`, `3 ^ k` and
  `(3 ^ k - 1) / 2`, and the squared multiplicities of the `n`-step walks sum to
  `(3 ^ (n - 1) + 1) / 2`. These are the block sizes and the dimension of the Jones quotient of
  the Temperley–Lieb algebra at loop value `√3 = 2 cos (π / 6)`.
* `SimpleGraph.IsWalkFrom.exists_isWalkFrom_pathGraph_of_val_eq_add_one`: if a walk from `0`
  recorded by its vertex sequence, with `m + 1` steps, ends at `v + 1`, then some walk from `0`
  with `m` steps ends at `v`.

## References

* D. Penneys, *Unitary Quantum Symmetries Lite*, Part I, Chapter 4, §4.4.
* F. M. Goodman, P. de la Harpe and V. F. R. Jones, *Coxeter graphs and towers of
  algebras*, MSRI Publications 14, Springer, 1989.
-/

public section

namespace TauCeti

open Finset SimpleGraph

/-- The ballot vector evolves under the path adjacency matrix by one step, before
the upper boundary can affect the count at `v`. -/
private theorem sum_neighborFinset_pathGraph_halfCount {N n : ℕ}
    (v : Fin (N + 1)) (hn : n + v < 2 * N + 1) :
    ∑ u ∈ (pathGraph (N + 1)).neighborFinset v, halfCount n u = halfCount (n + 1) v := by
  rw [neighborFinset_eq_filter, sum_filter]
  simp only [pathGraph_adj]
  rw [Fin.sum_univ_eq_sum_range
    (fun j ↦ if v.val + 1 = j ∨ j + 1 = v.val then halfCount n j else 0)]
  have h (j : ℕ) :
      (if v.val + 1 = j ∨ j + 1 = v.val then halfCount n j else 0) =
        (if v.val + 1 = j then halfCount n j else 0) +
          (if j + 1 = v.val then halfCount n j else 0) := by
    split_ifs <;> omega
  simp_rw [h]
  rw [sum_add_distrib, sum_ite_eq]
  have hu : (if v.val + 1 ∈ range (N + 1) then halfCount n (v.val + 1) else 0) =
      halfCount n (v.val + 1) := by
    split_ifs with hv
    · rfl
    · symm
      apply halfCount_eq_zero_of_lt
      simp only [mem_range, not_lt] at hv
      omega
  rw [hu]
  obtain ⟨_ | k, hk⟩ := v
  · simp [halfCount_succ_zero]
  · simp only [Nat.add_right_cancel_iff]
    rw [sum_ite_eq', ite_eq_left (mem_range.mpr (by omega)), halfCount_succ_succ]
    simpa only [Nat.add_assoc, Nat.reduceAdd] using add_comm (halfCount n (k + 2)) (halfCount n k)

/-- The ballot formula for the entries of a path adjacency-matrix power starting at zero.
The bound ensures that a walk cannot cross the upper boundary and return to `v`. -/
theorem pathGraph_adjMatrix_pow_apply_zero_eq_halfCount {N n : ℕ} {v : Fin (N + 1)}
    (hn : n + v ≤ 2 * N + 1) :
    ((pathGraph (N + 1)).adjMatrix ℕ ^ n) 0 v = halfCount n v := by
  induction n generalizing v with
  | zero =>
    obtain ⟨_ | k, hk⟩ := v
    · simp
    · simp
  | succ n ih =>
    rw [pow_succ, mul_adjMatrix_apply]
    rw [sum_congr rfl fun u hu ↦ ih (v := u) (by
      have hadj := ((pathGraph (N + 1)).mem_neighborFinset v u).mp hu
      rw [pathGraph_adj] at hadj
      omega)]
    exact sum_neighborFinset_pathGraph_halfCount v (by omega)

/-- The number of length-`n` walks from the end vertex of a path graph to `v` is a
ballot number, as long as no walk can cross the upper boundary and return to `v`. -/
theorem card_walk_length_pathGraph {N n : ℕ} {v : Fin (N + 1)}
    (hn : n + v ≤ 2 * N + 1) :
    Fintype.card {p : (pathGraph (N + 1)).Walk 0 v | p.length = n} = halfCount n v := by
  calc
    _ = ((pathGraph (N + 1)).adjMatrix ℕ ^ n) 0 v := by
      simpa only [Nat.cast_id] using
        (adjMatrix_pow_apply_eq_card_walk (G := pathGraph (N + 1)) n 0 v (α := ℕ)).symm
    _ = halfCount n v := pathGraph_adjMatrix_pow_apply_zero_eq_halfCount hn

/-- The sum of the squared endpoint multiplicities of `n`-step walks on a path graph
with at least `n + 1` vertices is the Catalan number `catalan n`. In the half-line
path algebra these are precisely the dimensions of its matrix blocks. -/
theorem sum_sq_card_walk_length_pathGraph {N n : ℕ} (hn : n ≤ N) :
    ∑ v : Fin (N + 1),
      Fintype.card {p : (pathGraph (N + 1)).Walk 0 v | p.length = n} ^ 2 = catalan n := by
  have hcard (v : Fin (N + 1)) := card_walk_length_pathGraph (n := n) (v := v) (by omega)
  simp_rw [hcard]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ halfCount n k ^ 2)]
  calc
    ∑ k ∈ range (N + 1), halfCount n k ^ 2 =
        ∑ k ∈ range (n + 1), halfCount n k ^ 2 := by
      symm
      apply sum_subset (range_mono (by omega))
      intro k _ hk
      simp only [mem_range, not_lt] at hk
      simp [halfCount_eq_zero_of_lt (by omega : n < k)]
    _ = catalan n := sum_halfCount_sq n

end TauCeti

namespace SimpleGraph

/-- The ballot count for walks recorded as vertex sequences. The length bound allows a walk to
reach the upper boundary, but is too short to cross it and return to `v`. -/
theorem card_endpointWalk_pathGraph_eq_halfCount {N n : ℕ} (v : Fin (N + 1))
    (hn : n + v ≤ 2 * N + 1) :
    Fintype.card ((pathGraph (N + 1)).EndpointWalk 0 n v) = TauCeti.halfCount n v := by
  let e : (pathGraph (N + 1)).EndpointWalk 0 n v ≃
      {s : Fin (n + 1) → Fin (N + 1) // (pathGraph (N + 1)).IsWalkFrom 0 s ∧
        s (Fin.last n) = v} :=
    ⟨fun w ↦ ⟨w, w.isWalkFrom, w.apply_last⟩, fun s ↦ ⟨s, s.property.1, s.property.2⟩,
      fun w ↦ EndpointWalk.ext fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr e, card_isWalkFrom_eq_adjMatrix_pow_apply,
    TauCeti.pathGraph_adjMatrix_pow_apply_zero_eq_halfCount hn]

/-- On the path graph, if a walk from `0` with `m + 1` steps ends at `v + 1`, then some walk from
`0` with `m` steps ends at `v`. -/
theorem IsWalkFrom.exists_isWalkFrom_pathGraph_of_val_eq_add_one {k : ℕ} :
    ∀ {m : ℕ} {s : Fin (m + 2) → Fin (k + 1)}, (pathGraph (k + 1)).IsWalkFrom 0 s →
      ∀ {v : Fin (k + 1)}, (s (Fin.last (m + 1))).val = v.val + 1 →
        ∃ p : Fin (m + 1) → Fin (k + 1), (pathGraph (k + 1)).IsWalkFrom 0 p ∧ p (Fin.last m) = v
  | 0, s, hs, v, hv => by
    have h := hs.adj (a := 0) (b := Fin.last (0 + 1)) (by simp)
    rw [hs.apply_zero, pathGraph_adj] at h
    refine ⟨fun _ ↦ 0, (isWalkFrom_zero _).2 rfl, Fin.ext ?_⟩
    simp only [Fin.val_zero] at h ⊢
    omega
  | m + 1, s, hs, v, hv => by
    have h := hs.adj (a := (Fin.last (m + 1)).castSucc) (b := Fin.last (m + 1 + 1))
      (by simp)
    rw [pathGraph_adj] at h
    by_cases hu : (s (Fin.last (m + 1)).castSucc).val = v.val
    · exact ⟨Fin.init s, hs.init, Fin.ext hu⟩
    · obtain ⟨p, hp, hpv⟩ := hs.init.exists_isWalkFrom_pathGraph_of_val_eq_add_one
        (v := ⟨v.val + 1, by omega⟩) (by simp only [Fin.init_def]; omega)
      refine ⟨Fin.snoc p v, (isWalkFrom_snoc _ _).2 ⟨hp, ?_⟩, Fin.snoc_last _ _⟩
      rw [hpv, pathGraph_adj]
      exact Or.inr rfl

/-- On the two-vertex path `pathGraph 2`, there is one `n`-step walk from `0` to `v` iff
`v.val = n % 2`. -/
theorem card_endpointWalk_pathGraph_two (n : ℕ) (v : Fin 2) :
    Fintype.card ((pathGraph 2).EndpointWalk 0 n v) = if v.val = n % 2 then 1 else 0 := by
  induction n generalizing v with
  | zero => rw [card_endpointWalk_zero]; fin_cases v <;> simp
  | succ n ih =>
    rw [card_endpointWalk_succ]; simp_rw [ih]; rw [sum_neighborFinset_pathGraph]
    fin_cases v <;> simp <;> split_ifs <;> omega

/-- On `A_5 = pathGraph 5`, the walks from the end vertex `0` in a parametrised closed form:
writing `3 ^ k = 2 * b + 1`, the `(2 * k + 1)`-step walks end at `1` and `3` with multiplicities
`b + 1` and `b`, and the `(2 * k + 2)`-step walks end at `0`, `2` and `4` with multiplicities
`b + 1`, `2 * b + 1` and `b`. -/
private theorem exists_card_endpointWalk_pathGraph_five (k : ℕ) :
    ∃ b : ℕ, 3 ^ k = 2 * b + 1 ∧
      (∀ v : Fin 5, Fintype.card ((pathGraph 5).EndpointWalk 0 (2 * k + 1) v) =
        if v = 1 then b + 1 else if v = 3 then b else 0) ∧
      ∀ v : Fin 5, Fintype.card ((pathGraph 5).EndpointWalk 0 (2 * k + 2) v) =
        if v = 0 then b + 1 else if v = 2 then 2 * b + 1 else if v = 4 then b else 0 := by
  have hstep (n : ℕ) (v : Fin 5) : Fintype.card ((pathGraph 5).EndpointWalk 0 (n + 1) v) =
      (if h : 0 < (v : ℕ) then Fintype.card ((pathGraph 5).EndpointWalk 0 n ⟨v - 1, by omega⟩)
        else 0) +
      (if h : (v : ℕ) + 1 < 5 then Fintype.card ((pathGraph 5).EndpointWalk 0 n ⟨v + 1, h⟩)
        else 0) := by
    rw [card_endpointWalk_succ, sum_neighborFinset_pathGraph]
  -- From odd length to the next even length.
  have hodd {n b : ℕ} (h : ∀ v : Fin 5, Fintype.card ((pathGraph 5).EndpointWalk 0 n v) =
      if v = 1 then b + 1 else if v = 3 then b else 0) (v : Fin 5) :
      Fintype.card ((pathGraph 5).EndpointWalk 0 (n + 1) v) =
        if v = 0 then b + 1 else if v = 2 then 2 * b + 1 else if v = 4 then b else 0 := by
    rw [hstep]
    fin_cases v <;> simp [h, two_mul, add_right_comm]
  induction k with
  | zero =>
    have h1 (v : Fin 5) : Fintype.card ((pathGraph 5).EndpointWalk 0 1 v) =
        if v = 1 then 0 + 1 else if v = 3 then 0 else 0 := by
      rw [hstep]
      fin_cases v <;> simp
    exact ⟨0, rfl, h1, hodd h1⟩
  | succ k ih =>
    obtain ⟨b, hb, -, heven⟩ := ih
    have h (v : Fin 5) : Fintype.card ((pathGraph 5).EndpointWalk 0 (2 * (k + 1) + 1) v) =
        if v = 1 then 3 * b + 1 + 1 else if v = 3 then 3 * b + 1 else 0 := by
      rw [show 2 * (k + 1) + 1 = 2 * k + 2 + 1 by ring, hstep]
      fin_cases v <;> simp [heven] <;> omega
    exact ⟨3 * b + 1, by rw [pow_succ, hb]; ring, h, hodd h⟩

/-- **Walks of odd length on `A_5`**: the `(2 * k + 1)`-step walks from the end vertex `0` of
`pathGraph 5` end at `1` with multiplicity `(3 ^ k + 1) / 2` and at `3` with multiplicity
`(3 ^ k - 1) / 2`. -/
theorem card_endpointWalk_pathGraph_five_odd (k : ℕ) (v : Fin 5) :
    Fintype.card ((pathGraph 5).EndpointWalk 0 (2 * k + 1) v) =
      if v = 1 then (3 ^ k + 1) / 2 else if v = 3 then (3 ^ k - 1) / 2 else 0 := by
  obtain ⟨b, hb, h, -⟩ := exists_card_endpointWalk_pathGraph_five k
  rw [h, hb]
  split_ifs <;> omega

/-- **Walks of even positive length on `A_5`**: the `(2 * k + 2)`-step walks from the end vertex
`0` of `pathGraph 5` end at `0` with multiplicity `(3 ^ k + 1) / 2`, at `2` with multiplicity
`3 ^ k` and at `4` with multiplicity `(3 ^ k - 1) / 2`. -/
theorem card_endpointWalk_pathGraph_five_even (k : ℕ) (v : Fin 5) :
    Fintype.card ((pathGraph 5).EndpointWalk 0 (2 * k + 2) v) =
      if v = 0 then (3 ^ k + 1) / 2 else if v = 2 then 3 ^ k
        else if v = 4 then (3 ^ k - 1) / 2 else 0 := by
  obtain ⟨b, hb, -, h⟩ := exists_card_endpointWalk_pathGraph_five k
  rw [h, hb]
  split_ifs <;> omega

/-- On `A_5 = pathGraph 5`, twice the sum of the squared endpoint multiplicities of the `n`-step
walks from the end vertex `0` is `3 ^ (n - 1) + 1`. -/
theorem two_mul_sum_sq_card_endpointWalk_pathGraph_five (n : ℕ) :
    2 * ∑ v : Fin 5, Fintype.card ((pathGraph 5).EndpointWalk 0 n v) ^ 2 = 3 ^ (n - 1) + 1 := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' n
    · obtain ⟨b, hb, h, -⟩ := exists_card_endpointWalk_pathGraph_five k
      rw [Nat.add_sub_cancel, pow_mul', hb]
      simp [Fin.sum_univ_five, h]
      ring
    · obtain ⟨b, hb, -, h⟩ := exists_card_endpointWalk_pathGraph_five k
      rw [Nat.add_sub_cancel, pow_succ, pow_mul', hb, show 2 * k + 1 + 1 = 2 * k + 2 by ring]
      simp [Fin.sum_univ_five, h]
      ring

/-- **The squared walk counts on `A_5`**: the squared endpoint multiplicities of the `n`-step
walks from the end vertex `0` of `pathGraph 5` sum to `(3 ^ (n - 1) + 1) / 2`, that is
`1, 1, 2, 5, 14, 41, …`. -/
theorem sum_sq_card_endpointWalk_pathGraph_five (n : ℕ) :
    ∑ v : Fin 5, Fintype.card ((pathGraph 5).EndpointWalk 0 n v) ^ 2 = (3 ^ (n - 1) + 1) / 2 := by
  rw [← two_mul_sum_sq_card_endpointWalk_pathGraph_five, Nat.mul_div_cancel_left _ two_pos]

end SimpleGraph
