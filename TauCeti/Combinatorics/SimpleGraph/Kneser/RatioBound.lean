/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.IndepNum
public import TauCeti.Combinatorics.SimpleGraph.Kneser
import TauCeti.Combinatorics.SimpleGraph.Kneser.ErdosKoRado
import TauCeti.Combinatorics.SimpleGraph.Spectrum.Johnson
import TauCeti.Data.Nat.Choose.Basic

/-!
# The Kneser graphs attain Hoffman's ratio bound

Let `α` have `n` elements and let `1 ≤ k` with `2k ≤ n`. The Kneser graph `KG(n, k)` is
`d`-regular on `C(n, k)` vertices with `d = C(n - k, k)` (`TauCeti.isRegularOfDegree_kneserGraph`),
its smallest adjacency eigenvalue is `λₙ = -s` with `s = C(n - k - 1, k - 1)`
(`TauCeti.smallestEigenvalue_kneserGraph`), and its independence number is `α = C(n - 1, k - 1)`,
attained by the star of the `k`-subsets through a fixed point (`TauCeti.indepNum_kneserGraph`, the
Erdős–Ko–Rado theorem). The identity (`Nat.choose_mul_choose_sub_one_eq`)

`C(n, k) C(n - k - 1, k - 1) = C(n - 1, k - 1) (C(n - k, k) + C(n - k - 1, k - 1))`

says that these numbers satisfy `α (d - λₙ) = C(n, k) (-λₙ)`: Hoffman's ratio bound
`SimpleGraph.indepNum_mul_le` holds with equality. By the equality clause of the ratio bound,
`SimpleGraph.card_neighbor_inter_eq_of_eq`, every vertex outside an independent set of the maximum
size `C(n - 1, k - 1)` has exactly `C(n - k - 1, k - 1)` neighbours in it. This holds for every
maximum independent set, not only for the stars; for `n = 2k` the graph is a perfect matching and
there are maximum independent sets that are not stars. Both statements are proved for every `k ≥ 1`
and every `n`, respectively for all `k` and `n`: in the remaining cases the graph has no edge or a
single vertex.

The Petersen graph `KG(5, 2)` is the case `α = 4`, `d = 3`, `λₙ = -2`, and the Kneser graph
`KG(7, 3)` on the `3`-subsets of a `7`-set the case `α = 15`, `d = 4`, `λₙ = -3`.

## Main results

* `TauCeti.indepNum_mul_sub_smallestEigenvalue_kneserGraph`: equality
  `α (C(n - k, k) - λₙ) = C(n, k) (-λₙ)` in Hoffman's ratio bound for `KG(n, k)`.
* `TauCeti.card_neighborFinset_inter_kneserGraph`: every vertex outside an independent set of
  `C(n - 1, k - 1)` vertices of `KG(n, k)` has exactly `C(n - k - 1, k - 1)` neighbours in it.

## References

* A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, Universitext, Springer, 2012,
  Theorem 3.5.2, p. 39 (the ratio bound and its equality case).
* C. Godsil and G. Royle, *Algebraic Graph Theory*, Graduate Texts in Mathematics 207, Springer,
  2001, Theorem 7.8.1, p. 146 (Erdős–Ko–Rado), and Theorem 9.4.3, p. 200 (the least eigenvalue of
  the Kneser graph).
-/

public section

open Finset SimpleGraph

namespace TauCeti

variable {α : Type*} [Fintype α] [DecidableEq α] {k : ℕ}

/-- **The Kneser graphs attain Hoffman's ratio bound.** For `1 ≤ k`, the independence number `α`
of `KG(n, k)` satisfies `α (d - λₙ) = C(n, k) (-λₙ)`, where `d = C(n - k, k)` is the degree and
`λₙ` is the smallest adjacency eigenvalue; compare `SimpleGraph.indepNum_mul_le`. For `2k ≤ n`
these are `α = C(n - 1, k - 1)` and `λₙ = -C(n - k - 1, k - 1)`; for `n < 2k` the graph has no
edge, and both sides vanish. -/
theorem indepNum_mul_sub_smallestEigenvalue_kneserGraph [Nonempty {s : Finset α | s.card = k}]
    (hk : 1 ≤ k) :
    ((kneserGraph α k).indepNum : ℝ) *
        ((Fintype.card α - k).choose k - (kneserGraph α k).smallestEigenvalue) =
      Fintype.card {s : Finset α | s.card = k} * -(kneserGraph α k).smallestEigenvalue := by
  rcases lt_or_ge (Fintype.card α) (2 * k) with hv | hv
  · -- `KG(n, k)` has no edge, so `λₙ = 0`, and `d = C(n - k, k) = 0`.
    rw [smallestEigenvalue_def, (adjEigenvalues_eq_zero_iff _).2 (kneserGraph_eq_bot hv),
      Pi.zero_apply, Nat.choose_eq_zero_of_lt (by omega)]
    simp
  have hcard : Fintype.card {s : Finset α | s.card = k} = (Fintype.card α).choose k :=
    Fintype.card_finset_len k
  rw [indepNum_kneserGraph hv, smallestEigenvalue_kneserGraph hk hv, neg_neg, sub_neg_eq_add, hcard]
  exact_mod_cast (Nat.choose_mul_choose_sub_one_eq (by omega) (by omega)).symm

/-- **Equality in the ratio bound for the Kneser graphs.** Every vertex of `KG(n, k)` outside an
independent set `S` of `C(n - 1, k - 1)` vertices has exactly `C(n - k - 1, k - 1)` neighbours in
`S`. For `1 ≤ k` and `2k ≤ n`, `C(n - 1, k - 1)` is the independence number and
`C(n - k - 1, k - 1) = -λₙ`. For `k < n < 2k` the graph has no edge and both sides of the
conclusion vanish; for `k = 0` and for `k = n` the graph has a single vertex, and no such `S` and
vertex exist. -/
theorem card_neighborFinset_inter_kneserGraph {S : Finset {s : Finset α | s.card = k}}
    (hS : (kneserGraph α k).IsIndepSet (S : Set {s : Finset α | s.card = k}))
    (hcard : #S = (Fintype.card α - 1).choose (k - 1)) {v : {s : Finset α | s.card = k}}
    (hvS : v ∉ S) :
    #((kneserGraph α k).neighborFinset v ∩ S) = (Fintype.card α - k - 1).choose (k - 1) := by
  have : Nonempty {s : Finset α | s.card = k} := ⟨v⟩
  have hkn : k ≤ Fintype.card α := v.property ▸ card_le_univ (v : Finset α)
  by_cases hsub : k = 0 ∨ k = Fintype.card α
  · -- `KG(n, 0)` and `KG(k, k)` have a single vertex, `∅` respectively `univ`, so `S = {v}`.
    have hS1 : #S = 1 := by rcases hsub with rfl | rfl <;> simp [hcard]
    obtain ⟨w, rfl⟩ := card_eq_one.1 hS1
    refine absurd (mem_singleton.2 (Subtype.ext ?_)) hvS
    rcases hsub with rfl | rfl
    · rw [card_eq_zero.1 v.property, card_eq_zero.1 w.property]
    · rw [eq_univ_of_card _ v.property, eq_univ_of_card _ w.property]
  have hk : 1 ≤ k := by omega
  rcases lt_or_ge (Fintype.card α) (2 * k) with hv | hv
  · -- `KG(n, k)` has no edge, and `n - k - 1 < k - 1` since `k < n < 2k`.
    have hN : (kneserGraph α k).neighborFinset v = ∅ := by
      ext u
      simp [kneserGraph_eq_bot hv]
    rw [hN, empty_inter, card_empty, Nat.choose_eq_zero_of_lt (by omega)]
  have heq := indepNum_mul_sub_smallestEigenvalue_kneserGraph (α := α) hk
  rw [indepNum_kneserGraph hv, ← hcard] at heq
  have h := card_neighbor_inter_eq_of_eq (isRegularOfDegree_kneserGraph (α := α) hk) hS heq hvS
  rw [smallestEigenvalue_kneserGraph hk hv, neg_neg] at h
  exact_mod_cast h

/-! ### The Kneser graph on the `3`-subsets of a `7`-set -/

section Examples

local instance : Nonempty {s : Finset (Fin 7) | s.card = 3} := ⟨⟨{0, 1, 2}, rfl⟩⟩

-- `KG(7, 3)` is `4`-regular on `35` vertices, with independence number `15` and smallest
-- eigenvalue `-3`.
example : (kneserGraph (Fin 7) 3).IsRegularOfDegree 4 ∧
    Fintype.card {s : Finset (Fin 7) | s.card = 3} = 35 ∧ (kneserGraph (Fin 7) 3).indepNum = 15 ∧
    (kneserGraph (Fin 7) 3).smallestEigenvalue = -3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Nat.choose] using isRegularOfDegree_kneserGraph (α := Fin 7) (k := 3) three_pos
  · exact (Fintype.card_finset_len 3).trans (by simp [Nat.choose])
  · rw [indepNum_kneserGraph (by simp)]
    simp [Nat.choose]
  rw [smallestEigenvalue_kneserGraph (by norm_num) (by simp)]
  simp

-- The ratio bound for `KG(7, 3)` reads `α (4 + 3) ≤ 35 · 3`, that is `α ≤ 15`, and is attained.
example :
    ((kneserGraph (Fin 7) 3).indepNum : ℝ) * (4 - (kneserGraph (Fin 7) 3).smallestEigenvalue) =
      35 * 3 := by
  rw [indepNum_kneserGraph (by simp), smallestEigenvalue_kneserGraph (by norm_num) (by simp)]
  norm_num [Nat.choose]

-- Every vertex of `KG(7, 3)` outside an independent set of `15` vertices has exactly `3`
-- neighbours in it.
example {S : Finset {s : Finset (Fin 7) | s.card = 3}}
    (hS : (kneserGraph (Fin 7) 3).IsIndepSet (S : Set {s : Finset (Fin 7) | s.card = 3}))
    (hcard : #S = 15) {v : {s : Finset (Fin 7) | s.card = 3}} (hv : v ∉ S) :
    #((kneserGraph (Fin 7) 3).neighborFinset v ∩ S) = 3 :=
  card_neighborFinset_inter_kneserGraph hS (by simp [hcard, Nat.choose]) hv

-- In the perfect matching `KG(6, 3)` every vertex outside an independent set of `10` vertices has
-- its one neighbour in it.
example {S : Finset {s : Finset (Fin 6) | s.card = 3}}
    (hS : (kneserGraph (Fin 6) 3).IsIndepSet (S : Set {s : Finset (Fin 6) | s.card = 3}))
    (hcard : #S = 10) {v : {s : Finset (Fin 6) | s.card = 3}} (hv : v ∉ S) :
    #((kneserGraph (Fin 6) 3).neighborFinset v ∩ S) = 1 :=
  card_neighborFinset_inter_kneserGraph hS (by simp [hcard, Nat.choose]) hv

end Examples

end TauCeti
