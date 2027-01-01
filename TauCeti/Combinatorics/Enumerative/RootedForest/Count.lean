/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Enumerative.RootedForest.Basic
public import TauCeti.Combinatorics.SimpleGraph.RootedForest
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import TauCeti.Combinatorics.Enumerative.RootedForest.Polynomial
import TauCeti.Combinatorics.SimpleGraph.LapMatrix.CompleteGraph

/-!
# The numbers of rooted forests

The number `pₖ(n)` of rooted forests on `n` labelled vertices with `k` roots, and the number `p(n)`
of all rooted forests on `n` labelled vertices. A rooted forest is a parent function here
(`TauCeti.IsRootedForest`), and the vertices are the elements of `Fin n`; the same numbers count
the rooted forests on any vertex type with `n` elements. Their exponential generating functions are
in `TauCeti.Combinatorics.Enumerative.TreeFunction`.

## Main definitions

* `TauCeti.forestCount k n`: the number of rooted forests on `Fin n` with `k` roots.
* `TauCeti.allForestCount n`: the number of rooted forests on `Fin n`.

## Main results

* `TauCeti.card_isRootedForest_card_rootSet_eq_forestCount` and
  `TauCeti.card_isRootedForest_eq_allForestCount`: the counts for any finite vertex type.
* `TauCeti.forestCount_succ_succ`: `pₖ₊₁(n + 1) = n.choose k * (n + 1) ^ (n - k)`.
* `TauCeti.allForestCount_eq`: `p(n) = (n + 1) ^ (n - 1)`.
* `TauCeti.sum_range_forestCount`: `∑ₖ pₖ(n) = p(n)`.
* `TauCeti.forestCount_eq_sum_card_rootedForests` and
  `TauCeti.allForestCount_eq_sum_card_rootedForests`: the same numbers count the rooted spanning
  forests of the complete graph, given by a set of roots and a set of edges.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 2, Cambridge University Press, 1999, §5.3,
  pp. 23–25, with Proposition 5.3.2.
* C. Defant, *EnumerativeCombinatorics* (AxiomMath, Apache-2.0),
  https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  `21382f1a5df31de0b713e59fd2bd0f8318cd6bfa`: the definitions are adapted from `numPlantedForests`
  and `numAllPlantedForests` in `EnumerativeCombinatorics/Definitions.lean`, and the counts for any
  vertex type, for `k = 0` and by number of roots from `card_filter_card_roots_eq`,
  `numPlantedForests_zero` and `numAllPlantedForests_eq_sum` in
  `EnumerativeCombinatorics/Tree/PlantedForest.lean`, and from `card_eq_numAllPlantedForests` in
  `EnumerativeCombinatorics/Tree/PlantedForestRecursion.lean`. The values are
  `numPlantedForests_eq_choose_pred` and `numAllPlantedForests_eq` in
  `EnumerativeCombinatorics/Tree/PlantedForestCount.lean`.
-/

public section

open Finset

namespace TauCeti

/-- The number `pₖ(n)` of rooted forests on `Fin n` with `k` roots. -/
def forestCount (k n : ℕ) : ℕ :=
  #{p : Fin n → Option (Fin n) | IsRootedForest p ∧ #(rootSet p) = k}

/-- The number `p(n)` of rooted forests on `Fin n`. -/
def allForestCount (n : ℕ) : ℕ :=
  #{p : Fin n → Option (Fin n) | IsRootedForest p}

/-- The definition of the number of rooted forests with `k` roots. -/
theorem forestCount_def (k n : ℕ) :
    forestCount k n = #{p : Fin n → Option (Fin n) | IsRootedForest p ∧ #(rootSet p) = k} :=
  (rfl)

/-- The definition of the number of all rooted forests. -/
theorem allForestCount_def (n : ℕ) :
    allForestCount n = #{p : Fin n → Option (Fin n) | IsRootedForest p} :=
  (rfl)

section Fintype

variable (V : Type*) [Fintype V] [DecidableEq V]

/-- The rooted forests with `k` roots on any vertex type with `n` elements number `pₖ(n)`. -/
theorem card_isRootedForest_card_rootSet_eq_forestCount (k : ℕ) :
    #{p : V → Option V | IsRootedForest p ∧ #(rootSet p) = k} = forestCount k (Fintype.card V) :=
  card_equiv ((Fintype.equivFin V).arrowCongr (Fintype.equivFin V).optionCongr) fun p ↦ by simp

/-- The rooted forests on any vertex type with `n` elements number `p(n)`. -/
theorem card_isRootedForest_eq_allForestCount :
    #{p : V → Option V | IsRootedForest p} = allForestCount (Fintype.card V) :=
  card_equiv ((Fintype.equivFin V).arrowCongr (Fintype.equivFin V).optionCongr) fun p ↦ by simp

end Fintype

/-! ### Values -/

/-- A rooted forest does not have more roots than vertices. -/
theorem forestCount_eq_zero_of_lt {k n : ℕ} (h : n < k) : forestCount k n = 0 := by
  rw [forestCount_def, card_eq_zero, filter_eq_empty_iff]
  exact fun p _ hp ↦ h.not_ge (by simpa [hp.2] using card_le_univ (rootSet p))

/-- There is no rooted forest with a root on no vertices. -/
@[simp]
theorem forestCount_succ_zero (k : ℕ) : forestCount (k + 1) 0 = 0 :=
  forestCount_eq_zero_of_lt k.succ_pos

/-- A rooted forest on a nonempty vertex set has a root. -/
@[simp]
theorem forestCount_zero_succ (n : ℕ) : forestCount 0 (n + 1) = 0 := by
  rw [forestCount_def, card_eq_zero, filter_eq_empty_iff]
  exact fun p _ hp ↦ hp.1.rootSet_nonempty.ne_empty (card_eq_zero.1 hp.2)

/-- **The number of rooted forests with a given number of roots** (Stanley EC2,
Proposition 5.3.2), for at least one root and at least one vertex. -/
theorem forestCount_succ_succ (k n : ℕ) :
    forestCount (k + 1) (n + 1) = n.choose k * (n + 1) ^ (n - k) := by
  simpa [forestCount_def] using card_isRootedForest_card_rootSet_eq (Fin (n + 1)) k.succ_ne_zero

/-- **The number of all rooted forests** (Stanley EC2, Proposition 5.3.2). For `n = 0` the
subtraction is truncated and the value is `1`. -/
theorem allForestCount_eq (n : ℕ) : allForestCount n = (n + 1) ^ (n - 1) := by
  simpa [allForestCount_def] using card_isRootedForest (Fin n)

/-- The empty forest is the only rooted forest on no vertices. -/
@[simp]
theorem allForestCount_zero : allForestCount 0 = 1 := by
  simp [allForestCount_eq]

/-- The number of all rooted forests is the sum of the numbers of rooted forests with `k` roots. -/
@[simp]
theorem sum_range_forestCount (n : ℕ) :
    ∑ k ∈ range (n + 1), forestCount k n = allForestCount n := by
  rw [allForestCount_def, card_eq_sum_card_fiberwise (f := fun p ↦ #(rootSet p))
    (t := range (n + 1)) fun p _ ↦ ?_]
  · simp only [forestCount_def, filter_filter]
  · simpa [Nat.lt_succ_iff] using card_le_univ (rootSet p)

/-- On no vertices there is exactly one rooted forest without roots, the empty one. -/
@[simp]
theorem forestCount_zero_zero : forestCount 0 0 = 1 := by
  simpa [-sum_range_forestCount] using sum_range_forestCount 0

/-! ### Comparison with sets of edges -/

/-- The number `pₖ(n)` also counts the spanning forests of the complete graph on `n` vertices rooted
at a set of `k` vertices, summed over these sets. -/
theorem forestCount_eq_sum_card_rootedForests (k n : ℕ) :
    forestCount k n = ∑ R ∈ univ.powersetCard k, #((⊤ : SimpleGraph (Fin n)).rootedForests R) := by
  cases n with
  | zero =>
    cases k with
    | zero => simp [← univ_eq_empty]
    | succ k => rw [forestCount_succ_zero, powersetCard_eq_empty.2 (by simp), sum_empty]
  | succ n =>
    cases k with
    | zero => simp
    | succ k =>
      rw [SimpleGraph.sum_powersetCard_card_rootedForests_top k.succ_ne_zero, forestCount_succ_succ]
      simp

/-- The number `p(n)` also counts the spanning forests of the complete graph on `n` vertices rooted
at a set of vertices, summed over all sets. -/
theorem allForestCount_eq_sum_card_rootedForests (n : ℕ) :
    allForestCount n = ∑ R, #((⊤ : SimpleGraph (Fin n)).rootedForests R) := by
  simp only [← sum_range_forestCount, forestCount_eq_sum_card_rootedForests, ← powerset_univ,
    sum_powerset, card_univ, Fintype.card_fin]

end TauCeti
