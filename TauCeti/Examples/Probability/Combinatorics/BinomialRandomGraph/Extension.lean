/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.Extension

/-!
# Regression examples: extension witnesses in binomial random graphs

* In `K₁` the vertex `0` witnesses the empty request but not the request `({0}, ∅)`, since it lies
  in the positive set; in `K₂` the vertex `1` witnesses `({0}, ∅)` and no vertex witnesses
  `(∅, {0})`.
* A vertex outside the request witnesses `({0}, {1})` with probability `1/4` at `p = 1/2`, the
  empty request with probability `1`, and `({0}, ∅)` with probability `0` at `p = 0`.
* With two candidates the request `({0}, {1})` has no witness with probability `9/16` at `p = 1/2`.
* `B_0(0, p) = 1`, `B_0(1, p) = 0`, `B_1(3, 1/2) = 3/2`, `B_1(4, 1/2) = 1` and `B_2(4, 1/2) = 29/2`.
* On `Fin 3` the bounded extension property up to `1` always fails, and indeed
  `1 ≤ B_1(3, 1/2)`.
* The exponential bound gives `B_1(4, 1/2) = 1 ≤ 16 exp (-3/2)`.
* `B_1(n + 1, 1/2) = 2 (n + 1) (1/2) ^ n`, a summable sequence.
-/

open MeasureTheory ProbabilityTheory unitInterval SimpleGraph TauCeti
open scoped Finset

-- In `K₁` the vertex `0` witnesses the empty request.
example : (⊤ : SimpleGraph (Fin 1)).IsExtensionWitness ∅ ∅ 0 :=
  isExtensionWitness_empty_empty

-- In `K₁` no vertex witnesses `({0}, ∅)`: the only vertex lies in the positive set.
example (z : Fin 1) : ¬ (⊤ : SimpleGraph (Fin 1)).IsExtensionWitness {0} ∅ z :=
  fun h => h.notMem_left (by simp [Subsingleton.elim z 0])

-- In `K₂` the vertex `1` witnesses `({0}, ∅)`.
example : (⊤ : SimpleGraph (Fin 2)).IsExtensionWitness {0} ∅ 1 := by
  simp [isExtensionWitness_def]

-- In `K₂` no vertex witnesses `(∅, {0})`: the vertex `1` is adjacent to `0`, and `0` lies in the
-- negative set.
example (z : Fin 2) : ¬ (⊤ : SimpleGraph (Fin 2)).IsExtensionWitness ∅ {0} z := by
  fin_cases z <;> simp [isExtensionWitness_def]

-- At `p = 1/2` the vertex `2` witnesses `({0}, {1})` with probability `1/4`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    G(Fin 3, p).real {G | G.IsExtensionWitness {0} {1} 2} = 1 / 4 := by
  rw [binomialRandom_real_setOf_isExtensionWitness (by decide) (by decide) (by decide),
    coe_witnessProbability, hp]
  norm_num

-- Every vertex witnesses the empty request with probability `1`.
example (p : I) (z : ℕ) : G(ℕ, p) {G | G.IsExtensionWitness ∅ ∅ z} = 1 := by
  rw [binomialRandom_setOf_isExtensionWitness (by simp) (by simp) (by simp)]
  simp

-- At `p = 0` the vertex `1` witnesses `({0}, ∅)` with probability `0`.
example : G(Fin 2, 0).real {G | G.IsExtensionWitness {0} ∅ 1} = 0 := by
  rw [binomialRandom_real_setOf_isExtensionWitness (by decide) (by decide) (by decide)]
  simp

-- At `p = 1/2` neither of the candidates `2, 3` witnesses `({0}, {1})` with probability
-- `(1 - 1/4) ^ 2 = 9/16`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    G(Fin 4, p).real {G | ∀ z ∈ ({2, 3} : Finset (Fin 4)), ¬ G.IsExtensionWitness {0} {1} z} =
      9 / 16 := by
  rw [binomialRandom_real_setOf_forall_not_isExtensionWitness (by decide) (by decide)
    (by decide), coe_witnessProbability, hp]
  norm_num

-- `B_0(0, p) = 1`: the only term is `0 ^ 0 = 1`.
example (p : ℝ) : extensionError 0 0 p = 1 := by
  simp [extensionError_def]

-- `B_0(1, p) = 0`.
example (p : ℝ) : extensionError 0 1 p = 0 := by
  simp [extensionError_def]

-- `B_1(3, 1/2) = 3/2`.
example : extensionError 1 3 (1 / 2) = 3 / 2 := by
  simp [extensionError_def, Finset.sum_range_succ]
  norm_num

-- `B_1(4, 1/2) = 1`.
example : extensionError 1 4 (1 / 2) = 1 := by
  simp [extensionError_def, Finset.sum_range_succ]
  norm_num

-- `B_2(4, 1/2) = 29/2`.
example : extensionError 2 4 (1 / 2) = 29 / 2 := by
  simp [extensionError_def, Finset.sum_range_succ, Nat.choose]
  norm_num

-- On `Fin 3` the bounded extension property up to `1` fails for every graph: every vertex would
-- need a neighbour and a non-neighbour among the two other vertices, so exactly one neighbour, and
-- three vertices cannot be perfectly matched.
example (G : SimpleGraph (Fin 3)) : ¬ G.HasExtensionPropertyUpTo 1 := by
  rw [hasExtensionPropertyUpTo_def]
  intro h
  have nbr (v : Fin 3) : ∃ z, G.Adj z v := by
    obtain ⟨z, -, hz, -⟩ := h {v} ∅ (by simp) (by simp)
    exact ⟨z, hz v (Finset.mem_singleton_self v)⟩
  have non (v : Fin 3) : ∃ z, z ≠ v ∧ ¬ G.Adj z v := by
    obtain ⟨z, hzv, -, hz⟩ := h ∅ {v} (by simp) (by simp)
    exact ⟨z, by simpa using hzv, hz v (Finset.mem_singleton_self v)⟩
  have h01 := G.adj_comm 0 1
  have h02 := G.adj_comm 0 2
  have h12 := G.adj_comm 1 2
  have n0 := nbr 0
  have n1 := nbr 1
  have n2 := nbr 2
  have m0 := non 0
  have m1 := non 1
  have m2 := non 2
  simp only [Fin.exists_fin_succ, Fin.exists_fin_zero, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    SimpleGraph.irrefl, ne_eq, not_true_eq_false, false_and, false_or, or_false]
    at n0 n1 n2 m0 m1 m2
  tauto

-- Accordingly the failure probability on `Fin 3` at budget `1`, which is `1`, is at most
-- `B_1(3, 1/2) = 3/2`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    G(Fin 3, p).real {G | ¬ G.HasExtensionPropertyUpTo 1} ≤ 3 / 2 := by
  have h : extensionError 1 3 (1 / 2) = 3 / 2 := by
    simp [extensionError_def, Finset.sum_range_succ]
    norm_num
  have hle := binomialRandom_real_setOf_not_hasExtensionPropertyUpTo_le p (V := Fin 3) 1
  rwa [Fintype.card_fin, hp, h] at hle

-- The exponential bound at `p = 1/2`, `d = 1` and `n = 4`: `B_1(4, 1/2) = 1 ≤ 16 exp (-3/2)`.
example : extensionError 1 4 (1 / 2) ≤ 16 * Real.exp (-(3 / 2)) := by
  have h := extensionError_le_exp (p := 1 / 2) (by norm_num) (by norm_num) 1 (n := 4) (by norm_num)
  norm_num at h ⊢
  exact h

-- At `p = 1/2` and `d = 1`, `B_1(n + 1, 1/2) = 2 (n + 1) (1/2) ^ n`: the empty request has no
-- candidate-free failure once there is a vertex, and both requests of size one fail at each of the
-- `n` other vertices with probability `1/2`.
example (n : ℕ) : extensionError 1 (n + 1) (1 / 2) = 2 * (n + 1) * (1 / 2) ^ n := by
  simp only [extensionError_def, Finset.sum_range_succ, one_div]
  norm_num
  ring

-- These values are summable in `n`.
example : Summable fun n => extensionError 1 n (1 / 2) :=
  summable_extensionError (by norm_num) (by norm_num) 1
