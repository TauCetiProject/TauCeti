/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Probability.Combinatorics.BinomialRandomGraph.ExtensionWitness

/-!
# Regression examples: extension witnesses and their laws in binomial random graphs

* In `K₁` the vertex `0` witnesses the empty request and no vertex witnesses `({0}, ∅)`; in `K₂`
  the vertex `1` witnesses `({0}, ∅)` and no vertex witnesses `(∅, {0})`.
* The witness probability is `1/4` at `p = 1/2` with one positive and one negative vertex, `1`
  for the empty request, and `0` at `p = 0` with a positive vertex.
* With no candidates the witness count is `0`; for the empty request it is the number of
  candidates; in `K₂` the request `({0}, ∅)` has one witness among the candidates `{1}`.
* At `p = 1/2`, with one positive and one negative vertex and two candidates, the numbers
  `0, 1, 2, 3` of witnesses have probabilities `9/16, 6/16, 1/16, 0`, and the expected number of
  witnesses is `1/2`.
-/

open MeasureTheory ProbabilityTheory unitInterval SimpleGraph
open scoped Finset

-- In `K₁`, the vertex `0` witnesses the empty request.
example : (⊤ : SimpleGraph (Fin 1)).IsExtensionWitness ∅ ∅ 0 :=
  isExtensionWitness_empty_empty

-- In `K₁`, no vertex witnesses `({0}, ∅)`: the only vertex lies in the positive part.
example (x : Fin 1) : ¬ (⊤ : SimpleGraph (Fin 1)).IsExtensionWitness {0} ∅ x :=
  not_isExtensionWitness_of_mem_left (by simp [Fin.fin_one_eq_zero x])

-- In `K₂`, the vertex `1` witnesses `({0}, ∅)`.
example : (⊤ : SimpleGraph (Fin 2)).IsExtensionWitness {0} ∅ 1 := by
  simp [isExtensionWitness_def]

-- In `K₂`, no vertex witnesses `(∅, {0})`: `1` is adjacent to `0`, and `0` lies in `{0}`.
example (x : Fin 2) : ¬ (⊤ : SimpleGraph (Fin 2)).IsExtensionWitness ∅ {0} x := by
  fin_cases x <;> simp [isExtensionWitness_def]

-- At `p = 1/2`, one positive and one negative vertex give witness probability `1/4`.
example (p : I) (hp : (p : ℝ) = 1 / 2) : (witnessProbability p 1 1 : ℝ) = 1 / 4 := by
  rw [coe_witnessProbability, hp]
  norm_num

-- Every vertex witnesses the empty request, whatever `p` is.
example (p : I) : witnessProbability p 0 0 = 1 := by
  simp [witnessProbability_def]

-- At `p = 0` a positive vertex is never joined to a candidate.
example : witnessProbability 0 1 0 = 0 := by
  simp [witnessProbability_def]

-- With no candidates there are no witnesses.
example {V : Type*} (G : SimpleGraph V) (s t : Finset V) : G.witnessCount s t ∅ = 0 :=
  witnessCount_empty

-- Every candidate witnesses the empty request.
example {V : Type*} (G : SimpleGraph V) (c : Finset V) : G.witnessCount ∅ ∅ c = #c :=
  witnessCount_eq_card_iff.2 fun _ _ => isExtensionWitness_empty_empty

-- In `K₂`, the request `({0}, ∅)` has one witness among the candidates `{1}`.
example : (⊤ : SimpleGraph (Fin 2)).witnessCount {0} ∅ {1} = 1 :=
  witnessCount_eq_card_iff.2 (by simp [isExtensionWitness_def])

-- At `p = 1/2`, with `s = {0}`, `t = {1}` and candidates `{2, 3}`: no witness has probability
-- `(1 - 1/4) ^ 2 = 9/16`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    G(Fin 4, p).real {G | ∀ x ∈ ({2, 3} : Finset (Fin 4)), ¬ G.IsExtensionWitness {0} {1} x} =
      9 / 16 := by
  rw [binomialRandom_real_setOf_forall_not_isExtensionWitness (by decide) (by decide) (by decide)]
  simp [hp]
  norm_num

-- Exactly one witness has probability `6/16`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    G(Fin 4, p).real {G | G.witnessCount {0} {1} {2, 3} = 1} = 6 / 16 := by
  rw [binomialRandom_real_setOf_witnessCount_eq (by decide) (by decide) (by decide)]
  simp [hp]
  norm_num

-- Exactly two witnesses have probability `1/16`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    G(Fin 4, p).real {G | G.witnessCount {0} {1} {2, 3} = 2} = 1 / 16 := by
  rw [binomialRandom_real_setOf_witnessCount_eq (by decide) (by decide) (by decide)]
  simp [hp]
  norm_num

-- Three witnesses among two candidates have probability `0`.
example (p : I) : G(Fin 4, p).real {G | G.witnessCount {0} {1} {2, 3} = 3} = 0 := by
  rw [binomialRandom_real_setOf_witnessCount_eq (by decide) (by decide) (by decide)]
  simp

-- The expected number of witnesses is `1/4 * 2 = 1/2`.
example (p : I) (hp : (p : ℝ) = 1 / 2) :
    ∫ G, (G.witnessCount {0} {1} ({2, 3} : Finset (Fin 4)) : ℝ) ∂G(Fin 4, p) = 1 / 2 := by
  rw [integral_witnessCount (by decide) (by decide) (by decide)]
  simp [hp]
  norm_num
