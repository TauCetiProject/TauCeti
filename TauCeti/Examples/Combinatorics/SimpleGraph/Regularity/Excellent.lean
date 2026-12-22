/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Combinatorics.SimpleGraph.Regularity.Excellent
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Regression examples: good, excellent and uniform sets

On a nonempty vertex type the empty set is not good. On the empty vertex type the empty set is
good at every tolerance but not excellent, so the bridge from goodness to excellence needs a
vertex. A singleton is excellent at every positive tolerance. In `K_{3,3}` with parts `X` and `Y`,
the part `X` is good at every positive tolerance, with votes `false` from `X` and `true` from `Y`.
-/

open Finset SimpleGraph

-- On a nonempty vertex type the empty set is not good.
example {V : Type*} [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (η : ℝ) :
    ¬ G.IsGood η ∅ := fun h => by
  simpa using h.nonempty

-- On the empty vertex type the empty set is good at every tolerance, but it is not excellent: it
-- forms no uniform pair with itself.
example (η δ : ℝ) :
    (⊥ : SimpleGraph Empty).IsGood η ∅ ∧ ¬ (⊥ : SimpleGraph Empty).IsExcellent δ ∅ := by
  have hgood (ε : ℝ) : (⊥ : SimpleGraph Empty).IsGood ε ∅ := isGood_iff.2 fun b => b.elim
  refine ⟨hgood η, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := isUniformPair_iff.1 (h.isUniformPair (hgood δ))
  simp at hσ

-- A singleton is excellent at every positive tolerance.
example {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε : 0 < ε) (a : V) :
    G.IsExcellent ε {a} :=
  isExcellent_singleton hε a

-- In `K_{3,3}`, a part is good at every positive tolerance: each vertex votes its side.
example [DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj] {ε : ℝ} (hε : 0 < ε) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).IsGood ε (univ.map .inl) := by
  refine isGood_iff.2 fun b => ⟨b.isRight, ?_⟩
  have h : (completeBipartiteGraph (Fin 3) (Fin 3)).disagree (univ.map .inl) b b.isRight = ∅ := by
    ext a
    rcases a with j | j <;> rcases b with i | i <;> simp
  rw [h, card_empty, Nat.cast_zero, card_map, card_univ, Fintype.card_fin]
  exact mul_pos hε (by norm_num)
