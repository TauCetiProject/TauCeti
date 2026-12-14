/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Regularity.Partition.AlmostRefines
import Mathlib.Tactic.Linarith

/-!
# Regression examples: almost-refinement is measured cell by cell

Take the ten vertices `0, …, 9`, the seed `P₀` with parts `{0}` and `{1, …, 9}`, and `P` with
parts `{0, 1}` and `{2, …, 9}`. No part of `P` lies in the cell `{0}`, which is therefore missed
entirely, so `P` almost refines `P₀` exactly up to the tolerances `δ ≥ 1`. A global count of the
vertices outside the parts of `P` lying in some part of `P₀` would find only the two vertices `0`
and `1`, a fifth of the vertices, and would accept `δ = 1 / 5` although the cell `{0}` is lost.
-/

open Finset Finpartition

public section

namespace TauCeti.Examples.AlmostRefines

/-- The seed partition of `Fin 10` into `{0}` and `{1, …, 9}`. -/
def seed : Finpartition (univ : Finset (Fin 10)) where
  parts := {{0}, univ.erase 0}
  supIndep := (Finset.supIndep_pair (by decide)).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- The partition of `Fin 10` into `{0, 1}` and `{2, …, 9}`, which straddles the cells of
`TauCeti.Examples.AlmostRefines.seed`. -/
def straddling : Finpartition (univ : Finset (Fin 10)) where
  parts := {{0, 1}, (univ.erase 0).erase 1}
  supIndep := (Finset.supIndep_pair (by decide)).2 (by decide)
  sup_parts := by decide
  bot_notMem := by decide

/-- The straddling partition almost refines the seed exactly up to the tolerances `δ ≥ 1`: the
cell `{0}` contains no part of it. -/
theorem straddling_almostRefines_seed_iff {δ : ℝ} :
    straddling.AlmostRefines seed δ ↔ 1 ≤ δ := by
  have h₀ : #(({0} : Finset (Fin 10)) \ {B ∈ straddling.parts | B ⊆ {0}}.biUnion id) = 1 := by
    decide
  have h₁ : #(univ.erase (0 : Fin 10) \
      {B ∈ straddling.parts | B ⊆ univ.erase 0}.biUnion id) = 1 := by
    decide
  simp only [almostRefines_iff, seed, mem_insert, mem_singleton, forall_eq_or_imp, forall_eq,
    h₀, h₁, card_singleton, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  constructor
  · rintro ⟨h, -⟩
    simpa using h
  · intro h
    constructor <;> push_cast <;> linarith

-- The global count finds only the two vertices `0` and `1` outside the parts of the straddling
-- partition that lie in some cell of the seed.
example : #(univ \ {B ∈ straddling.parts | ∃ A ∈ seed.parts, B ⊆ A}.biUnion id) = 2 := by
  decide

-- In particular the tolerance `1 / 5` of the global count is rejected.
example : ¬ straddling.AlmostRefines seed (1 / 5) := by
  rw [straddling_almostRefines_seed_iff]
  norm_num

end TauCeti.Examples.AlmostRefines
