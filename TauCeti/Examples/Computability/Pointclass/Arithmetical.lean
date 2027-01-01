/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Pointclass.Arithmetical.Basic

/-!
# Examples of lightface arithmetical pointsets

This file checks the basic oracle convention for reals `x : ℕ → ℕ` coerced to partial functions
`(x : ℕ →. ℕ)` and verifies that the halting set `(∅ : Set ℕ).jump`, viewed as a pointset
ignoring its real coordinate, is `Σ⁰₁` and not `Π⁰₁`.
-/

open TauCeti.Oracle.Single

namespace TauCeti.ArithmeticalPointsetExamples

/-- A real coerced to a partial oracle is total. -/
example (x : ℕ → ℕ) (k : ℕ) : ((x : ℕ →. ℕ) k).Dom := by
  simp [PFun.coe_val]

/-- Evaluating the `oracle` instruction against a real oracle returns its value at the input. -/
example (x : ℕ → ℕ) (k : ℕ) : Code.eval (x : ℕ →. ℕ) Code.oracle k = Part.some (x k) := by
  rw [Code.eval_oracle, PFun.coe_val]

/-- The halting set `(∅ : Set ℕ).jump` viewed as a pointset is `Σ⁰₁`. -/
example : ArithmeticalPointset.IsSigma 1 (fun q : ℕ × (ℕ → ℕ) => q.1 ∈ (∅ : Set ℕ).jump) :=
  ArithmeticalPointset.isSigma_comp_fst_iff.2 ArithmeticalHierarchy.isSigma_one_jump

/-- The halting set `(∅ : Set ℕ).jump` viewed as a pointset is not `Π⁰₁`. -/
example : ¬ ArithmeticalPointset.IsPi 1 (fun q : ℕ × (ℕ → ℕ) => q.1 ∈ (∅ : Set ℕ).jump) :=
  fun hpi =>
  Set.not_computablePred_mem_jump ∅ <|
    ArithmeticalHierarchy.isDelta_one_empty_iff_computablePred.1 <|
      ArithmeticalPointset.isDelta_comp_fst_iff.1
        (ArithmeticalHierarchy.Uniform.isDelta_iff.2
          ⟨ArithmeticalPointset.isSigma_comp_fst_iff.2 ArithmeticalHierarchy.isSigma_one_jump,
            hpi⟩)

end TauCeti.ArithmeticalPointsetExamples
