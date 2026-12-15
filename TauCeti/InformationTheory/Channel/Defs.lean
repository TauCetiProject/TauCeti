/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Channels as real probability tables

A *channel* from a type `A` of inputs to a finite type `B` of outputs is a table
`W : A → B → ℝ` with nonnegative entries whose rows sum to `1`: `W a b` is the probability of the
output `b` when the input is `a`. A stationary policy of a Markov decision process is a channel
from the states to the actions.

## Main definitions

* `TauCeti.IsChannel W`: the table `W` is a channel.

## Main statements

* `TauCeti.isChannel_toReal`: a family `p : A → PMF B` gives the channel
  `fun a b ↦ (p a b).toReal`.
* `TauCeti.isChannel_single`: a map `d : A → B` gives a deterministic channel.
* `TauCeti.IsChannel.sum_mul_le`: the `W a`-mean of a function bounded above by `c` is at most `c`.
* `TauCeti.IsChannel.mem_simplex`: each row of a channel is a point of the probability simplex.
-/

public section

namespace TauCeti

variable {A B : Type*}

/-- A table `W : A → B → ℝ` is a channel when each row `W a` is a probability vector: `W a b` is
the probability of the output `b` when the input is `a`. -/
structure IsChannel [Fintype B] (W : A → B → ℝ) : Prop where
  /-- The entries of a channel are nonnegative. -/
  nonneg : ∀ a b, 0 ≤ W a b
  /-- The entries of a channel sum to one at every input. -/
  sum_eq_one : ∀ a, ∑ b, W a b = 1

/-- A family `p : A → PMF B` gives the channel `fun a b ↦ (p a b).toReal`. -/
theorem isChannel_toReal [Fintype B] (p : A → PMF B) : IsChannel fun a b ↦ (p a b).toReal where
  nonneg _ _ := ENNReal.toReal_nonneg
  sum_eq_one a := (p a).sum_toReal_eq_one

/-- A map `d : A → B` gives the deterministic channel that gives the output `d a` at the input
`a` with probability one. -/
theorem isChannel_single [Fintype B] [DecidableEq B] (d : A → B) :
    IsChannel fun a ↦ (Pi.single (d a) 1 : B → ℝ) where
  nonneg a b := by
    by_cases h : b = d a <;> simp [h]
  sum_eq_one a := by simp

/-- The `W a`-mean of a function of the outputs bounded above by `c` is at most `c`. -/
theorem IsChannel.sum_mul_le [Fintype B] {W : A → B → ℝ} (hW : IsChannel W) (a : A)
    {f : B → ℝ} {c : ℝ} (hf : ∀ b, f b ≤ c) : ∑ b, W a b * f b ≤ c :=
  calc ∑ b, W a b * f b ≤ ∑ b, W a b * c :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hf b) (hW.nonneg a b)
    _ = c := by rw [← Finset.sum_mul, hW.sum_eq_one, one_mul]

/-- Each row of a channel is a point of the probability simplex. -/
theorem IsChannel.mem_simplex [Fintype B] {W : A → B → ℝ} (hW : IsChannel W) (a : A) :
    W a ∈ simplex B :=
  mem_simplex_iff.2 ⟨hW.nonneg a, hW.sum_eq_one a⟩

end TauCeti
