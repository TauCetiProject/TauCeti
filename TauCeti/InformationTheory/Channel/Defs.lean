/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Analysis.Convex.StdSimplex.ProbabilitySimplex
import TauCeti.Analysis.Convex.StdSimplex.DotProduct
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
* `TauCeti.isChannel_iff_forall_mem_simplex`: a table is a channel exactly when each row is a
  point of the probability simplex.
* `TauCeti.isChannel_iff`: a table is a channel exactly when its entries are nonnegative and each
  row sums to `1`.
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
  nonneg a := Pi.single_nonneg.2 zero_le_one
  sum_eq_one a := by simp

/-- A table is a channel exactly when each of its rows is a point of the probability simplex. -/
theorem isChannel_iff_forall_mem_simplex [Fintype B] {W : A → B → ℝ} :
    IsChannel W ↔ ∀ a, W a ∈ simplex B :=
  ⟨fun hW a ↦ mem_simplex_iff.2 ⟨hW.nonneg a, hW.sum_eq_one a⟩,
    fun h ↦ ⟨fun a ↦ (mem_simplex_iff.1 (h a)).1, fun a ↦ (mem_simplex_iff.1 (h a)).2⟩⟩

/-- A table is a channel exactly when its entries are nonnegative and each row sums to `1`. -/
theorem isChannel_iff [Fintype B] {W : A → B → ℝ} :
    IsChannel W ↔ (∀ a b, 0 ≤ W a b) ∧ ∀ a, ∑ b, W a b = 1 :=
  ⟨fun h ↦ ⟨h.nonneg, h.sum_eq_one⟩, fun h ↦ ⟨h.1, h.2⟩⟩

/-- Each row of a channel is a point of the probability simplex. -/
theorem IsChannel.mem_simplex [Fintype B] {W : A → B → ℝ} (hW : IsChannel W) (a : A) :
    W a ∈ simplex B :=
  isChannel_iff_forall_mem_simplex.1 hW a

/-- The `W a`-mean of a function of the outputs bounded above by `c` is at most `c`. -/
theorem IsChannel.sum_mul_le [Fintype B] {W : A → B → ℝ} (hW : IsChannel W) (a : A)
    {f : B → ℝ} {c : ℝ} (hf : ∀ b, f b ≤ c) : ∑ b, W a b * f b ≤ c := by
  simpa only [dotProduct] using dotProduct_le_of_mem_simplex (hW.mem_simplex a) hf

end TauCeti
