/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Logic.Equiv.BitFlip
public import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# Bit flips under the uniform law

A Boolean function invariant under flipping one coordinate disagrees with that coordinate
on half of the uniformly distributed configurations.
-/

public section

open ProbabilityTheory Set
open scoped ENNReal

namespace TauCeti.Probability

/-- Under a uniformly random labelling `σ` of a finite type, a prediction `g σ` at `k` that does not
depend on the label of `k` is wrong with probability `1/2`. -/
theorem uniformOn_univ_setOf_ne_apply {κ : Type*} [Finite κ] [DecidableEq κ]
    {k : κ} {g : (κ → Bool) → Bool} (hg : ∀ σ, g (bitFlip k σ) = g σ) :
    uniformOn (univ : Set (κ → Bool)) {σ | g σ ≠ σ k} = 2⁻¹ := by
  cases nonempty_fintype κ
  rw [uniformOn_univ_apply, Set.ncard_eq_toFinset_card', Set.toFinset_ofPred,
    Nat.card_eq_fintype_card, ← one_div]
  rw [ENNReal.div_eq_div_iff two_ne_zero ENNReal.ofNat_ne_top
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _), mul_one]
  exact_mod_cast two_mul_card_filter_ne_apply hg

end TauCeti.Probability
