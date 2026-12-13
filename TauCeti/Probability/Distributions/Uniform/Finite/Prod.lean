/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn

/-!
# The uniform law on a product

The uniform law on a product `α × β` is the product of the uniform laws on `α` and on `β`.

## Main statements

* `TauCeti.Probability.uniformOn_univ_prod`: `uniformOn univ = (uniformOn univ).prod
  (uniformOn univ)` on `α × β`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The uniform law on a product of two finite types is the product of the uniform laws on the
factors, for any measurable structures on the factors. If a factor is infinite, both sides are
the zero measure. -/
theorem uniformOn_univ_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    uniformOn (Set.univ : Set (α × β)) =
      (uniformOn (Set.univ : Set α)).prod (uniformOn (Set.univ : Set β)) := by
  rcases isEmpty_or_nonempty α with hα | hα
  · exact Subsingleton.elim _ _
  rcases isEmpty_or_nonempty β with hβ | hβ
  · exact Subsingleton.elim _ _
  rcases finite_or_infinite α with hαf | hαf
  · rcases finite_or_infinite β with hβf | hβf
    · let _ : Fintype α := Fintype.ofFinite α
      let _ : Fintype β := Fintype.ofFinite β
      refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
      rw [uniformOn_univ, uniformOn_univ, uniformOn_univ, Measure.count_apply (hs.prod ht),
        Measure.count_apply hs, Measure.count_apply ht, Set.encard_prod, ENat.toENNReal_mul,
        Fintype.card_prod, Nat.cast_mul]
      exact ENNReal.mul_div_mul_comm (Or.inr (ENNReal.natCast_ne_top _))
        (Or.inl (ENNReal.natCast_ne_top _))
    · -- `α × β` and `β` are infinite, so both sides are `0`.
      rw [(uniformOn_eq_zero' (Ω := α × β) .univ).2 (.inl Set.infinite_univ),
        (uniformOn_eq_zero' (Ω := β) .univ).2 (.inl Set.infinite_univ), Measure.prod_zero]
  · -- `α × β` and `α` are infinite, so both sides are `0`.
    rw [(uniformOn_eq_zero' (Ω := α × β) .univ).2 (.inl Set.infinite_univ),
      (uniformOn_eq_zero' (Ω := α) .univ).2 (.inl Set.infinite_univ), Measure.zero_prod]

end TauCeti.Probability
