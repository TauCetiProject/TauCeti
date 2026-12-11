/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn

/-!
# The uniform law on a finite product

The uniform law on a product `α × β` of finite types is the product of the uniform laws on `α`
and on `β`.

## Main statements

* `TauCeti.Probability.uniformOn_univ_prod`: `uniformOn univ = (uniformOn univ).prod
  (uniformOn univ)` on `α × β`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

/-- The uniform law on a product of two finite types is the product of the uniform laws on the
factors. Each factor can carry any measurable structure with measurable singletons. -/
theorem uniformOn_univ_prod {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSingletonClass α] [MeasurableSingletonClass β] :
    uniformOn (Set.univ : Set (α × β)) =
      (uniformOn (Set.univ : Set α)).prod (uniformOn (Set.univ : Set β)) := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let _ : Fintype β := Fintype.ofFinite β
  refine Measure.ext_of_singleton fun p ↦ ?_
  have : Nonempty α := ⟨p.1⟩
  have : Nonempty β := ⟨p.2⟩
  rw [← Prod.mk.eta (p := p), ← Set.singleton_prod_singleton, Measure.prod_prod]
  simp only [uniformOn_univ, Set.singleton_prod_singleton, Measure.count_singleton,
    Fintype.card_prod, Nat.cast_mul, one_div]
  exact ENNReal.mul_inv (Or.inr (ENNReal.natCast_ne_top _)) (Or.inl (ENNReal.natCast_ne_top _))

end TauCeti.Probability
