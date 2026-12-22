/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn

/-!
# The uniform law on a rectangle

The uniform law on a product `s ×ˢ t` of subsets of finite types is the product of the uniform laws
on `s` and `t`. This is the binary counterpart of `ProbabilityTheory.uniformOn_pi`; the case of the
whole types, without finiteness, is `TauCeti.uniformOn_univ_prod`.

## Main statements

* `ProbabilityTheory.uniformOn_prod`: `uniformOn (s ×ˢ t) = (uniformOn s).prod (uniformOn t)`.
-/

public section

open MeasureTheory

namespace ProbabilityTheory

variable {α β : Type*} [Finite α] [Finite β] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace β] [MeasurableSingletonClass β]

/-- On finite types, the uniform law on a rectangle is the product of the uniform laws on its
sides. If a side is empty, both measures are zero. -/
theorem uniformOn_prod (s : Set α) (t : Set β) :
    uniformOn (s ×ˢ t) = (uniformOn s).prod (uniformOn t) := by
  refine (Measure.prod_eq fun u v _ _ ↦ ?_).symm
  lift s to Finset α using Set.toFinite s
  lift t to Finset β using Set.toFinite t
  lift u to Finset α using Set.toFinite u
  lift v to Finset β using Set.toFinite v
  classical
  rw [← Finset.coe_product, ← Finset.coe_product, uniformOn_apply_finset, uniformOn_apply_finset,
    uniformOn_apply_finset, Finset.product_inter_product, Finset.card_product, Finset.card_product,
    Nat.cast_mul, Nat.cast_mul, ENNReal.mul_div_mul_comm] <;> simp

end ProbabilityTheory
