/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude Code
-/
module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.UniformOn
import TauCeti.Probability.Distributions.Uniform.Finite.Basic

/-!
# The uniform law on a rectangle

The uniform law on a product `s ×ˢ t` of two sets is the product of the uniform laws on `s` and `t`.
This is the binary counterpart of `ProbabilityTheory.uniformOn_pi`; the case of the whole types is
`TauCeti.Probability.uniformOn_univ_prod`.

## Main statements

* `Set.uniformOn_prod`: `uniformOn (s ×ˢ t) = (uniformOn s).prod (uniformOn t)`.
-/

public section

open MeasureTheory ProbabilityTheory

namespace Set

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β]

/-- The uniform law on a rectangle is the product of the uniform laws on its sides. If a side is
empty or infinite, both measures are zero. -/
theorem uniformOn_prod (s : Set α) (t : Set β) :
    uniformOn (s ×ˢ t) = (uniformOn s).prod (uniformOn t) := by
  -- Transport the uniform law on the product of the types `s` and `t` along the inclusions.
  have hs : BijOn (Subtype.val : s → α) univ s :=
    ⟨fun x _ ↦ x.property, Subtype.val_injective.injOn, by simp [SurjOn]⟩
  have ht : BijOn (Subtype.val : t → β) univ t :=
    ⟨fun x _ ↦ x.property, Subtype.val_injective.injOn, by simp [SurjOn]⟩
  have hprod : BijOn (Prod.map (Subtype.val : s → α) (Subtype.val : t → β)) univ (s ×ˢ t) := by
    rw [← univ_prod_univ]
    exact hs.prodMap ht
  rw [← hs.map_uniformOn, ← ht.map_uniformOn,
    Measure.map_prod_map _ _ measurable_subtypeVal measurable_subtypeVal,
    ← TauCeti.Probability.uniformOn_univ_prod, hprod.map_uniformOn]

end Set
