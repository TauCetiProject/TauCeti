/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Mixing.TimeMap

/-!
# Checks: mixing of a real flow and of its time maps

* **A mixing flow is not periodic, unless it is trivial**: if the time-`t` map is the identity for
  some `t ≠ 0`, and the flow is mixing, then the correlation of a measurable set `B` with itself
  under that map is `μ(B)` at every time, so `μ(B) = μ(B)²` and `μ(B)` is `0` or `1`. This covers
  the trivial flow, and the translation flow of `ℝ / ℤ` with `t = 1`.
* **Mixing passes between time maps**: if one time-`t` map with `t ≠ 0` is strongly mixing, so is
  every other one, such as its inverse and its square root in the flow.
-/

public section

open Filter MeasureTheory Set

namespace TauCeti.Examples.Mixing

variable {X : Type*} [MeasurableSpace X] [AddAction ℝ X] [MeasurableVAdd₂ ℝ X] {μ : Measure X}
  [VAddInvariantMeasure ℝ X μ] [IsProbabilityMeasure μ]

/-- If a flow is mixing and its time-`t` map is the identity for some `t ≠ 0`, then every
measurable set has measure `0` or `1`. -/
theorem measureReal_eq_zero_or_one_of_addMixingAlong_of_vadd_eq
    (h : AddMixingAlong ℝ X μ (cocompact ℝ)) {t : ℝ} (ht : t ≠ 0) (hid : ∀ x : X, t +ᵥ x = x)
    {B : Set X} (hB : MeasurableSet B) : μ.real B = 0 ∨ μ.real B = 1 := by
  have hlim := (isMixingOfOrder_one_iff_tendsto.1
    ((addMixingAlong_real_cocompact_iff_isMixingOfOrder_one ht).1 h)).2 hB hB
  rw [show (t +ᵥ · : X → X) = id from funext hid] at hlim
  simp only [Function.iterate_id, preimage_id, inter_self] at hlim
  exact eq_zero_or_one_of_sq_eq_self
    (pow_two (μ.real B) ▸ tendsto_nhds_unique hlim tendsto_const_nhds)

/-- Strong mixing of one time map gives strong mixing of all the others. -/
example {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (h : IsMixingOfOrder (s +ᵥ · : X → X) μ 1) :
    IsMixingOfOrder (t +ᵥ · : X → X) μ 1 :=
  (addMixingAlong_real_cocompact_iff_isMixingOfOrder_one ht).1 <|
    (addMixingAlong_real_cocompact_iff_isMixingOfOrder_one hs).2 h

end TauCeti.Examples.Mixing
