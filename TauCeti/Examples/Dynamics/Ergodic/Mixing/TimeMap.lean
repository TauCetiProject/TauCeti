/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Mixing.TimeMap

/-!
# Checks: mixing of a real flow and of its time maps

* **A mixing flow with a nonzero period has a measure taking only the values `0` and `1`**: if
  the time-`t` map is the identity for some `t ≠ 0`, and the flow is mixing, then the correlation
  of a measurable set `B` with itself under that map is `μ(B)` at every time, so `μ(B) = μ(B)²`
  and `μ(B)` is `0` or `1`. For example, the translation flow of `ℝ / ℤ` with Haar measure has
  period `1`, so it is not mixing.
* **Mixing passes between time maps**: if one time-`t` map with `t ≠ 0` is strongly mixing, so is
  every time-`s` map with `s ≠ 0`, such as its inverse and its square root in the flow.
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
  refine (isMixingOfOrder_one_iff.1
    ((addMixingAlong_real_cocompact_iff_isMixingOfOrder_one ht).1 h)).2.measureReal_eq_zero_or_one
    hB fun n ↦ .of_eq ?_
  ext x
  exact iff_of_eq (congrArg (· ∈ B) (Function.iterate_fixed (hid x) n.val))

/-- Strong mixing of one time map with nonzero time gives strong mixing of every time-`t` map
with `t ≠ 0`. -/
example {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (h : IsMixingOfOrder (s +ᵥ · : X → X) μ 1) :
    IsMixingOfOrder (t +ᵥ · : X → X) μ 1 :=
  (addMixingAlong_real_cocompact_iff_isMixingOfOrder_one ht).1 <|
    (addMixingAlong_real_cocompact_iff_isMixingOfOrder_one hs).2 h

end TauCeti.Examples.Mixing
