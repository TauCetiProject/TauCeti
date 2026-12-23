/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.MeasureTheory.Measure.Stieltjes.Gaps
import TauCeti.Topology.EMetricSpace.VariationOnFromTo

/-!
# The Stieltjes measure of the cumulative variation

Let `f` be a right-continuous function of locally bounded variation on a linear order, which may
have gaps, with values in a pseudometric space. Its cumulative variation
`|f| = variationOnFromTo f univ x₀` from a base point `x₀` is monotone and right-continuous, so it
has a Stieltjes measure `d|f| = stieltjesMeasureOfMono |f|`. This file computes the mass of
`(a, b]` for this measure, and shows that for `a ≤ b` it is at least the distance between `f a`
and `f b`.

## Main statements

* `LocallyBoundedVariationOn.stieltjesMeasureOfMono_variationOnFromTo_Ioc`: the mass of `(a, b]`
  is `ENNReal.ofReal (|f| b - |f| a)`, that is `|f| b - |f| a` if `a ≤ b` and `0` otherwise.
* `LocallyBoundedVariationOn.edist_le_stieltjesMeasureOfMono_variationOnFromTo`: for `a ≤ b`,
  the distance between `f a` and `f b` is at most the mass of `(a, b]`.
-/

public section

open MeasureTheory Set TauCeti

namespace LocallyBoundedVariationOn

variable {R E : Type*} [LinearOrder R] [TopologicalSpace R] [OrderTopology R]
  [MeasurableSpace R] [BorelSpace R] [SecondCountableTopology R] [CompactIccSpace R]
  [PseudoMetricSpace E] {f : R → E}

/-- The Stieltjes measure of the cumulative variation `|f|` of a right-continuous function `f` of
locally bounded variation gives mass `ENNReal.ofReal (|f| b - |f| a)` to `(a, b]`. This is
`|f| b - |f| a` if `a ≤ b`, and `0` if `b ≤ a`, when the interval is empty. -/
theorem stieltjesMeasureOfMono_variationOnFromTo_Ioc (hf : LocallyBoundedVariationOn f univ)
    (hf_rc : IsRightContinuous f) (x₀ a b : R) :
    stieltjesMeasureOfMono (variationOnFromTo f univ x₀) (Ioc a b) =
      ENNReal.ofReal (variationOnFromTo f univ x₀ b - variationOnFromTo f univ x₀ a) := by
  refine (monotoneOn_univ.1 (variationOnFromTo.monotoneOn hf
    (mem_univ _))).stieltjesMeasureOfMono_Ioc (fun x ↦ ?_) a b
  simpa [ContinuousWithinAt] using variationOnFromTo.tendsto_right (l := f x) (mem_univ x₀)
    (mem_univ x) hf (by simpa [ContinuousWithinAt] using hf_rc x)

/-- The Stieltjes measure of the cumulative variation of a right-continuous function `f` of locally
bounded variation dominates the increments of `f`: for `a ≤ b`, the distance between `f a` and `f b`
is at most the mass of `(a, b]`. -/
theorem edist_le_stieltjesMeasureOfMono_variationOnFromTo
    (hf : LocallyBoundedVariationOn f univ) (hf_rc : IsRightContinuous f) (x₀ : R) {a b : R}
    (hab : a ≤ b) :
    edist (f a) (f b) ≤ stieltjesMeasureOfMono (variationOnFromTo f univ x₀) (Ioc a b) := by
  rw [hf.stieltjesMeasureOfMono_variationOnFromTo_Ioc hf_rc]
  exact hf.edist_le_ofReal_variationOnFromTo_sub (mem_univ _) (mem_univ _) (mem_univ _) hab

end LocallyBoundedVariationOn
