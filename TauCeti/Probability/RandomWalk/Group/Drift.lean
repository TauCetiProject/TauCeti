/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.RandomWalk.Group.Speed
import TauCeti.Algebra.Group.TypeTags.Countable
import TauCeti.Probability.RandomWalk.RateOfEscape

/-!
# The speed of a random walk on the integers is its drift

Let `μ` be a probability measure on a monoid `M`, the step law of the random walk `(Xₙ)`, and let
`φ : M → E` be measurable and additive, `φ (x * y) = φ x + φ y`, with values in a separable real
Banach space `E`. Then `x ↦ ‖φ x‖` is a length on `M`. If `φ` is `μ`-integrable, the speed of the
walk for this length is the norm of the mean step:

`l(μ, ‖φ ·‖) = lim E ‖φ Xₙ‖ / n = ‖∫ φ dμ‖`

(`MeasureTheory.Measure.walkSpeed_norm_eq_norm_integral`).

Indeed `φ Xₙ` is a sum of `n` independent copies of `φ X₁`, and the law of large numbers holds in
`L¹`. So for these lengths a walk has positive speed exactly when it drifts, that is, when its step
has nonzero mean. If `φ` is not integrable, the equality between the speed and `‖∫ φ dμ‖` still
holds in Lean, but only because both sides are then `0` by convention: it says nothing about the
growth of `‖φ Xₙ‖`.

This file records the case of the integers, where `φ` is the inclusion of `ℤ` in `ℝ` and the length
is `|·|`.

For other lengths the speed can be positive without any drift: the simple random walk on a free
group of rank at least two has positive speed for the word length, although by symmetry every
additive function has mean `0`.

## Main result

* `MeasureTheory.Measure.walkSpeed_abs_eq_abs_integral`: on `ℤ`, for the length `|·|`, the speed is
  the absolute value of the mean step.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  p. 475 (the speed, before Theorem 14.9) and Proposition 14.22, pp. 482–483 (the speed of a walk
  with the Liouville property is the mean of an additive function).
-/

public section

namespace MeasureTheory.Measure

/-- **The speed of a random walk on `ℤ` is its drift**: for the length `|·|` it is the absolute
value of the mean of the step. If the step is not integrable, both sides are `0`. -/
theorem walkSpeed_abs_eq_abs_integral (μ : Measure (Multiplicative ℤ))
    [IsProbabilityMeasure μ] :
    μ.walkSpeed (fun g ↦ |(g.toAdd : ℝ)|) = |∫ g, (g.toAdd : ℝ) ∂μ| := by
  simpa only [Real.norm_eq_abs] using
    walkSpeed_norm_eq_norm_integral (μ := μ) (φ := fun g : Multiplicative ℤ ↦ (g.toAdd : ℝ))
      .of_discrete fun x y ↦ by simp

end MeasureTheory.Measure
