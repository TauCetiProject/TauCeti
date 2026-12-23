/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import TauCeti.InformationTheory.Hellinger.Gaussian
import TauCeti.InformationTheory.Hellinger.Kakutani

/-!
# Equivalence of Gaussian sequence laws

A sequence of independent Gaussian coordinates `N(dₙ, wₙ)` with positive variances has a law on
`ℕ → ℝ` that is equivalent to the law of independent standard normal coordinates as soon as
`∑ dₙ² < ∞` and `∑ (wₙ - 1)² < ∞`: the squared Hellinger distance of `N(0, 1)` and `N(d, w)` is at
most `2 (w - 1)² + d² / 2` (`TauCeti.sqHellinger_gaussianReal_zero_one_le`), so Kakutani's theorem
applies in both directions.

## Main results

* `TauCeti.infinitePi_gaussianReal_absolutelyContinuous`,
  `TauCeti.infinitePi_gaussianReal_absolutelyContinuous'`: the two absolute continuities.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

variable {d : ℕ → ℝ} {w : ℕ → ℝ≥0}

/-- The squared Hellinger distances of the coordinates are summable. -/
private theorem summable_sqHellinger_gaussianReal (hd : Summable fun n ↦ d n ^ 2)
    (hs : Summable fun n ↦ ((w n : ℝ) - 1) ^ 2) :
    Summable fun n ↦ sqHellinger (gaussianReal 0 1) (gaussianReal (d n) (w n)) :=
  .of_nonneg_of_le (fun _ ↦ sqHellinger_nonneg _ _)
    (fun n ↦ sqHellinger_gaussianReal_zero_one_le (d n) (w n))
    ((hs.mul_left 2).add (hd.div_const 2))

/-- The law of independent Gaussian coordinates `N(dₙ, wₙ)` with positive variances,
`∑ dₙ² < ∞` and `∑ (wₙ - 1)² < ∞` is absolutely continuous with respect to the law of independent
standard normal coordinates. -/
theorem infinitePi_gaussianReal_absolutelyContinuous (hw : ∀ n, w n ≠ 0)
    (hd : Summable fun n ↦ d n ^ 2) (hs : Summable fun n ↦ ((w n : ℝ) - 1) ^ 2) :
    Measure.infinitePi (fun n ↦ gaussianReal (d n) (w n)) ≪
      Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1 :=
  infinitePi_absolutelyContinuous_of_summable_sqHellinger
    (fun n ↦ (gaussianReal_absolutelyContinuous _ (hw n)).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero))
    (summable_sqHellinger_gaussianReal hd hs)

/-- The law of independent standard normal coordinates is absolutely continuous with respect to
the law of independent Gaussian coordinates `N(dₙ, wₙ)` with positive variances, `∑ dₙ² < ∞` and
`∑ (wₙ - 1)² < ∞`. -/
theorem infinitePi_gaussianReal_absolutelyContinuous' (hw : ∀ n, w n ≠ 0)
    (hd : Summable fun n ↦ d n ^ 2) (hs : Summable fun n ↦ ((w n : ℝ) - 1) ^ 2) :
    Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) ≪
      Measure.infinitePi fun n ↦ gaussianReal (d n) (w n) :=
  infinitePi_absolutelyContinuous_of_summable_sqHellinger
    (fun n ↦ (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ (hw n)))
    ((summable_sqHellinger_gaussianReal hd hs).congr fun _ ↦ sqHellinger_comm _ _)

end TauCeti
