/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.Integration
import TauCeti.InformationTheory.Hellinger.Gaussian
import TauCeti.InformationTheory.Hellinger.Kakutani
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Independence.InfinitePi

/-!
# Laws of independent Gaussian coordinates

This file is about the law of a family of independent Gaussian coordinates `N(bᵢ, wᵢ)`, the product
measure on `ι → ℝ`. Its second moments are `E xᵢ xⱼ = bᵢ bⱼ` for `i ≠ j` and `E xᵢ² = bᵢ² + wᵢ`.

For a sequence of coordinates with positive variances, this law is equivalent to the law of
independent coordinates `N(aₙ, 1)` as soon as `∑ (aₙ - bₙ)² < ∞` and `∑ (wₙ - 1)² < ∞`: the squared
Hellinger distance of `N(a, 1)` and `N(b, w)` is at most `2 (w - 1)² + (a - b)² / 2`
(`TauCeti.sqHellinger_gaussianReal_one_le`), so Kakutani's theorem applies in both directions.

## Main results

* `TauCeti.integral_eval_mul_eval_infinitePi_gaussianReal`: the second moments.
* `TauCeti.infinitePi_gaussianReal_absolutelyContinuous`,
  `TauCeti.infinitePi_gaussianReal_absolutelyContinuous'`: the two absolute continuities.

## References

* S. Kakutani, *On equivalence of infinite product measures*, Ann. of Math. 49 (1948), 214–224.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti

/-- The second moments of independent Gaussian coordinates `N(mᵢ, vᵢ)`: `E xᵢ xⱼ = mᵢ mⱼ` for
`i ≠ j`, and `E xᵢ² = mᵢ² + vᵢ`. -/
theorem integral_eval_mul_eval_infinitePi_gaussianReal {ι : Type*} [DecidableEq ι] (m : ι → ℝ)
    (v : ι → ℝ≥0) (i j : ι) :
    ∫ x, x i * x j ∂(Measure.infinitePi fun i ↦ gaussianReal (m i) (v i)) =
      m i * m j + if i = j then (v i : ℝ) else 0 := by
  set ρ := Measure.infinitePi fun i ↦ gaussianReal (m i) (v i)
  have hlaw (i : ι) : HasLaw (fun x : ι → ℝ ↦ x i) (gaussianReal (m i) (v i)) ρ :=
    (measurePreserving_eval_infinitePi (fun i ↦ gaussianReal (m i) (v i)) i).hasLaw
  split_ifs with hij
  · subst hij
    simpa [sq, add_comm] using (hlaw i).integral_sq_gaussianReal
  · rw [((Probability.iIndepFun_eval_infinitePi _).indepFun hij).integral_fun_mul_eq_mul_integral
      (hlaw i).aemeasurable.aestronglyMeasurable (hlaw j).aemeasurable.aestronglyMeasurable,
      (hlaw i).integral_gaussianReal, (hlaw j).integral_gaussianReal, add_zero]

variable {a b : ℕ → ℝ} {w : ℕ → ℝ≥0}

/-- The law of independent Gaussian coordinates `N(bₙ, wₙ)` with positive variances is absolutely
continuous with respect to the law of independent coordinates `N(aₙ, 1)` if `∑ (aₙ - bₙ)² < ∞` and
`∑ (wₙ - 1)² < ∞`. -/
theorem infinitePi_gaussianReal_absolutelyContinuous (hw : ∀ n, w n ≠ 0)
    (hab : Summable fun n ↦ (a n - b n) ^ 2) (hs : Summable fun n ↦ ((w n : ℝ) - 1) ^ 2) :
    Measure.infinitePi (fun n ↦ gaussianReal (b n) (w n)) ≪
      Measure.infinitePi fun n ↦ gaussianReal (a n) 1 :=
  infinitePi_absolutelyContinuous_of_summable_sqHellinger
    (fun n ↦ (gaussianReal_absolutelyContinuous _ (hw n)).trans
      (gaussianReal_absolutelyContinuous' _ one_ne_zero))
    (summable_sqHellinger_gaussianReal_one hab hs)

/-- The law of independent Gaussian coordinates `N(aₙ, 1)` is absolutely continuous with respect to
the law of independent coordinates `N(bₙ, wₙ)` with positive variances if `∑ (aₙ - bₙ)² < ∞` and
`∑ (wₙ - 1)² < ∞`. -/
theorem infinitePi_gaussianReal_absolutelyContinuous' (hw : ∀ n, w n ≠ 0)
    (hab : Summable fun n ↦ (a n - b n) ^ 2) (hs : Summable fun n ↦ ((w n : ℝ) - 1) ^ 2) :
    Measure.infinitePi (fun n ↦ gaussianReal (a n) 1) ≪
      Measure.infinitePi fun n ↦ gaussianReal (b n) (w n) :=
  infinitePi_absolutelyContinuous_of_summable_sqHellinger
    (fun n ↦ (gaussianReal_absolutelyContinuous _ one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' _ (hw n)))
    ((summable_sqHellinger_gaussianReal_one hab hs).congr fun _ ↦ sqHellinger_comm _ _)

end TauCeti
