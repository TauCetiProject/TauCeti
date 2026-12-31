/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomSums.CoefficientLaw
public import TauCeti.Probability.RandomSums.MomentBound.Basic
import TauCeti.Probability.Distributions.Gaussian.LpSpan
import TauCeti.Probability.Distributions.Gaussian.Norm.ConvexOrder
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.RandomSums.CoefficientLaw.Gaussian
import TauCeti.Probability.RandomSums.Norm.Seminorm
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Sharp moment comparison for Gaussian sums across the second moment

Let `S = ∑ i, γᵢ xᵢ` be a finite sum of vectors in a seminormed space over `ℝ` or `ℂ` whose
coefficients are independent with a common standard Gaussian law: real standard Gaussian, or
circular Gaussian with second absolute moment one. The Kahane–Khintchine inequalities compare the
`L^q` and `L^p` norms of `S` up to a constant. For `0 < p ≤ 2 ≤ q < ∞` this file proves the
comparison with the ratio `c q / c p`, where `c s` is the `L^s` norm of one standard real Gaussian
variable. For real coefficients the ratio is the best constant in every nonzero space. For circular
ones it is an upper bound.

The norm of `S` is a continuous seminorm of the coefficient vector (`TauCeti.synthesisSeminorm`),
whose law is a centred Gaussian measure on a finite-dimensional real space. The comparison is thus
a case of the one for Gaussian seminorms,
`ProbabilityTheory.IsGaussian.eLpNorm_id_mul_eLpNorm_seminorm_le`.

## Main results

* `MeasureTheory.Measure.IsStandardGaussianLaw.eLpNorm_id_gaussianReal_mul_lawNorm_le`: the
  comparison for one family of vectors.
* `MeasureTheory.Measure.IsStandardGaussianLaw.momentBound_of_eLpNorm_id_gaussianReal_le`: a
  constant admissible for one real Gaussian variable is admissible in `TauCeti.MomentBound`.
* `TauCeti.momentBound_gaussianReal_iff`: for real coefficients and a nonzero space, these are all
  the admissible constants.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Annals of Probability 27 (1999), 1922–1938, Corollary 3, where the same constant is obtained for
  real coefficients and all `0 < p ≤ q < ∞`.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2.
-/

public section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal

variable {p q : ℝ≥0∞}

namespace MeasureTheory.Measure.IsStandardGaussianLaw

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] {ν : Measure 𝕜}

/-- **Sharp Kahane–Khintchine inequality for Gaussian sums across the second moment.** Let `ν` be a
standard Gaussian law over `ℝ` or `ℂ`, let `p ≤ 2 ≤ q < ∞`, and let `c s` be the `L^s` norm of a
standard real Gaussian variable. For every finite family `x` in a seminormed space, `c p` times the
`q`-th moment norm of the Gaussian sum of `x` is at most `c q` times its `p`-th moment norm.
Equality holds for one vector and real coefficients. -/
theorem eLpNorm_id_gaussianReal_mul_lawNorm_le {ι : Type*} [Fintype ι]
    (hν : ν.IsStandardGaussianLaw) (x : ι → E) (hp : p ≤ 2) (hq : 2 ≤ q) (hq' : q ≠ ∞) :
    eLpNorm id p (gaussianReal 0 1) * ν.lawNorm q x ≤
      eLpNorm id q (gaussianReal 0 1) * ν.lawNorm p x := by
  have := hν.isProbabilityMeasure
  have := hν.isGaussian
  simpa only [Seminorm.coe_restrictScalars, Measure.eLpNorm_synthesisSeminorm] using
    IsGaussian.eLpNorm_id_mul_eLpNorm_seminorm_le hν.integral_id_pi_eq_zero
      ((synthesisSeminorm 𝕜 x).restrictScalars ℝ).continuous_of_finiteDimensional hp hq hq'

/-- Let `ν` be a standard Gaussian law over `ℝ` or `ℂ` and `p ≤ 2 ≤ q < ∞`. If `K` compares the
`q`-th with the `p`-th moment norm of one standard real Gaussian variable, then it does so for all
finite sums with coefficients of law `ν` in any seminormed space. -/
theorem momentBound_of_eLpNorm_id_gaussianReal_le (hν : ν.IsStandardGaussianLaw) (hp : p ≤ 2)
    (hq : 2 ≤ q) (hq' : q ≠ ∞) {K : ℝ≥0}
    (h : eLpNorm id q (gaussianReal 0 1) ≤ K * eLpNorm id p (gaussianReal 0 1)) :
    MomentBound ν E q p K := by
  refine momentBound_iff.2 fun n x ↦ ?_
  have hc : eLpNorm id p (gaussianReal 0 1) ≠ 0 := fun h0 ↦
    Probability.eLpNorm_id_gaussianReal_ne_zero 0 one_ne_zero (zero_lt_two.trans_le hq).ne'
      (by simpa [h0] using h)
  have h1 := hν.eLpNorm_id_gaussianReal_mul_lawNorm_le x hp hq hq'
  simp only [Measure.lawNorm_def] at h1
  refine (ENNReal.mul_le_mul_iff_right hc (Probability.eLpNorm_id_gaussianReal_lt_top 0 1
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp)).ne).1 (h1.trans ?_)
  rw [← mul_assoc, mul_comm (eLpNorm id p _) (K : ℝ≥0∞)]
  gcongr

end MeasureTheory.Measure.IsStandardGaussianLaw

namespace TauCeti

/-- **The admissible real Gaussian moment multipliers across the second moment.** For
`p ≤ 2 ≤ q < ∞` and a nonzero real normed space `E`, a constant `K` compares the `q`-th with the
`p`-th moment norm of all finite real Gaussian sums in `E` exactly when it does so for a single
standard real Gaussian variable. For `0 < p` there is therefore a least multiplier, the ratio of
the `L^q` and `L^p` norms of that variable, and it is the same for all `E`. For `p = 0` no
multiplier is admissible and both sides are false, since the `L^0` norm is zero and the `L^q` norm
of the variable is not. -/
theorem momentBound_gaussianReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] (hp : p ≤ 2) (hq : 2 ≤ q) (hq' : q ≠ ∞) {K : ℝ≥0} :
    MomentBound (gaussianReal 0 1) E q p K ↔
      eLpNorm id q (gaussianReal 0 1) ≤ K * eLpNorm id p (gaussianReal 0 1) :=
  ⟨MomentBound.eLpNorm_id_le,
    Measure.isStandardGaussianLaw_gaussianReal.momentBound_of_eLpNorm_id_gaussianReal_le hp hq hq'⟩

end TauCeti
