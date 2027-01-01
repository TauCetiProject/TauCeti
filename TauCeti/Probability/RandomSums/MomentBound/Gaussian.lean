/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.Norm
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.MeasureTheory.Integral.Pi.Mean
import TauCeti.Probability.Distributions.Gaussian.LpSpan
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Norm.ConvexOrder
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Probability.RandomSums.Norm.Seminorm
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Sharp moment comparison for Gaussian sums across the second moment

Let `S = ∑ i, γᵢ xᵢ` be a finite sum of vectors in a seminormed space over `ℝ` or `ℂ` whose
coefficients are independent with a common centred Gaussian law `ν`. Over `ℂ` this may be any
centred Gaussian law on the plane, for instance a circular one. The Kahane–Khintchine inequalities
compare the `L^q` and `L^p` norms of `S` up to a constant. For `0 < p ≤ 2 ≤ q < ∞` this file proves
the comparison with the ratio `c q / c p`, where `c s` is the `L^s` norm of one standard real
Gaussian variable. For real coefficients of positive variance the ratio is the best constant in
every nonzero real normed space. For complex ones it is an upper bound.

The norm of `S` is a continuous seminorm of the coefficient vector (`TauCeti.synthesisSeminorm`),
whose law is a centred Gaussian measure on a finite-dimensional real space. The comparison is thus
a case of the one for Gaussian seminorms,
`ProbabilityTheory.IsGaussian.eLpNorm_id_mul_eLpNorm_seminorm_le`.

## Main results

* `ProbabilityTheory.IsGaussian.eLpNorm_id_gaussianReal_mul_lawNorm_le`: the comparison for one
  family of vectors.
* `ProbabilityTheory.IsGaussian.momentBound_of_eLpNorm_id_gaussianReal_le`: a constant admissible
  for one standard real Gaussian variable is admissible in `TauCeti.MomentBound`.
* `TauCeti.momentBound_gaussianReal_iff`: for real coefficients of positive variance and a nonzero
  real normed space, these are all the admissible constants.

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

namespace ProbabilityTheory.IsGaussian

variable {𝕜 E : Type*} [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] [SeminormedAddCommGroup E]
  [NormedSpace 𝕜 E] {ν : Measure 𝕜} [IsGaussian ν]

/-- **Sharp Kahane–Khintchine inequality for Gaussian sums across the second moment.** Let `ν` be a
centred Gaussian law over `ℝ` or `ℂ`, let `p ≤ 2 ≤ q < ∞`, and let `c s` be the `L^s` norm of a
standard real Gaussian variable. For every finite family `x` in a seminormed space, `c p` times the
`q`-th moment norm of the sum of `x` with independent coefficients of law `ν` is at most `c q` times
its `p`-th moment norm. Equality holds for one vector and real coefficients. -/
theorem eLpNorm_id_gaussianReal_mul_lawNorm_le {ι : Type*} [Fintype ι] (hν : ν[id] = 0)
    (x : ι → E) (hp : p ≤ 2) (hq : 2 ≤ q) (hq' : q ≠ ∞) :
    eLpNorm id p (gaussianReal 0 1) * ν.lawNorm q x ≤
      eLpNorm id q (gaussianReal 0 1) * ν.lawNorm p x := by
  simpa only [Seminorm.coe_restrictScalars, Measure.eLpNorm_synthesisSeminorm] using
    eLpNorm_id_mul_eLpNorm_seminorm_le (integral_id_pi_eq_zero fun _ ↦ hν)
      ((synthesisSeminorm 𝕜 x).restrictScalars ℝ).continuous_of_finiteDimensional hp hq hq'

/-- Let `ν` be a centred Gaussian law over `ℝ` or `ℂ` and `p ≤ 2 ≤ q`. If `K` compares the
`q`-th with the `p`-th moment norm of one standard real Gaussian variable, then it does so for all
finite sums of vectors in any seminormed space whose coefficients are independent with common law
`ν`. -/
theorem momentBound_of_eLpNorm_id_gaussianReal_le (hν : ν[id] = 0) (hp : p ≤ 2) (hq : 2 ≤ q)
    {K : ℝ≥0} (h : eLpNorm id q (gaussianReal 0 1) ≤ K * eLpNorm id p (gaussianReal 0 1)) :
    MomentBound ν E q p K := by
  have hpfin := Probability.eLpNorm_id_gaussianReal_lt_top 0 1
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp)
  have hq' : q ≠ ∞ := by
    rintro rfl
    have hmem : MemLp id ∞ (gaussianReal 0 1) :=
      memLp_iff_eLpNorm_of_isFiniteMeasure.2
        (h.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hpfin))
    have := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
    obtain ⟨x, hx, hlt⟩ := (Measure.dense_of_ae (ae_le_lpNorm_exponent_top hmem)).exists_gt
      (lpNorm id ∞ (gaussianReal 0 1))
    exact hlt.not_ge ((Real.le_norm_self x).trans hx)
  refine momentBound_iff.2 fun n x ↦ ?_
  have hc : eLpNorm id p (gaussianReal 0 1) ≠ 0 := fun h0 ↦
    Probability.eLpNorm_id_gaussianReal_ne_zero 0 one_ne_zero (zero_lt_two.trans_le hq).ne'
      (by simpa [h0] using h)
  have h1 := eLpNorm_id_gaussianReal_mul_lawNorm_le hν x hp hq hq'
  simp only [Measure.lawNorm_def] at h1
  refine (ENNReal.mul_le_mul_iff_right hc hpfin.ne).1 (h1.trans ?_)
  rw [← mul_assoc, mul_comm (eLpNorm id p _) (K : ℝ≥0∞)]
  gcongr

end ProbabilityTheory.IsGaussian

namespace TauCeti

/-- **The admissible real Gaussian moment multipliers across the second moment.** For
`p ≤ 2 ≤ q`, a variance `v ≠ 0` and a nonzero real normed space `E`, a constant `K` compares the
`q`-th with the `p`-th moment norm of all finite sums in `E` with independent coefficients of law
`N(0, v)` exactly when it does so for a single standard real Gaussian variable. For `0 < p` and
`q < ∞` the least multiplier is the ratio of the `L^q` and `L^p` norms of that variable, the same
for all `E` and all `v`. For `p = 0` or `q = ∞` no multiplier is admissible, since the variable has
zero `L^0` norm and infinite `L^∞` norm. -/
theorem momentBound_gaussianReal_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] {v : ℝ≥0} (hv : v ≠ 0) (hp : p ≤ 2) (hq : 2 ≤ q) {K : ℝ≥0} :
    MomentBound (gaussianReal 0 v) E q p K ↔
      eLpNorm id q (gaussianReal 0 1) ≤ K * eLpNorm id p (gaussianReal 0 1) := by
  refine ⟨fun h ↦ ?_, IsGaussian.momentBound_of_eLpNorm_id_gaussianReal_le
    integral_id_gaussianReal hp hq⟩
  -- Test with one vector, and cancel the standard deviation `√v`.
  have h1 := h.eLpNorm_id_le
  rw [Probability.eLpNorm_id_gaussianReal_eq_sqrt_mul v q,
    Probability.eLpNorm_id_gaussianReal_eq_sqrt_mul v p, mul_left_comm] at h1
  have hv' : 0 < √(v : ℝ) := Real.sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hv').ne' ENNReal.ofReal_ne_top).1 h1

end TauCeti
