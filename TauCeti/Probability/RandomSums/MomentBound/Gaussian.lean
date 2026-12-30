/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.RandomSums.MomentBound.Basic
public import TauCeti.Probability.RandomSums.Norm
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Function.LpSeminorm.Norm
import TauCeti.Probability.Distributions.Gaussian.LpSpan
import TauCeti.Probability.Distributions.Gaussian.Norm.ConvexOrder
import TauCeti.Probability.Distributions.Gaussian.Pi
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Sharp moment comparison for real Gaussian sums across the second moment

For finite sums `∑ i, γ i • x i` with independent standard real Gaussian coefficients and vectors
in a real normed space, the Kahane–Khintchine inequalities compare the `L^q` and `L^p` norms up to
a constant. For `0 < p ≤ 2 ≤ q < ∞` the best constant is that of a single real Gaussian variable,
`c q / c p` with `c s` its `L^s` norm, in every nonzero space. The norm of the sum is a seminorm of
the coefficient vector, so this is a case of the comparison for Gaussian seminorms,
`ProbabilityTheory.IsGaussian.eLpNorm_id_mul_eLpNorm_seminorm_le`.

## Main results

* `TauCeti.eLpNorm_id_mul_lawNorm_gaussianReal_le`: the comparison for one family of vectors.
* `TauCeti.momentBound_gaussianReal_iff`: the constants admissible in `TauCeti.MomentBound` are
  those admissible for one scalar variable.

## References

* R. Latała and K. Oleszkiewicz, *Gaussian measures of dilatations of convex symmetric sets*,
  Annals of Probability 27 (1999), 1922–1938, Corollary 3, where the same constant is obtained for
  all `0 < p ≤ q < ∞`.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.2.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

variable {p q : ℝ≥0∞}

/-- **Sharp Kahane–Khintchine inequality for real Gaussian sums across the second moment.** Let
`p ≤ 2 ≤ q < ∞` and let `c s` be the `L^s` norm of a standard real Gaussian variable. For every
finite family `x` in a real seminormed space, `c p` times the `q`-th moment norm of the Gaussian
sum of `x` is at most `c q` times its `p`-th moment norm. Equality holds for one vector. -/
theorem eLpNorm_id_mul_lawNorm_gaussianReal_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ι : Type*} [Fintype ι] (x : ι → E) (hp : p ≤ 2) (hq : 2 ≤ q)
    (hq' : q ≠ ∞) :
    eLpNorm id p (gaussianReal 0 1) * (gaussianReal 0 1).lawNorm q x ≤
      eLpNorm id q (gaussianReal 0 1) * (gaussianReal 0 1).lawNorm p x := by
  let N : Seminorm ℝ (ι → ℝ) := (normSeminorm ℝ E).comp (Fintype.linearCombination ℝ x)
  have hN : ⇑N = fun z ↦ ‖∑ i, z i • x i‖ := by
    ext z
    simp [N, Fintype.linearCombination_apply]
  have hNc : Continuous N := N.continuous_of_finiteDimensional
  have h0 : (Measure.pi fun _ : ι ↦ gaussianReal 0 1)[id] = 0 := by
    ext i
    have h1 := eval_integral (μ := Measure.pi fun _ : ι ↦ gaussianReal 0 1) (f := id)
      (fun i ↦ integrable_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (i := i)
        IsGaussian.integrable_id) i
    rw [h1]
    exact (integral_comp_eval (μ := fun _ : ι ↦ gaussianReal 0 1) (i := i)
      aestronglyMeasurable_id).trans (by simp)
  have hlaw (s : ℝ≥0∞) : eLpNorm N s (Measure.pi fun _ : ι ↦ gaussianReal 0 1) =
      (gaussianReal 0 1).lawNorm s x := by
    rw [Measure.lawNorm_def, hN]
    exact eLpNorm_norm_of_seminormedAddGroup _
      (by fun_prop : Continuous fun z : ι → ℝ ↦ ∑ i, z i • x i).aestronglyMeasurable
  simpa only [hlaw] using IsGaussian.eLpNorm_id_mul_eLpNorm_seminorm_le h0 hNc hp hq hq'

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
      eLpNorm id q (gaussianReal 0 1) ≤ K * eLpNorm id p (gaussianReal 0 1) := by
  refine ⟨MomentBound.eLpNorm_id_le, fun h ↦ momentBound_iff.2 fun n x ↦ ?_⟩
  have hc : eLpNorm id p (gaussianReal 0 1) ≠ 0 := fun h0 ↦
    Probability.eLpNorm_id_gaussianReal_ne_zero 0 one_ne_zero (zero_lt_two.trans_le hq).ne'
      (by simpa [h0] using h)
  have h1 := eLpNorm_id_mul_lawNorm_gaussianReal_le x hp hq hq'
  simp only [Measure.lawNorm_def] at h1
  refine (ENNReal.mul_le_mul_iff_right hc (Probability.eLpNorm_id_gaussianReal_lt_top 0 1
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp)).ne).1 (h1.trans ?_)
  rw [← mul_assoc, mul_comm (eLpNorm id p _) (K : ℝ≥0∞)]
  gcongr

end TauCeti
