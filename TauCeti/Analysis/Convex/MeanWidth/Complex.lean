/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CircleAverage
public import TauCeti.Analysis.Convex.MeanWidth
import TauCeti.Probability.Distributions.Uniform.Sphere.Circle

/-!
# Mean width in the complex plane

For a bounded set `K` in the complex plane, viewed as a two-dimensional real inner product space,
the uniform law on the unit circle is the law of `exp (θ i)` for a uniform angle `θ ∈ [0, 2π]`.
The mean width of `K` is therefore an integral over angles:

`meanWidth K = π⁻¹ ∫₀^{2π} h_K(exp (θ i)) dθ` (`Set.meanWidth_eq_integral_exp`),

where `h_K = realSupportFunction K`. Equivalently, the mean width is twice the circle average of
the support function (`Set.meanWidth_eq_two_mul_circleAverage`). The unit disc has `h_K = 1` and
mean width `2`; the square `[-1, 1]²` has `h_K(exp (θ i)) = |cos θ| + |sin θ|` and mean width
`8 / π`.

This is the form in which Cauchy's perimeter formula is classically stated in the plane: the
perimeter of a convex body is `∫₀^{2π} h_K(exp (θ i)) dθ`.

## References

* H. L. Resnikoff, *On curves and surfaces of constant width*, arXiv:1504.06733, §2.2.2,
  eq. (2.28).
* R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, 2nd ed., Cambridge University
  Press, 2014, §4.2 (mean width).
-/

public section

open Bornology Complex Real TauCeti.Probability

namespace Set

variable {K : Set ℂ}

/-- The mean width of a bounded set in the complex plane is twice the average of its support
function over the unit circle. -/
theorem meanWidth_eq_two_mul_circleAverage (hK : IsBounded K) :
    meanWidth K = 2 * circleAverage (realSupportFunction K) 0 1 := by
  rw [meanWidth_eq_two_mul_integral_realSupportFunction hK,
    integral_uniformSphereMeasure_eq_circleAverage]

/-- **Mean width in the plane.** The mean width of a bounded set `K` in the complex plane is
`π⁻¹ ∫₀^{2π} h_K(exp (θ i)) dθ`. -/
theorem meanWidth_eq_integral_exp (hK : IsBounded K) :
    meanWidth K = π⁻¹ * ∫ θ in 0..2 * π, realSupportFunction K (exp (θ * I)) := by
  simp only [meanWidth_eq_two_mul_circleAverage hK, circleAverage_def, circleMap_zero, ofReal_one,
    one_mul, smul_eq_mul, mul_inv, ← mul_assoc, mul_inv_cancel₀ (two_ne_zero' ℝ)]

end Set
