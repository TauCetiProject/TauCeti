/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.MeasureTheory.Measure.CharacteristicFunction.Moments
import TauCeti.Probability.Distributions.Cauchy.CharFun
import TauCeti.Probability.Distributions.Cauchy.Tail
import TauCeti.Probability.Moments.Tail.Recursion

/-!
# Checks for the moment criteria on the Cauchy law

The standard Cauchy law has no first moment, and accordingly it satisfies the hypothesis of neither
of two moment criteria.

* Its two-sided tail is `N(x) = 1 - (2 / π) arctan x`, and `N(x C) / N(x) → 1 / C` for `C > 0`.
  For `q < 1 / C` the tail recursion `N(x C) ≤ q N(x)` therefore fails for all large `x`. This
  agrees with `TauCeti.memLp_of_tail_le_mul`, whose hypothesis, a tail recursion for every
  `q ∈ (0, 1)`, would give moments of every order.
* Its characteristic function is `exp (-|t|)`, which is not differentiable at `0`. This agrees with
  `ContDiffAt.memLp_id_of_charFun`, by which a characteristic function that is `C²` at `0` would
  give a second moment.

## References

* W. Bryc, *The Normal Distribution: Characterizations with Applications*, Lecture Notes in
  Statistics 100, Springer, 1995; revised online version of 29 October 2008 from the author's
  page (homepages.uc.edu/~brycwz). Cor 1.3.3, p. 8, and Thm 1.5.1, p. 12, of the revised version.
-/

public section

open Filter MeasureTheory ProbabilityTheory TauCeti.Probability
open scoped Topology

namespace TauCeti.Examples.Cauchy

/-- The two-sided tail of the standard Cauchy law is `1 - (2 / π) arctan x`. -/
example {x : ℝ} (hx : 0 ≤ x) :
    (cauchyMeasure 0 1).real {y | x ≤ |y|} = 1 - 2 / Real.pi * Real.arctan x := by
  simpa using cauchyMeasure_real_setOf_le_abs_sub 0 one_ne_zero hx

/-- The tail ratio of the standard Cauchy law under the dilation by `C > 0` tends to `1 / C`. -/
theorem tendsto_cauchyMeasure_real_setOf_le_abs_mul_div {C : ℝ} (hC : 0 < C) :
    Tendsto (fun x ↦ (cauchyMeasure 0 1).real {y | x * C ≤ |y|} /
      (cauchyMeasure 0 1).real {y | x ≤ |y|}) atTop (𝓝 C⁻¹) := by
  simpa [Real.rpow_neg_one] using
    (isRegularlyVarying_cauchyMeasure_real_setOf_le_abs_sub 0 one_ne_zero).tendsto_div C hC

/-- For `q < 1 / C`, the tail of the standard Cauchy law satisfies `q N(x) < N(x C)` for all
large `x`. -/
example {C q : ℝ} (hC : 0 < C) (hq : q < C⁻¹) :
    ∀ᶠ x in atTop, q * (cauchyMeasure 0 1).real {y | x ≤ |y|} <
      (cauchyMeasure 0 1).real {y | x * C ≤ |y|} := by
  filter_upwards
    [(tendsto_cauchyMeasure_real_setOf_le_abs_mul_div hC).eventually (lt_mem_nhds hq),
    (isRegularlyVarying_cauchyMeasure_real_setOf_le_abs_sub 0 one_ne_zero).eventually_pos]
    with x hx hpos
  simp only [sub_zero] at hpos
  exact (lt_div_iff₀ hpos).1 hx

/-- The standard Cauchy law has no first moment. -/
theorem not_memLp_id_one : ¬ MemLp id 1 (cauchyMeasure 0 1) := by
  rw [memLp_one_iff_integrable]
  exact not_integrable_id_cauchyMeasure 0 one_ne_zero

/-- By `TauCeti.memLp_of_tail_le_mul`, the lack of a first moment rules out a tail recursion
`N(C x) ≤ q N(x)` for every `q ∈ (0, 1)`, whatever the dilation `C`. -/
example {C : ℝ} :
    ¬ ∀ q : ℝ, 0 < q → q < 1 → ∃ x₀ : ℝ, ∀ x, x₀ < x →
      (cauchyMeasure 0 1).real {y | C * x ≤ |id y|} ≤
        q * (cauchyMeasure 0 1).real {y | x ≤ |id y|} := fun h ↦
  not_memLp_id_one (memLp_of_tail_le_mul aemeasurable_id h 1 ENNReal.one_ne_top)

/-- The characteristic function of the standard Cauchy law is `exp (-|t|)`. -/
example (t : ℝ) : charFun (cauchyMeasure 0 1) t = Complex.exp (-|t|) := by
  simp

/-- The characteristic function of the standard Cauchy law is not differentiable at `0`. -/
example : ¬ DifferentiableAt ℝ (charFun (cauchyMeasure 0 1)) 0 := by
  simp

/-- By `ContDiffAt.memLp_id_of_charFun`, the lack of a first moment, and hence of a second, rules
out a characteristic function that is `C²` at `0`. -/
example : ¬ ContDiffAt ℝ 2 (charFun (cauchyMeasure 0 1)) 0 := fun h ↦
  not_memLp_id_one <| (ContDiffAt.memLp_id_of_charFun (k := 1) (by exact_mod_cast h)).mono_exponent
    (by norm_num)

end TauCeti.Examples.Cauchy
