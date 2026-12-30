/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.GaltonWatson.KestenStigum

/-!
# Example: the Kesten–Stigum theorem for binary splitting

In binary splitting, each individual has two children with probability `a` and none with probability
`1 - a`: the offspring law is `ProbabilityTheory.bernoulliMeasure 2 0 a`. The offspring mean is
`2 a`, so for `a > 1 / 2` the process is supercritical, and it dies out with probability
`(1 - a) / a`. The offspring law is bounded, so its `L log L` moment is finite and the Kesten–Stigum
theorem `MeasureTheory.Measure.IsGaltonWatson.kestenStigum` applies: the limit `W` of
`Z n / (2 a) ^ n` has mean `1` and vanishes with probability exactly `(1 - a) / a`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press (2016),
  §5.1.
-/

public section

open Filter MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped Topology unitInterval

namespace TauCeti.Examples.GaltonWatsonKestenStigum

/-- For `a > 1 / 2`, binary splitting dies out with probability `(1 - a) / a`. -/
private theorem extinctionProb_bernoulliMeasure_two_zero {a : I} (ha : 1 / 2 < (a : ℝ)) :
    (bernoulliMeasure 2 0 a).extinctionProb = (1 - a) / a := by
  have ha0 : (0 : ℝ) < a := by linarith
  refine (eq_extinctionProb_of_pgf_eq_self ?_
    (div_nonneg (unitInterval.one_sub_nonneg a) ha0.le) ((div_lt_one ha0).2 (by linarith)) ?_).symm
  · simp
  · simp only [pgf_def, id_eq, integral_bernoulliMeasure, smul_eq_mul, pow_zero]
    field_simp
    ring

/-- **The Kesten–Stigum theorem for binary splitting.** If each individual has two children with
probability `a > 1 / 2` and none otherwise, then `Z n / (2 a) ^ n` converges almost surely to a
limit `W` which has mean `1` and vanishes with probability `(1 - a) / a`, the probability of
extinction. -/
theorem kestenStigum_bernoulliMeasure_two_zero {Ω : Type*} [MeasurableSpace Ω] {Z : ℕ → Ω → ℕ}
    {μ : Measure Ω} {a : I} (h : IsGaltonWatson (bernoulliMeasure 2 0 a) Z μ)
    (ha : 1 / 2 < (a : ℝ)) :
    ∃ W : Ω → ℝ, Measurable W ∧
      (∀ᵐ ω ∂μ, Tendsto (fun n ↦ (Z n ω : ℝ) / (2 * a) ^ n) atTop (𝓝 (W ω))) ∧
      ∫ ω, W ω ∂μ = 1 ∧ μ.real {ω | W ω = 0} = (1 - a) / a := by
  have hint (g : ℕ → ℝ) : Integrable g (bernoulliMeasure 2 0 a) :=
    integrable_bernoulliMeasure 2 0 a g
  have hm : (bernoulliMeasure 2 0 a).offspringMean = ENNReal.ofReal (2 * a) := by
    rw [offspringMean_eq_ofReal_integral (hint _), integral_bernoulliMeasure]
    simp [mul_comm]
  obtain ⟨W, hWm, hW, hmean, hzero, -⟩ := h.kestenStigum
    (by rw [hm, ENNReal.one_lt_ofReal]; linarith) (by rw [hm]; exact ENNReal.ofReal_ne_top)
  rw [hm, ENNReal.toReal_ofReal (by linarith)] at hW
  exact ⟨W, hWm, hW, hmean.1 (hint _),
    (hzero.1 (hint _)).trans (extinctionProb_bernoulliMeasure_two_zero ha)⟩

end TauCeti.Examples.GaltonWatsonKestenStigum
