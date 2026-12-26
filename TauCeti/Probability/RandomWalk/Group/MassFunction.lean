/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.Countable
public import TauCeti.Probability.RandomWalk.Group.Basic

/-!
# The mass function of a convolution power of a measure

On a countable group with measurable singletons, a finite measure `μ` is determined by its mass
function `g ↦ μ {g}`. The convolution powers `μ^{*n} = μ.mconvolutionPower n` of the measure and
the convolution powers `TauCeti.convPow` of its mass function correspond: the mass function of
`μ^{*n}` is the `n`-th convolution power of the mass function of `μ`. This lets quantities defined
for mass functions, such as the return probabilities `TauCeti.returnProb` and the spectral radius
`TauCeti.walkSpectralRadius`, be read off the laws `μ^{*n}` of the random walk with step law `μ`.

## Main results

* `MeasureTheory.Measure.measureReal_mconvolutionPower_singleton`: the mass of `{g}` under `μ^{*n}`
  is `convPow (fun a ↦ μ.real {a}) n g`.
-/

public section

open TauCeti
open scoped ENNReal DiscreteConvolution

namespace MeasureTheory.Measure

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]

/-- On a countable group with measurable singletons, the real mass of `{g}` under the `n`-th
convolution power of a finite measure `μ` is the value at `g` of the `n`-th convolution power
`TauCeti.convPow` of the mass function `a ↦ μ.real {a}`. -/
theorem measureReal_mconvolutionPower_singleton (μ : Measure G) [IsFiniteMeasure μ] (n : ℕ)
    (g : G) : (μ.mconvolutionPower n).real {g} = convPow (fun a ↦ μ.real {a}) n g := by
  induction n generalizing g with
  | zero =>
    classical
    by_cases hg : g = 1 <;> simp [hg, measureReal_def]
  | succ n ih =>
    rw [convPow_succ', DiscreteConvolution.ringConvolution_eq_tsum_inv_mul,
      mconvolutionPower_succ', measureReal_def, mconv_apply_singleton,
      ENNReal.tsum_toReal_eq fun x ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
    simp only [ENNReal.toReal_mul, ← measureReal_def, ih]

end MeasureTheory.Measure
