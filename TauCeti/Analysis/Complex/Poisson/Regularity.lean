/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Analysis.Complex.Poisson.Fourier
import TauCeti.Analysis.Sobolev.Circle.Multiplier
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Fourier regularity of positive powers of Poisson polynomials

Poisson dilation of a trigonometric polynomial remains smooth, including at the identity
radius (`Finset.contDiff_poissonDilation_sum_fourier`). Strictly positive integrable real data
remain strictly positive (`poissonDilation_pos`). Consequently every real power
of a positive Poisson polynomial has absolutely summable Fourier coefficients with every
natural frequency weight. In particular, the weight `1 + |n|` puts these powers in the
domain of the Fourier generator with symbol `|n|`.

This justifies applying generator and energy identities to nonintegral powers of positive
data in logarithmic Sobolev and hypercontractive arguments. Such powers need not themselves
be trigonometric polynomials.

## References

* F. B. Weissler, *Logarithmic Sobolev inequalities and hypercontractive estimates on the
  circle*, J. Funct. Anal. **37** (1980), 218–234.
-/

public section

open Complex MeasureTheory

namespace TauCeti

/-- Every real power of the real part of a strictly positive Poisson polynomial has
absolutely summable Fourier coefficients with any natural frequency weight. Positivity is
assumed on the initial polynomial, so the assertion applies at every radius. -/
theorem _root_.Finset.summable_abs_pow_mul_norm_fourierCoeff_rpow_poissonDilation
    (s : Finset ℤ) (a : ℤ → ℂ)
    (hpos : ∀ x : UnitAddCircle, 0 < (∑ n ∈ s, a n * AddCircle.fourier n x).re)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (r : ℝ) (k : ℕ) :
    Summable fun n : ℤ ↦ |(n : ℝ)| ^ k * ‖AddCircle.fourierCoeff
      (fun x : UnitAddCircle ↦
        Complex.ofReal ((poissonDilation ρ (fun y : UnitAddCircle ↦
          ∑ j ∈ s, a j * AddCircle.fourier j y) x).re ^ r)) n‖ := by
  have hm : Integrable (fun x : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n x)
      AddCircle.haarAddCircle := (by fun_prop : Continuous _).integrable_of_hasCompactSupport
        (.of_compactSpace _)
  have hcomm : poissonDilation ρ
      (fun x : UnitAddCircle ↦ (∑ n ∈ s, a n * AddCircle.fourier n x).re) =
      fun x ↦ (poissonDilation ρ
        (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y) x).re :=
    reCLM.poissonDilation_comp hρ0 hρ1 hm
  have hp (x : UnitAddCircle) : 0 <
      (poissonDilation ρ (fun y : UnitAddCircle ↦ ∑ n ∈ s, a n * AddCircle.fourier n y) x).re := by
    rw [← congrFun hcomm x]
    exact poissonDilation_pos hρ0 hρ1 hm.re hpos x
  refine .of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
    (CircleSobolev.summable_weight_mul_norm_fourierCoeff_of_contDiff (f := fun x ↦
      Complex.ofReal ((poissonDilation ρ (fun y : UnitAddCircle ↦
        ∑ j ∈ s, a j * AddCircle.fourier j y) x).re ^ r))
      (ofRealCLM.contDiff.comp ((reCLM.contDiff.comp
        (s.contDiff_poissonDilation_sum_fourier a hρ0 hρ1)).rpow_const_of_ne
          fun t ↦ (hp t).ne')) k)
  rw [CircleSobolev.weight_natCast]
  gcongr
  linarith

end TauCeti
