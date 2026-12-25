/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.Moments.SubGaussian.Vector
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Transforms
import TauCeti.Probability.Moments.SubGaussian.Gaussian.Real

/-!
# Proper complex Gaussian variables are sub-Gaussian

A complex random variable with the standard proper complex Gaussian law, whose real and imaginary
parts are independent centred Gaussians of variance `1 / 2`, is a sub-Gaussian vector of the real
inner product space `ℂ` (`TauCeti.IsSubgaussianVector`) with variance proxy `1 / 2`: its projection
`re (star u * Z)` in the direction `u` is a centred Gaussian of variance `‖u‖² / 2`.

## Main results

* `ProbabilityTheory.HasLaw.isSubgaussianVector_properComplexGaussianScalar`

The real case is `ProbabilityTheory.HasLaw.hasSubgaussianMGF`, in
`TauCeti.Probability.Moments.SubGaussian.Gaussian.Real`.

## References

* R. Vershynin, *High-Dimensional Probability* (2018), §3.4.
-/

public section

open MeasureTheory TauCeti TauCeti.Probability
open scoped NNReal

namespace ProbabilityTheory

/-- A standard proper complex Gaussian variable is a sub-Gaussian vector of `ℂ` with variance proxy
`1 / 2`, the variance of its projection in every unit direction. -/
theorem HasLaw.isSubgaussianVector_properComplexGaussianScalar {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ℂ} (hZ : HasLaw Z properComplexGaussianScalar μ) :
    IsSubgaussianVector Z (1 / 2) μ := by
  refine isSubgaussianVector_iff_hasSubgaussianMGF_re_star_mul.2 fun u ↦ ?_
  have hu : HasLaw (fun z : ℂ ↦ (star u * z).re) (gaussianReal 0 (‖star u‖ ^ 2 / 2).toNNReal)
      properComplexGaussianScalar :=
    ⟨by fun_prop, map_re_mul_properComplexGaussianScalar (star u)⟩
  refine (hu.comp hZ).hasSubgaussianMGF.mono (le_of_eq (NNReal.eq ?_))
  rw [Real.coe_toNNReal _ (by positivity), norm_star]
  push_cast
  ring

end ProbabilityTheory
