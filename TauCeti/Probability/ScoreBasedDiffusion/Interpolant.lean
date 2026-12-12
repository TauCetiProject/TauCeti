/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.FlowMatching.Interpolant
public import TauCeti.Probability.Distributions.Gaussian.Conditional.BayesUpdate

import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# The law of an interpolant with a Gaussian source

Let `Z` be a standard Gaussian vector independent of a data point `X` with law `μ₁`.
The interpolant `α t • X + β t • Z` has law `μ₁.bind (gaussianKernel (α t) (β t ^ 2))`.
This identifies a path built from a coupling with the Gaussian observation kernels used to
define smoothed densities and denoisers. The noise coefficient may have either sign or vanish;
the variance is its square. No moment or schedule regularity assumption is needed.

The identification uses `MeasureTheory.Measure.map_uncurry_prod_eq_bind_map` for mixtures and
`TauCeti.Probability.map_add_smul_multivariateGaussian` for the affine Gaussian image.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The law of the scheduled interpolant of independent standard Gaussian source and data
points is the mixture of Gaussian observation kernels. The data measure need only be s-finite,
and the noise coefficient can have either sign or be zero. -/
theorem map_interpolant_eq_bind (μ₁ : Measure (EuclideanSpace ℝ ι)) [SFinite μ₁]
    (α β : ℝ → ℝ) (t : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod μ₁).map (interpolant α β t) =
      μ₁.bind (gaussianKernel (α t) (β t ^ 2)) := by
  have hswap : interpolant (E := EuclideanSpace ℝ ι) α β t =
      (fun z ↦ α t • z.1 + β t • z.2) ∘ Prod.swap := by
    funext z
    exact interpolant_def α β t z
  rw [hswap, ← Measure.map_map (by fun_prop) measurable_swap, Measure.prod_swap]
  have hmix := Measure.map_uncurry_prod_eq_bind_map μ₁ (stdGaussian (EuclideanSpace ℝ ι))
    (f := fun x z ↦ α t • x + β t • z) (by fun_prop)
  simp only [Function.uncurry_def] at hmix
  rw [hmix]
  congr 1
  funext x
  rw [← multivariateGaussian_zero_one, map_add_smul_multivariateGaussian _ Matrix.PosSemidef.one,
    smul_zero, add_zero, gaussianKernel_apply]

/-- For a single data point the interpolant is Gaussian with the scheduled mean and variance. -/
@[simp]
theorem map_interpolant_dirac (x : EuclideanSpace ℝ ι) (α β : ℝ → ℝ) (t : ℝ) :
    ((stdGaussian (EuclideanSpace ℝ ι)).prod (Measure.dirac x)).map (interpolant α β t) =
      multivariateGaussian (α t • x) (β t ^ 2 • 1) := by
  rw [map_interpolant_eq_bind, Measure.dirac_bind (by fun_prop), gaussianKernel_apply]

end TauCeti.Probability
