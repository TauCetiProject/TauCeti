/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.GaussianSum.Comparison
public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.MeasureTheory.Integral.Bochner.SimpleFunc
import TauCeti.Analysis.Normed.Module.TypeCotype.Length
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Gaussian type bounds from simple-function covariance

`MeasureTheory.SimpleFunc.ofReal_gaussianSecondMoment_le_tau_mul_eLpNorm` bounds the Gaussian
second moment of a finite family by the optimal Gaussian type-two constant times the `L²` norm
of a square-integrable simple function whose scalar covariance dominates the family's.
The measure is arbitrary, and the vector space need not be complete.

The values of the simple function, weighted by square roots of their fibre masses, have the
same scalar covariance and squared norm integral. Gaussian covariance comparison and the finite
Gaussian type test give the bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 69–71.
-/

public noncomputable section

open MeasureTheory ProbabilityTheory TauCeti
open scoped ENNReal NNReal

namespace MeasureTheory.SimpleFunc

variable {Ω κ E : Type*} [MeasurableSpace Ω] [Fintype κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω}

/-- **Gaussian type for simple functions.** If the scalar covariance of a finite family `z`
is dominated by that of a square-integrable simple function `G`, then the Gaussian second
moment of `z` is at most the optimal Gaussian type-two constant times the `L²` norm of `G`. -/
theorem ofReal_gaussianSecondMoment_le_tau_mul_eLpNorm
    (G : SimpleFunc Ω E) (hG : MemLp G 2 μ) (z : κ → E)
    (h : ∀ φ : StrongDual ℝ E, ∑ k, |φ (z k)| ^ 2 ≤ ∫ ω, |φ (G ω)| ^ 2 ∂μ) :
    ENNReal.ofReal (gaussianSecondMoment z) ≤
      TypeCotype.tau E (gaussianReal 0 1) 2 2 * eLpNorm G 2 μ := by
  let y : G.range → E := fun c ↦ √(μ.real (G ⁻¹' {(c : E)})) • (c : E)
  have hzy : gaussianSecondMoment z ≤ gaussianSecondMoment y :=
    gaussianSecondMoment_le_of_weakTwo_le z y fun φ ↦ (h φ).trans_eq <| by
      simpa only [Real.norm_eq_abs] using G.integral_norm_sq_comp_eq_sum hG φ
  have hnorm : ENNReal.ofReal ‖WithLp.toLp 2 y‖ = eLpNorm G 2 μ := by
    rw [hG.eLpNorm_two_eq_ofReal_sqrt_integral, PiLp.norm_eq_of_L2]
    simpa using congrArg (fun t ↦ ENNReal.ofReal √t)
      (G.integral_norm_sq_comp_eq_sum hG (ContinuousLinearMap.id ℝ E)).symm
  have hy := TypeCotype.typeAt_card_le_iff.mp
    (TypeCotype.typeAt_le_tau (E := E) (ν := gaussianReal 0 1) (p := 2) (s := 2)
      (Fintype.card G.range)) y
  rw [Measure.lawNorm_gaussianReal_two, hnorm] at hy
  exact (ENNReal.ofReal_le_ofReal hzy).trans hy

end MeasureTheory.SimpleFunc
