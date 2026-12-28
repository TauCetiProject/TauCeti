/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Steinhaus.Projection
public import TauCeti.Probability.RandomSums.Symmetry
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.RandomSums.CoefficientLaw

/-!
# Mean absolute projections of circular random variables

For an integrable complex random variable whose law is invariant under every rotation,
the mean of `|Re (a Z)|` is `(2 / π) * ‖a‖ * E ‖Z‖`. Thus every unit direction has the
same mean absolute projection. This identifies the angular mean in the sign-cube tests
for optimal comparison constants between circular coefficients and real signs.

The identity allows an atom at zero and arbitrary radial distributions. It holds for
s-finite measures, without probability normalization.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §6.1, pp. 12–14.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Real

namespace TauCeti

/-- Every absolute real projection of an integrable rotation-invariant complex variable
has mean `(2 / π) * ‖a‖` times its mean modulus. No independence or probability normalization
is needed, and both zero multipliers and an atom at zero are allowed. -/
theorem SymmetricLaw.integral_abs_re_mul {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [SFinite P] {Z : Ω → ℂ} (hsym : SymmetricLaw ℂ Z P)
    (hZ : Integrable Z P) (a : ℂ) :
    ∫ ω, |(a * Z ω).re| ∂P = (2 / π) * ‖a‖ * ∫ ω, ‖Z ω‖ ∂P := by
  have hphase : Integrable (id : ℂ → ℂ) Probability.phaseLaw :=
    memLp_one_iff_integrable.mp (Measure.isUnitLaw_phaseLaw.memLp_id 1)
  have hint := ((hphase.const_mul a).mul_prod hZ).re.abs
  have hrot (z : ℂ) (hz : ‖z‖ = 1) :
      ∫ ω, |((a * z) * Z ω).re| ∂P = ∫ ω, |(a * Z ω).re| ∂P := by
    simpa only [Function.comp_def, smul_eq_mul, mul_assoc] using
      (((symmetricLaw_iff.mp hsym) z hz).comp
        (by fun_prop : Measurable fun w : ℂ ↦ |(a * w).re|)).integral_eq
  calc
    _ = ∫ z : ℂ, ∫ ω, |((a * z) * Z ω).re| ∂P ∂Probability.phaseLaw := by
      symm
      rw [integral_congr_ae (Probability.ae_norm_eq_one_phaseLaw.mono hrot)]
      simp
    _ = ∫ ω, ∫ z : ℂ, |((a * z) * Z ω).re| ∂Probability.phaseLaw ∂P :=
      integral_integral_swap hint
    _ = ∫ ω, (2 / π) * ‖a‖ * ‖Z ω‖ ∂P := by
      apply integral_congr_ae
      exact .of_forall fun ω ↦ by
        dsimp only
        calc
          _ = ∫ z : ℂ, |((a * Z ω) * z).re| ∂Probability.phaseLaw := by
            apply integral_congr_ae
            exact .of_forall fun z ↦ congrArg (fun w : ℂ ↦ |w.re|) (mul_right_comm a z _)
          _ = _ := by rw [Probability.integral_abs_re_mul_phaseLaw, norm_mul, mul_assoc]
    _ = _ := integral_const_mul _ _

end TauCeti
