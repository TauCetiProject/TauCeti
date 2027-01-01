/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.ProcessFormula

/-!
# Itô's formula for Brownian motion

For a `C²` function `f : ℝ → ℝ` and a pre-Brownian motion `W` relative to a filtration with
almost surely continuous paths, every Itô integral `I` of `f' (W)` against `W` satisfies, almost
surely and simultaneously for all times `t`,

`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`

(`TauCeti.Probability.IsItoIntegral.ito_formula`). If `f' (W)` is predictable, such an integral
exists, is strongly progressive and is a local martingale on the raw filtration
(`TauCeti.Probability.IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula`). No growth
bound or moment assumption on `f` or its derivatives, and no usual conditions on the filtration,
are needed. For `f x = x²` this reads `W t ^ 2 = 2 ∫_0^t W dW + t`.

This is the case `X = W` of Itô's formula for an Itô process
(`TauCeti.Probability.IsItoIntegral.ito_formula_of_eq_add_integral`), for a function which does not
depend on the time.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

noncomputable section

open MeasureTheory Filter Set ProbabilityTheory
open Finset hiding Iic mem_Iic
open scoped ENNReal NNReal Topology

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W I : ℝ≥0 → Ω → ℝ} {f : ℝ → ℝ}

namespace IsItoIntegral

/-- **Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion relative to the
filtration with almost surely continuous paths and let `f` be `C²`. Every Itô integral `I` of
`f' (W)` against `W` satisfies, outside one null set and simultaneously for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. No growth or moment condition on `f` is
needed. -/
theorem ito_formula (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hf : ContDiff ℝ 2 f)
    (hI : IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I) :
    ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
      1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have h := (IsItoIntegral.one hcont hW.eval_zero_ae_eq_zero).ito_formula_of_eq_add_integral hW
    (f := fun _ ↦ f) (β := 0) hW.adapted.stronglyAdapted
    (.of_forall fun _ _ ↦ integrable_zero _ _ _) (by
      filter_upwards [hW.eval_zero_ae_eq_zero] with ω h0 t
      simp [h0]) ((hf.of_le one_le_two).comp contDiff_snd) (fun _ ↦ hf)
    ((hf.continuous_iteratedDeriv 2 le_rfl).comp continuous_snd) (fun _ ↦ .rfl)
    (by simpa only [mul_one] using hI)
  filter_upwards [h, hW.eval_zero_ae_eq_zero] with ω hω h0 t
  have ht := hω t
  simp only [h0, Pi.zero_apply, deriv_const, zero_mul, add_zero, zero_add, one_pow, mul_one,
    integral_const_mul] at ht
  rw [ht]
  ring

end IsItoIntegral

/-- **Existence form of Itô's formula for Brownian motion.** Let `W` be a pre-Brownian motion
relative to the filtration with almost surely continuous paths, and let `f` be `C²` with
`f' (W)` predictable. Then `f' (W)` has a strongly progressive Itô integral `I` against `W`
which is a local martingale on the raw filtration, and outside one null set, for all times `t`,
`f (W t) = f 0 + I t + 1/2 ∫_(0,t] f'' (W s) ds`. -/
theorem IsFilteredPreBrownianReal.exists_isItoIntegral_ito_formula
    (hW : IsFilteredPreBrownianReal ℱ W P) (hcont : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hf : ContDiff ℝ 2 f) (hpred : IsStronglyPredictable ℱ fun s ω ↦ deriv f (W s ω)) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W (fun s ω ↦ deriv f (W s ω)) I ∧
      IsStronglyProgressive ℱ I ∧ Locally (fun X ↦ Martingale X ℱ P) ℱ I P ∧
      ∀ᵐ ω ∂P, ∀ t, f (W t ω) = f 0 + I t ω +
        1 / 2 * ∫ s, iteratedDeriv 2 f (W s ω) ∂timeMeasure t := by
  have hloc : LocallyBrownianIntegrable ℱ P fun s ω ↦ deriv f (W s ω) :=
    ⟨hpred, hcont.mono fun ω hω T ↦ by
      simpa only [← NNReal.coe_zero, Measure.comap_coe_nnreal_restrict_Ioc, timeMeasure_def] using
        Continuous.memLp_timeMeasure (f := fun t ↦ deriv f (W t ω))
          ((hf.continuous_deriv one_le_two).comp hω) 2 T⟩
  obtain ⟨I, hI, hprog, hmart⟩ := hloc.exists_isItoIntegral hW
  exact ⟨I, hI, hprog, hmart, hI.ito_formula hW hcont hf⟩

end TauCeti.Probability
