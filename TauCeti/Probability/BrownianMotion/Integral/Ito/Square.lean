/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Integral.Ito.Basic
import TauCeti.Probability.BrownianMotion.Integral.Ito.Formula
import TauCeti.Probability.BrownianMotion.Predictable

/-!
# The Itô integral of Brownian motion against itself

For a pre-Brownian motion `W` relative to a filtration with almost surely continuous paths,
`∫_(0,t] W dW = (W t ^ 2 - t) / 2` almost surely, simultaneously for all times `t`.

The integrand of an Itô integral is predictable, whereas `W` itself is only adapted with almost
surely continuous paths. The statement is therefore made for every predictable process `H` that
agrees with `W` almost everywhere on each `(0, T] × Ω`.

## Main results

* `TauCeti.Probability.IsFilteredPreBrownianReal.isItoIntegral_iff_indist_sq_sub`: the Itô
  integrals of such an `H` against `W` are the processes indistinguishable from
  `(W t ^ 2 - t) / 2`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §3.3.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TauCeti.Probability.IsFilteredPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I : ℝ≥0 → Ω → ℝ}

/-- **The Itô integral of Brownian motion against itself.** Let `W` be a pre-Brownian motion
relative to the filtration with almost surely continuous paths, and let `H` be a predictable
process that agrees with `W` almost everywhere on each `(0, T] × Ω`. Then `I` is an Itô integral
of `H` against `W` if and only if, outside one null set, `I t = (W t ^ 2 - t) / 2` for all `t`. -/
theorem isItoIntegral_iff_indist_sq_sub (hW : IsFilteredPreBrownianReal ℱ W P)
    (hcont : ∀ᵐ ω ∂P, Continuous (W · ω)) (hH : IsStronglyPredictable ℱ H)
    (hHW : ∀ T : ℝ≥0, Function.uncurry H =ᵐ[(timeMeasure T).prod P] Function.uncurry W) :
    IsItoIntegral ℱ P W H I ↔ I ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - t) / 2 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- Itô's formula for `x ^ 2 / 2` and a predictable version `V` of `W`
  obtain ⟨V, hVp, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_indist hcont
  let f : ℝ → ℝ := fun x ↦ x ^ 2 / 2
  have hf : ContDiff ℝ 2 f := by fun_prop
  have hf' : deriv f = id := by
    ext x
    simp [f]
  have hf'' : iteratedDeriv 2 f = fun _ ↦ 1 := by
    ext x
    rw [iteratedDeriv_succ, iteratedDeriv_one, hf', deriv_id]
  obtain ⟨I₀, hI₀, -, -, hform⟩ := hV.exists_isItoIntegral_ito_formula hVB.cont hf
    (by simpa only [hf', id_eq] using hVp)
  simp only [hf', id_eq] at hI₀
  have hI₀H : IsItoIntegral ℱ P W H I₀ := by
    refine (hI₀.congr_integrator hVW.ae_eq_eval).congr_integrand hH fun T ↦ ?_
    filter_upwards [hHW T, (Measure.quasiMeasurePreserving_snd (μ := timeMeasure T)).ae hVW]
      with p hp hVp
    exact (hVp p.1).trans hp.symm
  have hval : I₀ ≡ᵐ[P] fun t ω ↦ (W t ω ^ 2 - t) / 2 := by
    filter_upwards [hform, hVW] with ω hω hVω t
    have h := hω t
    simp only [f, hf'', hVω t, integral_const, smul_eq_mul, mul_one, Measure.real,
      timeMeasure_univ, ENNReal.coe_toReal] at h
    linarith
  rw [isItoIntegral_iff_indist hW hI₀H]
  exact ⟨fun h ↦ h.symm.trans hval, fun h ↦ hval.trans h.symm⟩

end TauCeti.Probability.IsFilteredPreBrownianReal
