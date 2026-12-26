/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Smooth parametric integrals with dominated derivatives

Let `f : Z → E → F` be a family of `C^N` functions, `N ≤ ∞`, indexed by a measure space `(Z, μ)`,
such that every derivative `D^n (f z) x` of order `n ≤ N` is measurable in `z` and bounded,
uniformly in `x`, by an integrable function of `z`. Then the integrals `x ↦ ∫ z, D^n (f z) x ∂μ`
of the derivatives form a Taylor series up to order `N` of `x ↦ ∫ z, f z x ∂μ`
(`TauCeti.hasFTaylorSeriesUpTo_integral_of_dominated`): the integral is `C^N`, and its derivatives
are the integrals of the derivatives. This is differentiation under the integral sign (Mathlib's
`hasFDerivAt_integral_of_dominated_of_fderiv_le`) at every order up to `N`.

## Main results

* `TauCeti.hasFTaylorSeriesUpTo_integral_of_dominated`: the integrated derivatives of a dominated
  family of `C^N` functions are a Taylor series up to order `N` of its integral.

## References

* The form for interval integrals over `ℝ` is `TauCeti.contDiff_intervalIntegral`, and the form for
  a compact parameter space with jointly continuous derivatives is
  `TauCeti.hasFTaylorSeriesUpToOn_integral_of_continuous_jets`, both in
  `TauCeti.Analysis.Calculus.ParametricIntegral.Basic`.
-/

public section

open MeasureTheory

namespace TauCeti

variable {Z E F : Type*} [MeasurableSpace Z] {μ : Measure Z} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Smooth parametric integrals.** Let `N ≤ ∞` and let `f z` be `C^N` for almost every `z`, with
every derivative `D^n (f z) x` of order `n ≤ N` measurable in `z` and bounded, uniformly in `x`, by
an integrable function `b n` of `z`. Then the integrals `x ↦ ∫ z, D^n (f z) x ∂μ` of the derivatives
form a Taylor series of `x ↦ ∫ z, f z x ∂μ` up to order `N`. -/
theorem hasFTaylorSeriesUpTo_integral_of_dominated {N : ℕ∞} {f : Z → E → F}
    (hf : ∀ᵐ z ∂μ, ContDiff ℝ N (f z))
    (hmeas : ∀ n : ℕ, n ≤ N → ∀ x, AEStronglyMeasurable (fun z ↦ iteratedFDeriv ℝ n (f z) x) μ)
    {b : ℕ → Z → ℝ} (hb : ∀ n : ℕ, n ≤ N → Integrable (b n) μ)
    (hfb : ∀ n : ℕ, n ≤ N → ∀ᵐ z ∂μ, ∀ x, ‖iteratedFDeriv ℝ n (f z) x‖ ≤ b n z) :
    HasFTaylorSeriesUpTo N (fun x ↦ ∫ z, f z x ∂μ)
      (fun x n ↦ ∫ z, iteratedFDeriv ℝ n (f z) x ∂μ) := by
  have hint (n : ℕ) (hn : n ≤ N) (x : E) : Integrable (fun z ↦ iteratedFDeriv ℝ n (f z) x) μ :=
    (hb n hn).mono' (hmeas n hn x) ((hfb n hn).mono fun z h ↦ h x)
  -- Currying in the first variable is a linear isometry, so it commutes with the integral.
  let C (m : ℕ) := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) ↦ E)
    F).toContinuousLinearEquiv
  have hC (m : ℕ) (g : E [×m + 1]→L[ℝ] F) : C m g = g.curryLeft := by
    ext v w
    simp only [C, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      continuousMultilinearCurryLeftEquiv_apply, ContinuousMultilinearMap.curryLeft_apply]
  refine ⟨fun x ↦ ?_, fun m hm x ↦ ?_, fun m hm ↦ ?_⟩
  · rw [ContinuousMultilinearMap.curry0_apply,
      ContinuousMultilinearMap.integral_apply (hint 0 (by simp) x)]
    simp only [iteratedFDeriv_zero_apply]
  · -- Differentiate `D^m (f z)` under the integral sign, with the bound `b (m + 1)`.
    have hm' : (m : ℕ∞) < N := by exact_mod_cast hm
    have hm₁ : ((m + 1 : ℕ) : ℕ∞) ≤ N := by exact_mod_cast Order.add_one_le_of_lt hm'
    have hD := hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ) (μ := μ) (x₀ := x)
      (F := fun y z ↦ iteratedFDeriv ℝ m (f z) y)
      (F' := fun y z ↦ C m (iteratedFDeriv ℝ (m + 1) (f z) y)) Filter.univ_mem
      (.of_forall (hmeas m hm'.le)) (hint m hm'.le x) ((C m).continuous.comp_aestronglyMeasurable
        (hmeas (m + 1) hm₁ x)) ((hfb (m + 1) hm₁).mono fun z h y _ ↦ by
          rw [hC, ContinuousMultilinearMap.curryLeft_norm]
          exact h y)
      (hb (m + 1) hm₁) (hf.mono fun z hz y _ ↦ by
        rw [hC]
        exact (hz.differentiable_iteratedFDeriv hm y).hasFDerivAt)
    rwa [ContinuousLinearEquiv.integral_comp_comm, hC] at hD
  · have hm' : (m : ℕ∞) ≤ N := by exact_mod_cast hm
    exact continuous_of_dominated (hmeas m hm') (fun x ↦ (hfb m hm').mono fun z h ↦ h x) (hb m hm')
      (hf.mono fun z hz ↦ hz.continuous_iteratedFDeriv hm)

end TauCeti
