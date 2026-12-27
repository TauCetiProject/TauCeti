/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.BrownianMotion.Geometric.Basic
public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Probability.BrownianMotion.Geometric.RandomInitial
import TauCeti.Probability.BrownianMotion.Integral.Ito.Formula
import TauCeti.Probability.BrownianMotion.Integral.Ito.ProductRule
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.SDE.StrongSolution.Uniqueness

/-!
# The stochastic differential equation of geometric Brownian motion

Let `W` be a pre-Brownian motion relative to the filtration `ℱ` with almost surely continuous
paths, let `μ` and `σ` be real numbers and let `ξ` be measurable at time zero. The strong solution
of `dX = μ X dt + σ X dW` with initial value `ξ` is the geometric Brownian motion

`X t = ξ exp ((μ - σ² / 2) t + σ W t)`.

The initial value needs no moments and may change sign, and `σ = 0` is allowed. The other results
are stated for every strong solution: it is given by this formula, it stays positive if it starts
positive, and `E |X t| ^ q = E |ξ| ^ q exp ((q μ + q (q - 1) σ² / 2) t)` for real `q`.

For existence, Itô's formula gives `exp (σ W t) = 1 + I t + σ² / 2 ∫₀ᵗ exp (σ W s) ds` with an Itô
integral `I` of `σ exp (σ W)`. The product rule for `I` and `exp ((μ - σ² / 2) t)` and the
initial multiplier `ξ` then give an Itô integral of `σ X`, and ordinary calculus along each path
gives the equation. Uniqueness is the general theorem for Lipschitz coefficients.

## Main results

* `TauCeti.Probability.IsFilteredPreBrownianReal.isStrongSolution_geometricBrownianMotion`: if `W`
  is progressive, geometric Brownian motion is a strong solution.
* `TauCeti.Probability.IsStrongSolution.eq_geometricBrownianMotion`: almost surely, every strong
  solution is given by the formula at all times.
* `TauCeti.Probability.IsStrongSolution.pos_geometricBrownianMotion`: almost surely, a strong
  solution with positive initial value is positive at all times.
* `TauCeti.Probability.IsStrongSolution.integral_abs_rpow_geometricBrownianMotion`: the absolute
  moments of a strong solution.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, §5.6.C.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {μ σ : ℝ} {ξ : Ω → ℝ}

/-- The equation along a path: if `y = exp (σ w)` satisfies `y t = 1 + i t + σ² / 2 ∫₀ᵗ y`, then
`x exp (c t) y t` with `c = μ - σ² / 2` satisfies the integral equation whose noise term is
`x (exp (c t) i t - ∫₀ᵗ c exp (c s) i s ds)`. -/
private theorem eq_add_integral_add {w i : ℝ≥0 → ℝ} (hw : Continuous w)
    (h : ∀ t : ℝ≥0, exp (σ * w t) = 1 + i t +
      1 / 2 * ∫ s, σ ^ 2 * exp (σ * w s) ∂timeMeasure t) (x : ℝ) (t : ℝ≥0) :
    x * exp ((μ - σ ^ 2 / 2) * t + σ * w t) =
      x + (∫ s : ℝ≥0, μ * (x * exp ((μ - σ ^ 2 / 2) * s + σ * w s)) ∂timeMeasure t) +
        x * (exp ((μ - σ ^ 2 / 2) * t) * i t -
          ∫ s : ℝ≥0, (μ - σ ^ 2 / 2) * exp ((μ - σ ^ 2 / 2) * s) * i s ∂timeMeasure t) := by
  set c := μ - σ ^ 2 / 2 with hc
  set y : ℝ → ℝ := fun u ↦ exp (σ * w u.toNNReal) with hy
  have hyc : Continuous y := by fun_prop
  set A : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, y u with hA
  have hAd (r : ℝ) : HasDerivAt A (y r) r :=
    intervalIntegral.integral_hasDerivAt_right (hyc.intervalIntegrable _ _)
      (hyc.stronglyMeasurableAtFilter _ _) hyc.continuousAt
  have hAc : Continuous A := continuous_iff_continuousAt.2 fun r ↦ (hAd r).continuousAt
  have hi (t : ℝ≥0) : i t = y t - 1 - σ ^ 2 / 2 * A t := by
    have ht := h t
    rw [integral_const_mul, integral_timeMeasure] at ht
    simp only [hy, hA, toNNReal_coe]
    linarith
  -- Both time integrals are integrals over `[0, t]` of continuous functions of real time.
  have h1 : ∫ s : ℝ≥0, μ * (x * exp (c * s + σ * w s)) ∂timeMeasure t =
      x * ∫ u in (0 : ℝ)..t, μ * (exp (c * u) * y u) := by
    rw [← integral_coe_timeMeasure, ← integral_const_mul]
    congr 1 with s
    simp only [hy, exp_add, toNNReal_coe]
    ring
  have h2 : ∫ s : ℝ≥0, c * exp (c * s) * i s ∂timeMeasure t =
      ∫ u in (0 : ℝ)..t, c * exp (c * u) * (y u - 1 - σ ^ 2 / 2 * A u) := by
    simp only [← integral_coe_timeMeasure, hi]
  -- Their difference is an integral of the derivative of `exp (c r) (1 + σ² / 2 ∫₀ʳ y)`.
  have h3 : (∫ u in (0 : ℝ)..t, μ * (exp (c * u) * y u)) -
      ∫ u in (0 : ℝ)..t, c * exp (c * u) * (y u - 1 - σ ^ 2 / 2 * A u) =
      exp (c * t) * (1 + σ ^ 2 / 2 * A t) - 1 := by
    rw [← intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ exp (c * r) * (1 + σ ^ 2 / 2 * A r)) (fun r _ ↦ ?_)
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
    · simp [hA]
    · convert ((hasDerivAt_id' r).const_mul c).exp.mul
        (((hAd r).const_mul (σ ^ 2 / 2)).const_add 1) using 1
      rw [hc]
      ring
  have h4 : exp (c * t + σ * w t) = exp (c * t) * y t := by
    simp only [hy, toNNReal_coe, exp_add]
  rw [h1, h2, hi t, h4]
  linear_combination -x * h3

/-- The exponential `exp (c t)` is its value at zero plus the integral of its derivative. -/
private theorem exp_mul_eq_add_integral (c : ℝ) (t : ℝ≥0) :
    exp (c * t) = exp (c * (0 : ℝ≥0)) + ∫ s : ℝ≥0, c * exp (c * s) ∂timeMeasure t := by
  rw [integral_const_mul, integral_coe_timeMeasure t fun u ↦ exp (c * u),
    intervalIntegral.mul_integral_comp_mul_left, integral_exp]
  simp

/-- For a predictable `V` with almost surely continuous paths, there is an Itô integral `J` of
`σ ξ exp ((μ - σ² / 2) t + σ V t)` with which geometric Brownian motion satisfies the integral
equation. -/
private theorem exists_isItoIntegral_geometricBrownianMotion {V : ℝ≥0 → Ω → ℝ}
    (hV : IsFilteredPreBrownianReal ℱ V P) (hc : ∀ᵐ ω ∂P, Continuous (V · ω))
    (hVp : IsStronglyPredictable ℱ V) (hξ : StronglyMeasurable[ℱ 0] ξ) (μ σ : ℝ) :
    ∃ J, IsItoIntegral ℱ P V (fun t ω ↦ σ * geometricBrownianMotion (ξ ω) μ σ V t ω) J ∧
      ∀ᵐ ω ∂P, ∀ t, geometricBrownianMotion (ξ ω) μ σ V t ω =
        ξ ω + (∫ s, μ * geometricBrownianMotion (ξ ω) μ σ V s ω ∂timeMeasure t) + J t ω := by
  have : IsProbabilityMeasure P := (hV.hasLaw_eval 0).isProbabilityMeasure
  have hd : deriv (fun x : ℝ ↦ exp (σ * x)) = fun x ↦ σ * exp (σ * x) := by
    simpa using iteratedDeriv_exp_const_mul 1 σ
  obtain ⟨I, hI, -, -, hIto⟩ := hV.exists_isItoIntegral_ito_formula hc
    (f := fun x ↦ exp (σ * x)) (by fun_prop) (by
      rw [hd]
      exact ((by fun_prop : Measurable fun x : ℝ ↦ σ * exp (σ * x)).comp
        hVp.measurable).stronglyMeasurable)
  rw [hd] at hI
  rw [iteratedDeriv_exp_const_mul] at hIto
  have hJ := (hI.mul_sub_integral hV hc (a := fun t _ ↦ exp ((μ - σ ^ 2 / 2) * t))
    (a' := fun s _ ↦ (μ - σ ^ 2 / 2) * exp ((μ - σ ^ 2 / 2) * s))
    ((by fun_prop : Measurable fun t : ℝ≥0 ↦ exp ((μ - σ ^ 2 / 2) * t)).comp
      ℱ.measurable_fst_predictable).stronglyMeasurable
    (.of_forall fun _ T ↦ (Continuous.memLp_timeMeasure (p := 1) (by fun_prop) T).integrable le_rfl)
    (.of_forall fun _ t ↦ exp_mul_eq_add_integral (μ - σ ^ 2 / 2) t)).initial_mul hξ
  have hH : (fun (t : ℝ≥0) ω ↦ ξ ω * (exp ((μ - σ ^ 2 / 2) * t) * (σ * exp (σ * V t ω)))) =
      fun t ω ↦ σ * geometricBrownianMotion (ξ ω) μ σ V t ω := by
    ext t ω
    rw [geometricBrownianMotion_def, exp_add]
    ring
  refine ⟨_, hH ▸ hJ, ?_⟩
  filter_upwards [hc, hIto] with ω hω h t
  simp only [geometricBrownianMotion_def]
  exact eq_add_integral_add hω (by simpa using h) (ξ ω) t

/-- **Geometric Brownian motion solves its stochastic differential equation.** Let `W` be a
progressive pre-Brownian motion relative to the filtration with almost surely continuous paths. For
an `ℱ 0`-measurable `ξ`, the process `ξ exp ((μ - σ² / 2) t + σ W t)` is a strong solution of
`dX = μ X dt + σ X dW` with initial value `ξ`. -/
theorem IsFilteredPreBrownianReal.isStrongSolution_geometricBrownianMotion
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hprog : IsStronglyProgressive ℱ W) (hξ : StronglyMeasurable[ℱ 0] ξ) (μ σ : ℝ) :
    IsStrongSolution ℱ P W (fun _ x ↦ μ * x) (fun _ x ↦ σ * x) ξ
      fun t ω ↦ geometricBrownianMotion (ξ ω) μ σ W t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨V, hVp, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_indist hc
  obtain ⟨J, hJ, heq⟩ := exists_isItoIntegral_geometricBrownianMotion hV hVB.cont hVp hξ μ σ
  refine
    { measurable_drift := by fun_prop
      measurable_diffusion := by fun_prop
      isStronglyProgressive := ?_
      ae_continuous := ?_
      ae_integrable_drift := ?_
      exists_isItoIntegral :=
        ⟨_, J, hJ.congr_integrator fun s ↦ hVW.ae_eq_eval s, fun T ↦ ?_, ?_⟩ }
  · simp only [geometricBrownianMotion_def]
    have hξp : IsStronglyProgressive ℱ fun (_ : ℝ≥0) ω ↦ ξ ω :=
      StronglyAdapted.isStronglyProgressive_of_continuous (fun _ ↦ hξ.mono (ℱ.mono zero_le))
        fun _ ↦ continuous_const
    exact fun t ↦ (hξp t).mul (continuous_exp.comp_stronglyMeasurable
      ((by fun_prop : Continuous fun s : Iic t ↦ (μ - σ ^ 2 / 2) * ((s : ℝ≥0) : ℝ))
        |>.measurable.comp measurable_fst |>.stronglyMeasurable.add ((hprog t).const_mul σ)))
  · filter_upwards [hc] with ω hω
    simp only [geometricBrownianMotion_def]
    fun_prop
  · filter_upwards [hc] with ω hω T
    simp only [geometricBrownianMotion_def]
    exact (Continuous.memLp_timeMeasure (p := 1) (by fun_prop) T).integrable le_rfl
  · filter_upwards [hVW.uncurry_ae_eq_prod (timeMeasure T)] with p hp
    simp only [Function.uncurry] at hp ⊢
    rw [geometricBrownianMotion_def, geometricBrownianMotion_def, hp]
  · filter_upwards [heq, hVW] with ω h hω
    simpa only [geometricBrownianMotion_def, hω] using h

namespace IsStrongSolution

/-- **The solution formula.** Against a pre-Brownian motion relative to the filtration with almost
surely continuous paths, every strong solution of `dX = μ X dt + σ X dW` with initial value `ξ` is
almost surely equal to `ξ exp ((μ - σ² / 2) t + σ W t)` at all times `t`. -/
theorem eq_geometricBrownianMotion (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ μ * x) (fun _ x ↦ σ * x) ξ X) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = geometricBrownianMotion (ξ ω) μ σ W t ω := by
  -- Compare `X` with the explicit solution for a predictable modification of `W`.
  obtain ⟨V, hVp, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_indist hc
  have hY := hV.isStrongSolution_geometricBrownianMotion hVB.cont hVp.isStronglyProgressive
    (hX.stronglyAdapted 0) μ σ
  have hX' : IsStrongSolution ℱ P V (fun _ x ↦ μ * x) (fun _ x ↦ σ * x) (X 0) X :=
    { hX.congr_initial hX.eval_zero_ae_eq.symm with
      exists_isItoIntegral := by
        obtain ⟨H, I, hI, hH, he⟩ := (hX.congr_initial hX.eval_zero_ae_eq.symm).exists_isItoIntegral
        exact ⟨H, I, hI.congr_integrator fun s ↦ (hVW.ae_eq_eval s).symm, hH, he⟩ }
  have hLip (T : ℝ≥0) : ∃ L : ℝ≥0, ∀ᵐ _ ∂timeMeasure T, ∀ x y : ℝ,
      |μ * x - μ * y| + |σ * x - σ * y| ≤ L * |x - y| :=
    ⟨‖μ‖₊ + ‖σ‖₊, .of_forall fun _ x y ↦ by
      simp only [← mul_sub, abs_mul, NNReal.coe_add, coe_nnNorm, norm_eq_abs, add_mul, le_refl]⟩
  filter_upwards [hX'.indist_of_lipschitz hV hLip hY, hVW, hX.eval_zero_ae_eq] with ω h h1 h2 t
  rw [h, geometricBrownianMotion_def, geometricBrownianMotion_def, h1, h2]

/-- **Positivity.** Almost surely, a strong solution of `dX = μ X dt + σ X dW` whose initial value
is positive is positive at all times. -/
theorem pos_geometricBrownianMotion (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ μ * x) (fun _ x ↦ σ * x) ξ X) :
    ∀ᵐ ω ∂P, 0 < ξ ω → ∀ t, 0 < X t ω := by
  filter_upwards [hX.eq_geometricBrownianMotion hW hc] with ω h hξ t
  exact (h t).symm ▸ geometricBrownianMotion_pos hξ μ σ W t ω

/-- **Absolute moments.** A strong solution of `dX = μ X dt + σ X dW` with initial value `ξ`
satisfies `E |X t| ^ q = E |ξ| ^ q exp ((q μ + q (q - 1) σ² / 2) t)` for every real `q`. If
`|ξ| ^ q` is not integrable, both sides are zero, as Bochner integrals. -/
theorem integral_abs_rpow_geometricBrownianMotion (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ μ * x) (fun _ x ↦ σ * x) ξ X) (q : ℝ) (t : ℝ≥0) :
    ∫ ω, |X t ω| ^ q ∂P =
      (∫ ω, |ξ ω| ^ q ∂P) * exp ((q * μ + q * (q - 1) * σ ^ 2 / 2) * t) := by
  have h0 := hX.eval_zero_ae_eq
  rw [← integral_congr_ae (h0.mono fun ω h ↦ congrArg (|·| ^ q) h),
    ← hW.integral_abs_rpow_geometricBrownianMotion_random_initial
      (hX.stronglyAdapted 0).measurable μ σ t]
  refine integral_congr_ae ?_
  filter_upwards [hX.eq_geometricBrownianMotion hW hc, h0] with ω h h0
  rw [h, h0]

end IsStrongSolution

end TauCeti.Probability
