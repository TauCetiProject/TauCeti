/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Analysis.Normed.Group.Lipschitz
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp
import TauCeti.MeasureTheory.Function.SpecialFunctions.Arsinh
import TauCeti.Probability.BrownianMotion.Predictable
import TauCeti.Probability.BrownianMotion.Geometric.RandomInitial
import TauCeti.Probability.SDE.GeometricBrownianMotion
import TauCeti.Probability.SDE.StrongSolution.Uniqueness

/-!
# A stochastic differential equation solved by the hyperbolic sine

Let `W` be a pre-Brownian motion relative to the filtration `ℱ` with almost surely continuous paths,
and let `ξ` be measurable at time zero. If `W` is progressive, then the strong solution of

`dX = (√(1 + X²) + X / 2) dt + √(1 + X²) dW`, `X 0 = ξ`,

is `X t = sinh (arsinh ξ + t + W t)`. The equation is solved for every such `ξ`. Even if `W` is not
progressive, each strong solution almost surely agrees with this formula at all times. Moments of
`ξ` only matter for the moments of `X t`.

The solution is half the difference of the geometric Brownian motions `exp (arsinh ξ + t + W t)`
and `exp (-arsinh ξ - t - W t)`, and half their sum is `√(1 + X²)`. Existence and the moments follow
from the corresponding results for geometric Brownian motion. Uniqueness is the general theorem
for Lipschitz coefficients.

## Main results

* `TauCeti.Examples.HyperbolicSine.isStrongSolution_sinh`: for progressive `W` the process is
  a strong solution.
* `TauCeti.Examples.HyperbolicSine.eq_sinh_of_isStrongSolution`: each strong solution almost
  surely agrees with the formula at all times.
* `TauCeti.Examples.HyperbolicSine.memLp_sinh`: `X t` has a finite `p`-th moment if `ξ` has one.
* `TauCeti.Examples.HyperbolicSine.integral_sinh`: for integrable `ξ`, the mean of `X t` is
  `exp (t / 2) (cosh t E[ξ] + sinh t E[√(1 + ξ²)])`.

## References

* P. E. Kloeden and E. Platen, *Numerical Solution of Stochastic Differential Equations*,
  Springer, 1992, §4.4, for explicitly solvable equations of this kind.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti.Examples.HyperbolicSine

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {ξ : Ω → ℝ}

/-- The solution is half the difference of two geometric Brownian motions. -/
private theorem sinh_eq_sub (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    sinh (arsinh (ξ ω) + t + W t ω) =
      (geometricBrownianMotion (exp (arsinh (ξ ω))) (3 / 2) 1 W t ω -
        geometricBrownianMotion (exp (-arsinh (ξ ω))) (-1 / 2) (-1) W t ω) / 2 := by
  rw [geometricBrownianMotion_def, geometricBrownianMotion_def, ← exp_add, ← exp_add, sinh_eq]
  ring_nf

/-- The diffusion coefficient along the solution is half the sum of the two geometric Brownian
motions. -/
private theorem sqrt_one_add_sinh_sq_eq_add (W : ℝ≥0 → Ω → ℝ) (ξ : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    √(1 + sinh (arsinh (ξ ω) + t + W t ω) ^ 2) =
      (geometricBrownianMotion (exp (arsinh (ξ ω))) (3 / 2) 1 W t ω +
        geometricBrownianMotion (exp (-arsinh (ξ ω))) (-1 / 2) (-1) W t ω) / 2 := by
  rw [← cosh_arsinh, arsinh_sinh, geometricBrownianMotion_def, geometricBrownianMotion_def,
    ← exp_add, ← exp_add, cosh_eq]
  ring_nf

/-- **The hyperbolic solution.** Let `W` be a progressive pre-Brownian motion relative to the
filtration with almost surely continuous paths. For every `ξ` measurable at time zero, the process
`sinh (arsinh ξ + t + W t)` is a strong solution of `dX = (√(1 + X²) + X / 2) dt + √(1 + X²) dW`
with initial value `ξ`. -/
theorem isStrongSolution_sinh (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω)) (hprog : IsStronglyProgressive ℱ W)
    (hξ : StronglyMeasurable[ℱ 0] ξ) :
    IsStrongSolution ℱ P W (fun _ x ↦ √(1 + x ^ 2) + x / 2) (fun _ x ↦ √(1 + x ^ 2)) ξ
      fun t ω ↦ sinh (arsinh (ξ ω) + t + W t ω) := by
  have hU := hW.isStrongSolution_geometricBrownianMotion hc hprog
    hξ.measurable.arsinh.exp.stronglyMeasurable (3 / 2) 1
  have hV := hW.isStrongSolution_geometricBrownianMotion hc hprog
    hξ.measurable.arsinh.fun_neg.exp.stronglyMeasurable (-1 / 2) (-1)
  obtain ⟨H, I, hI, hH, hIe⟩ := hU.exists_isItoIntegral
  obtain ⟨K, J, hJ, hK, hJe⟩ := hV.exists_isItoIntegral
  refine
    { measurable_drift := by fun_prop
      measurable_diffusion := by fun_prop
      isStronglyProgressive := fun t ↦ ?_
      ae_continuous := hc.mono fun ω hω ↦ by fun_prop
      ae_integrable_drift := hc.mono fun ω hω T ↦
        (Continuous.memLp_timeMeasure (p := 1) (by fun_prop) T).integrable le_rfl
      exists_isItoIntegral := ⟨_, _, (hI.sub hJ).smul (1 / 2), fun T ↦ ?_, ?_⟩ }
  · simpa only [sinh_eq_sub, div_eq_mul_inv, Pi.sub_apply] using
      ((hU.isStronglyProgressive t).sub (hV.isStronglyProgressive t)).mul_const 2⁻¹
  · filter_upwards [hH T, hK T] with p hp hq
    simp only [Function.uncurry] at hp hq ⊢
    rw [sqrt_one_add_sinh_sq_eq_add]
    simp only [Pi.smul_apply, Pi.sub_apply, ← hp, ← hq, smul_eq_mul]
    ring
  · filter_upwards [hIe, hJe, hU.ae_integrable_drift, hV.ae_integrable_drift] with ω h1 h2 h3 h4 t
    have h5 : ∫ s : ℝ≥0, (√(1 + sinh (arsinh (ξ ω) + s + W s ω) ^ 2) +
        sinh (arsinh (ξ ω) + s + W s ω) / 2) ∂timeMeasure t =
        1 / 2 * ((∫ s, 3 / 2 * geometricBrownianMotion (exp (arsinh (ξ ω))) (3 / 2) 1 W s ω
          ∂timeMeasure t) - ∫ s, -1 / 2 * geometricBrownianMotion (exp (-arsinh (ξ ω)))
            (-1 / 2) (-1) W s ω ∂timeMeasure t) := by
      rw [← integral_sub (h3 t) (h4 t), ← integral_const_mul]
      congr 1 with s
      rw [sqrt_one_add_sinh_sq_eq_add, sinh_eq_sub]
      ring
    have h6 : (exp (arsinh (ξ ω)) - exp (-arsinh (ξ ω))) / 2 = ξ ω := by
      rw [← sinh_eq, sinh_arsinh]
    rw [h5, sinh_eq_sub, h1 t, h2 t]
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    linear_combination h6

/-- **Uniqueness of the hyperbolic solution.** Against a pre-Brownian motion relative to the
filtration with almost surely continuous paths, every strong solution of
`dX = (√(1 + X²) + X / 2) dt + √(1 + X²) dW` with initial value `ξ` is almost surely equal to
`sinh (arsinh ξ + t + W t)` at all times `t`. -/
theorem eq_sinh_of_isStrongSolution (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (W · ω))
    (hX : IsStrongSolution ℱ P W (fun _ x ↦ √(1 + x ^ 2) + x / 2) (fun _ x ↦ √(1 + x ^ 2)) ξ X) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = sinh (arsinh (ξ ω) + t + W t ω) := by
  -- The argument is that of `TauCeti.Probability.IsStrongSolution.eq_geometricBrownianMotion`:
  -- compare `X` with the explicit solution for a predictable modification `V` of `W`, started at
  -- `X 0`, which is measurable at time zero.
  obtain ⟨V, hVp, hVB, hV, hVW⟩ := hW.exists_isStronglyPredictable_isBrownianReal_indist hc
  have h0 := hX.eval_zero_ae_eq
  have hY := (isStrongSolution_sinh hV hVB.cont hVp.isStronglyProgressive
    (hX.stronglyAdapted 0)).congr_driver hVW.ae_eq_eval
  have hLip (T : ℝ≥0) : ∃ L : ℝ≥0, ∀ᵐ _ ∂timeMeasure T, ∀ x y : ℝ,
      |√(1 + x ^ 2) + x / 2 - (√(1 + y ^ 2) + y / 2)| + |√(1 + x ^ 2) - √(1 + y ^ 2)| ≤
        L * |x - y| := by
    refine ⟨5 / 2, .of_forall fun _ x y ↦ ?_⟩
    have h1 : |√(1 + x ^ 2) - √(1 + y ^ 2)| ≤ |x - y| := by
      simpa [Real.dist_eq] using lipschitzWith_sqrt_one_add_norm_sq.dist_le_mul x y
    have h2 : |√(1 + x ^ 2) + x / 2 - (√(1 + y ^ 2) + y / 2)| ≤
        |√(1 + x ^ 2) - √(1 + y ^ 2)| + |x - y| / 2 := by
      rw [add_sub_add_comm, ← sub_div]
      exact (abs_add_le _ _).trans_eq (by rw [abs_div, abs_two])
    push_cast
    linarith
  filter_upwards [(hX.congr_initial h0.symm).indist_of_lipschitz hW hLip hY, hVW, h0]
    with ω h h1 h0 t
  rw [h, h0, h1]

/-- **Moments of the hyperbolic solution.** Let `W` be a pre-Brownian motion relative to the
filtration, and let `ξ` be measurable at time zero. If `ξ` has a finite `p`-th moment, `p < ∞`, then
so has `sinh (arsinh ξ + t + W t)` for every `t`. -/
theorem memLp_sinh (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ 0] ξ)
    {p : ℝ≥0∞} (hp : p ≠ ∞) (hξp : MemLp ξ p P) (t : ℝ≥0) :
    MemLp (fun ω ↦ sinh (arsinh (ξ ω) + t + W t ω)) p P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have h1 := hW.memLp_geometricBrownianMotion_random_initial hξ.measurable.arsinh.exp hp
    hξp.exp_arsinh (3 / 2) 1 t
  have h2 := hW.memLp_geometricBrownianMotion_random_initial hξ.measurable.arsinh.fun_neg.exp hp
    hξp.exp_neg_arsinh (-1 / 2) (-1) t
  simpa only [sinh_eq_sub, div_eq_mul_inv, Pi.sub_apply] using (h1.sub h2).mul_const 2⁻¹

/-- **The mean of the hyperbolic solution.** Let `W` be a pre-Brownian motion relative to the
filtration, and let `ξ` be measurable at time zero. For integrable `ξ`, the mean of
`sinh (arsinh ξ + t + W t)` is `exp (t / 2) (cosh t E[ξ] + sinh t E[√(1 + ξ²)])`. -/
theorem integral_sinh (hW : IsFilteredPreBrownianReal ℱ W P) (hξ : StronglyMeasurable[ℱ 0] ξ)
    (hξi : Integrable ξ P) (t : ℝ≥0) :
    ∫ ω, sinh (arsinh (ξ ω) + t + W t ω) ∂P =
      exp (t / 2) * (cosh t * ∫ ω, ξ ω ∂P + sinh t * ∫ ω, √(1 + ξ ω ^ 2) ∂P) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hξp := memLp_one_iff_integrable.2 hξi
  have hξ₁ := hξ.measurable.arsinh.exp
  have hξ₂ := hξ.measurable.arsinh.fun_neg.exp
  have hU := memLp_one_iff_integrable.1 (hW.memLp_geometricBrownianMotion_random_initial hξ₁
    ENNReal.one_ne_top hξp.exp_arsinh (3 / 2) 1 t)
  have hV := memLp_one_iff_integrable.1 (hW.memLp_geometricBrownianMotion_random_initial hξ₂
    ENNReal.one_ne_top hξp.exp_neg_arsinh (-1 / 2) (-1) t)
  have hi (μ σ : ℝ) {η : Ω → ℝ} (hη : Measurable[ℱ 0] η) (h0 : ∀ ω, 0 < η ω) :
      ∫ ω, geometricBrownianMotion (η ω) μ σ W t ω ∂P = (∫ ω, η ω ∂P) * exp (μ * t) := by
    simpa [abs_of_pos, h0, geometricBrownianMotion_pos] using
      hW.integral_abs_rpow_geometricBrownianMotion_random_initial hη (q := 1) μ σ t
  have hr : Integrable (fun ω ↦ √(1 + ξ ω ^ 2)) P := by
    simpa using
      (lipschitzWith_sqrt_one_add_norm_sq.comp_memLp_of_isFiniteMeasure hξp).integrable le_rfl
  have h₁ : ∫ ω, exp (arsinh (ξ ω)) ∂P = ∫ ω, ξ ω ∂P + ∫ ω, √(1 + ξ ω ^ 2) ∂P := by
    simp only [exp_arsinh, integral_add hξi hr]
  have h₂ : ∫ ω, exp (-arsinh (ξ ω)) ∂P = -∫ ω, ξ ω ∂P + ∫ ω, √(1 + ξ ω ^ 2) ∂P := by
    simp only [← arsinh_neg, exp_arsinh, neg_sq]
    rw [← integral_neg]
    exact integral_add hξi.neg hr
  have he₁ : (3 / 2 : ℝ) * t = t / 2 + t := by ring
  have he₂ : (-1 / 2 : ℝ) * t = t / 2 + -t := by ring
  simp only [sinh_eq_sub]
  rw [integral_div, integral_sub hU hV]
  simp only [hi _ _ hξ₁ fun _ ↦ exp_pos _, hi _ _ hξ₂ fun _ ↦ exp_pos _, h₁, h₂, he₁, he₂,
    exp_add, cosh_eq, sinh_eq]
  ring

end TauCeti.Examples.HyperbolicSine
