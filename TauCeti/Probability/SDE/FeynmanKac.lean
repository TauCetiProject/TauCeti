/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Probability.BrownianMotion.Integral.Continuous
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.ProductRule
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Process.Indistinguishable
import TauCeti.Probability.Process.Predictable.Basic
import TauCeti.Probability.Process.TimeIntegral
import TauCeti.Probability.Process.TimeMeasure.Primitive
import TauCeti.Probability.SDE.StrongSolution.ItoFormula

/-!
# The Feynman–Kac formula

Let `X` be a strong solution of `dX = b(t, X) dt + σ(t, X) dW` with initial value `ξ`, where `W` is
a pre-Brownian motion relative to the filtration `ℱ`. Let `u t x` be a bounded classical solution of
the backward equation

`∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u = 0`

on `(0, T] × ℝ`. If `q` is jointly measurable, bounded above there and integrable in time along the
paths of `X`, then

`E[exp (∫₀ᵀ q(s, X s) ds) u(T, X T)] = E[u(0, ξ)]`.

For `ξ = x` the right side is `u(0, x)`, so this value is determined by the values of `u` at the
time `T`, for each `x` from which the stochastic differential equation has a strong solution. More
precisely, `t ↦ exp (∫₀ᵗ q(s, X s) ds) u(t, X t)` is a martingale on `[0, T]`.

By Itô's formula and the product rule, this process is `u(0, ξ)` plus an Itô integral, also if `u`
and `q` are unbounded. Under the bounds above the Itô integral is bounded on `[0, T]`, so it is a
martingale there, whatever the size of `σ ∂u/∂x`. In particular the derivatives of `u` may be
unbounded, and the coefficients need not be Lipschitz or of linear growth once the solution `X` is
given. The potential `q` may be unbounded below.

## Main results

* `TauCeti.Probability.IsStrongSolution.exists_exp_integral_mul_eq_add`: the weighted process as
  `u(0, ξ)` plus an Itô integral, which is a local martingale, without bounds on `u` and `q`.
* `TauCeti.Probability.IsStrongSolution.exp_integral_mul_ae_eq_condExp`: the martingale property.
* `TauCeti.Probability.IsStrongSolution.integral_exp_integral_mul_eq`: the Feynman–Kac formula.
* `TauCeti.Probability.feynmanKac_scalar`: the formula for a bounded `q` and a deterministic initial
  value, as a representation of `u 0 x`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 5.7.6.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {b σ q : ℝ≥0 → ℝ → ℝ} {ξ : Ω → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ≥0}

/-- The potential along the path, stopped at the horizon `T`. -/
private def potential (q : ℝ≥0 → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (T s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ T then q s (X s ω) else 0

private theorem integral_potential_eq {t : ℝ≥0} (ht : t ≤ T) (ω : Ω) :
    ∫ s, potential q X T s ω ∂timeMeasure t = ∫ s, q s (X s ω) ∂timeMeasure t := by
  simp only [potential, integral_ite_le_timeMeasure, min_eq_right ht]

private theorem integrable_potential {ω : Ω}
    (hq : Integrable (fun s ↦ q s (X s ω)) (timeMeasure T)) (t : ℝ≥0) :
    Integrable (potential q X T · ω) (timeMeasure t) :=
  (memLp_one_iff_integrable.1 ((memLp_one_iff_integrable.2 hq).indicator_Iic_timeMeasure t)).congr
    (.of_forall fun s ↦ by simp [potential, indicator_apply])

/-- The exponential weight is adapted. -/
private theorem stronglyAdapted_exp_integral_potential (hX : IsStronglyProgressive ℱ X)
    (hq : Measurable (Function.uncurry q)) :
    StronglyAdapted ℱ fun t ω ↦ Real.exp (∫ s, potential q X T s ω ∂timeMeasure t) := by
  have hc : IsStronglyProgressive ℱ (potential q X T) := fun t ↦ by
    let : MeasurableSpace Ω := ℱ t
    exact (Measurable.ite (measurableSet_Iic.preimage measurable_fst.subtypeVal)
      (hq.comp (measurable_fst.subtypeVal.prodMk (hX t).measurable))
      measurable_const).stronglyMeasurable
  have h := (hc.integral_Ioc nnvolume 0).stronglyAdapted
  simp only [← timeMeasure_eq_nnvolume_restrict] at h
  exact fun t ↦ Real.continuous_exp.comp_stronglyMeasurable (h t)

namespace IsStrongSolution

/-- **The Feynman–Kac local martingale.** Let `X` be a strong solution of
`dX = b(t, X) dt + σ(t, X) dW` with initial value `ξ`, for a pre-Brownian motion `W` relative to the
filtration. Let `u t x` be of class `C¹` in `(t, x)` and of class `C²` in `x`, with a jointly
continuous second derivative in `x`, and let `∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u = 0` on
`(0, T] × ℝ`. Let `q` be jointly measurable, and let `q(s, X s)` be integrable on `(0, T]` along
almost every path. No bounds on `u` or `q` are assumed. There are a predictable version `G` of
`exp (∫₀ˢ q(r, X r) dr) ∂u/∂x (s, X s) σ(s, X s)` on `(0, T]` and a progressive Itô integral `L` of
`G`, which is a local martingale, such that almost surely
`exp (∫₀ᵗ q(s, X s) ds) u(t, X t) = u(0, ξ) + L t` for all `t ≤ T`. -/
theorem exists_exp_integral_mul_eq_add (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T))
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu₂ : ∀ t, ContDiff ℝ 2 (u t))
    (hu₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (u t)))
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x, deriv (fun r ↦ u r x) t + b t x * deriv (u t) x +
      1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x = 0) :
    ∃ G L : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W G L ∧ IsStronglyProgressive ℱ L ∧
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ L P ∧
      Function.uncurry (fun (t : ℝ≥0) ω ↦ Real.exp (∫ s, q s (X s ω) ∂timeMeasure t) *
        (deriv (u t) (X t ω) * σ t (X t ω))) =ᵐ[(timeMeasure T).prod P] Function.uncurry G ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, Real.exp (∫ s, q s (X s ω) ∂timeMeasure t) * u t (X t ω) =
        u 0 (ξ ω) + L t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨G, J, hJ, -, -, hG, hint, hform⟩ := hX.exists_ito_formula hW hu hu₂ hu₂c
  have hci : ∀ᵐ ω ∂P, ∀ t, Integrable (potential q X T · ω) (timeMeasure t) :=
    hqi.mono fun ω h ↦ integrable_potential h
  have hac : ∀ᵐ ω ∂P, Continuous fun t ↦ Real.exp (∫ s, potential q X T s ω ∂timeMeasure t) :=
    hci.mono fun ω h ↦ Real.continuous_exp.comp (continuous_integral_timeMeasure h)
  have haa := stronglyAdapted_exp_integral_potential (T := T) hX.isStronglyProgressive hq
  -- The integrand of `L` is `a G`, for a predictable version `a` of the exponential weight.
  obtain ⟨a, hap, hac', haE⟩ := haa.exists_isStronglyPredictable_indist_of_ae_continuous hac
  obtain ⟨L, hL, hLp, hLm⟩ :=
    (hJ.locallyBrownianIntegrable.mul_of_ae_continuous hap hac').exists_isItoIntegral hW
  simp only [mul_comm (G _ _)] at hL
  have h0 := hX.eval_zero_ae_eq
  have hmul := hJ.ae_mul_eq_add_integral_add hW (X := fun t ω ↦ u t (X t ω)) hint (by
      filter_upwards [hform, h0] with ω h h0 t
      simp only [NNReal.coe_zero, h0]
      exact h t) haa
    (a' := fun t ω ↦ potential q X T t ω * Real.exp (∫ s, potential q X T s ω ∂timeMeasure t)) (by
      filter_upwards [hci, hac] with ω h1 h2 t
      exact integrable_timeMeasure_iff.2 ((integrable_timeMeasure_iff.1 (h1 t)).mul_continuousOn
        (h2.comp continuous_real_toNNReal).continuousOn)) (by
      filter_upwards [hci] with ω h1 t
      simpa using exp_integral_timeMeasure_eq (h1 t)) (fun S ↦ by
      filter_upwards [haE.uncurry_ae_eq_prod (timeMeasure S)] with p hp
      simp only [Function.uncurry] at hp ⊢
      rw [hp]) hL
  refine ⟨_, L, hL, hLp, hLm, ?_, ?_⟩
  · filter_upwards [hG T, haE.uncurry_ae_eq_prod (timeMeasure T),
      Measure.quasiMeasurePreserving_fst.ae (ae_mem_Ioc_timeMeasure T)] with p h1 h2 h3
    simp only [Function.uncurry] at h1 h2 ⊢
    rw [h2, h1, integral_potential_eq h3.2]
  · filter_upwards [hmul, h0] with ω h1 h2 t ht
    have hzero : ∫ s, (potential q X T s ω * Real.exp (∫ r, potential q X T r ω ∂timeMeasure s) *
        u s (X s ω) + Real.exp (∫ r, potential q X T r ω ∂timeMeasure s) *
        (deriv (fun r ↦ u r (X s ω)) s + b s (X s ω) * deriv (u s) (X s ω) +
          1 / 2 * σ s (X s ω) ^ 2 * iteratedDeriv 2 (u s) (X s ω))) ∂timeMeasure t = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_mem_Ioc_timeMeasure t] with s hs
      rw [show potential q X T s ω = q s (X s ω) from ite_eq_left (hs.2.trans ht), Pi.zero_apply]
      linear_combination Real.exp (∫ r, potential q X T r ω ∂timeMeasure s) *
        hpde s ⟨hs.1, hs.2.trans ht⟩ (X s ω)
    have h := h1 t
    rw [hzero, integral_potential_eq ht] at h
    simpa [h2] using h

/-- **The Feynman–Kac martingale.** Let `X` be a strong solution of `dX = b(t, X) dt + σ(t, X) dW`
with initial value `ξ`, for a pre-Brownian motion `W` relative to the filtration. Let `u t x` be of
class `C¹` in `(t, x)` and of class `C²` in `x`, with a jointly continuous second derivative in `x`,
bounded on `[0, T] × ℝ`, and let `∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u = 0` on `(0, T] × ℝ`. Let
`q` be jointly measurable and bounded above on `(0, T] × ℝ`, and let `q(s, X s)` be integrable on
`(0, T]` along almost every path. Then for `t ≤ T`, `exp (∫₀ᵗ q(s, X s) ds) u(t, X t)` is the
conditional expectation of `exp (∫₀ᵀ q(s, X s) ds) u(T, X T)` given `ℱ t`. -/
theorem exp_integral_mul_ae_eq_condExp (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T)) {C : ℝ}
    (hqC : ∀ t ∈ Ioc 0 T, ∀ x, q t x ≤ C)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu₂ : ∀ t, ContDiff ℝ 2 (u t))
    (hu₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (u t))) {M : ℝ}
    (huM : ∀ t ≤ T, ∀ x, |u t x| ≤ M)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x, deriv (fun r ↦ u r x) t + b t x * deriv (u t) x +
      1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x = 0) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ Real.exp (∫ s, q s (X s ω) ∂timeMeasure t) * u t (X t ω)) =ᵐ[P]
      P[fun ω ↦ Real.exp (∫ s, q s (X s ω) ∂timeMeasure T) * u T (X T ω) | ℱ t] := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨_, L, hLI, -, hLm, -, hL⟩ := hX.exists_exp_integral_mul_eq_add hW hq hqi hu hu₂ hu₂c hpde
  have hmeas {s : ℝ≥0} (hs : s ≤ T) : StronglyMeasurable[ℱ s]
      fun ω ↦ Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω) := by
    have h := stronglyAdapted_exp_integral_potential (T := T) hX.isStronglyProgressive hq s
    simp only [integral_potential_eq hs] at h
    exact h.mul ((hu₂ s).continuous.comp_stronglyMeasurable (hX.stronglyAdapted s))
  have hbound : ∀ᵐ ω ∂P, ∀ s ≤ T,
      ‖Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω)‖ ≤ Real.exp (max C 0 * T) * M := by
    filter_upwards [hqi] with ω hω s hs
    have hle : ∫ r, q r (X r ω) ∂timeMeasure s ≤ max C 0 * T := by
      calc ∫ r, q r (X r ω) ∂timeMeasure s ≤ ∫ _, max C 0 ∂timeMeasure s :=
            integral_mono_ae (hω.mono_measure (timeMeasure_mono hs)) (integrable_const _) (by
              filter_upwards [ae_mem_Ioc_timeMeasure s] with r hr
              exact (hqC r ⟨hr.1, hr.2.trans hs⟩ _).trans (le_max_left _ _))
        _ = max C 0 * s := by simp [Measure.real, mul_comm]
        _ ≤ max C 0 * T := by gcongr
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
    exact mul_le_mul (Real.exp_le_exp.2 hle) (huM s hs _) (abs_nonneg _) (Real.exp_nonneg _)
  have hint {s : ℝ≥0} (hs : s ≤ T) : Integrable
      (fun ω ↦ Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω)) P :=
    .of_bound ((hmeas hs).mono (ℱ.le s)).aestronglyMeasurable _ (hbound.mono fun ω h ↦ h s hs)
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) (hint le_rfl)
    (fun _ _ _ ↦ (hint ht).integrableOn) (fun A hA _ ↦ ?_) (hmeas ht).aestronglyMeasurable
  -- The local martingale `L` is bounded on `[0, T]`, so optional sampling applies.
  have hLbound : ∀ᵐ ω ∂P, ∀ s : ℝ≥0, (s : WithTop ℝ≥0) ≤ T →
      ‖L s ω‖ ≤ Real.exp (max C 0 * T) * M + M := by
    filter_upwards [hbound, hL] with ω h1 h2 s hs
    have hs := WithTop.coe_le_coe.1 hs
    rw [← sub_eq_iff_eq_add'.2 (h2 s hs)]
    exact (norm_sub_le _ _).trans (add_le_add (h1 s hs) (huM 0 zero_le _))
  have key := hLm.setIntegral_stoppedValue_eq_of_dominated
    (hLI.ae_continuous.mono fun _ h ↦ h.isRightContinuous) (isStoppingTime_const ℱ t)
    (isStoppingTime_const ℱ T)
    (.of_forall fun _ ↦ WithTop.coe_le_coe.2 ht) (.of_forall fun _ ↦ WithTop.coe_ne_top)
    (integrable_const _) hLbound (A := A) (by rwa [IsStoppingTime.measurableSpace_const])
  simp only [stoppedValue_const] at key
  have h0i : Integrable (fun ω ↦ u 0 (ξ ω)) P := by
    refine (hint (zero_le (a := T))).congr ?_
    filter_upwards [hX.eval_zero_ae_eq] with ω h
    simp [h]
  have hsum {s : ℝ≥0} (hs : s ≤ T) :
      ∫ ω in A, Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω) ∂P =
        ∫ ω in A, u 0 (ξ ω) ∂P + ∫ ω in A, L s ω ∂P := by
    have hLs : (fun ω ↦ Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω) - u 0 (ξ ω))
        =ᵐ[P] L s := hL.mono fun ω h ↦ sub_eq_iff_eq_add'.2 (h s hs)
    rw [← integral_congr_ae (ae_restrict_of_ae hLs),
      integral_sub (hint hs).integrableOn h0i.integrableOn, add_sub_cancel]
  rw [hsum ht, hsum le_rfl, key]

/-- **The Feynman–Kac formula.** Let `X` be a strong solution of `dX = b(t, X) dt + σ(t, X) dW` with
initial value `ξ`, for a pre-Brownian motion `W` relative to the filtration. Let `u t x` be of class
`C¹` in `(t, x)` and of class `C²` in `x`, with a jointly continuous second derivative in `x`,
bounded on `[0, T] × ℝ`, and let `∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u = 0` on `(0, T] × ℝ`. Let
`q` be jointly measurable and bounded above on `(0, T] × ℝ`, and let `q(s, X s)` be integrable on
`(0, T]` along almost every path. Then `E[exp (∫₀ᵀ q(s, X s) ds) u(T, X T)] = E[u(0, ξ)]`. -/
theorem integral_exp_integral_mul_eq (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T)) {C : ℝ}
    (hqC : ∀ t ∈ Ioc 0 T, ∀ x, q t x ≤ C)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu₂ : ∀ t, ContDiff ℝ 2 (u t))
    (hu₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (u t))) {M : ℝ}
    (huM : ∀ t ≤ T, ∀ x, |u t x| ≤ M)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ x, deriv (fun r ↦ u r x) t + b t x * deriv (u t) x +
      1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x = 0) :
    ∫ ω, Real.exp (∫ s, q s (X s ω) ∂timeMeasure T) * u T (X T ω) ∂P = ∫ ω, u 0 (ξ ω) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← integral_condExp (ℱ.le 0), ← integral_congr_ae
    (hX.exp_integral_mul_ae_eq_condExp hW hq hqi hqC hu hu₂ hu₂c huM hpde zero_le)]
  refine integral_congr_ae ?_
  filter_upwards [hX.eval_zero_ae_eq] with ω h
  simp [h]

end IsStrongSolution

/-- **The Feynman–Kac formula for a deterministic initial value.** Let `X` be a strong solution of
`dX = b(t, X) dt + σ(t, X) dW` with initial value `x`, for a pre-Brownian motion `W` relative to the
filtration. Let `q` be jointly measurable and bounded on `(0, T] × ℝ`, and let the `C²` function
`u t y` be bounded on `[0, T] × ℝ` and solve `∂u/∂t + b ∂u/∂y + 1/2 σ² ∂²u/∂y² + q u = 0` on
`(0, T] × ℝ`. Then `u 0 x = E[exp (∫₀ᵀ q(s, X s) ds) u(T, X T)]`. -/
theorem feynmanKac_scalar {x : ℝ} (hX : IsStrongSolution ℱ P W b σ (fun _ ↦ x) X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqb : ∃ C, ∀ t ∈ Ioc 0 T, ∀ y, |q t y| ≤ C) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hub : ∃ M, ∀ t ≤ T, ∀ y, |u t y| ≤ M)
    (hpde : ∀ t ∈ Ioc 0 T, ∀ y, deriv (fun r ↦ u r y) t + b t y * deriv (u t) y +
      1 / 2 * σ t y ^ 2 * iteratedDeriv 2 (u t) y + q t y * u t y = 0) :
    u 0 x = ∫ ω, Real.exp (∫ s, q s (X s ω) ∂timeMeasure T) * u T (X T ω) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨C, hC⟩ := hqb
  obtain ⟨M, hM⟩ := hub
  have hu₂ (t : ℝ) : ContDiff ℝ 2 (u t) := hu.comp (contDiff_const.prodMk contDiff_id)
  have hu₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (u t)) := by
    have h := (hu.contDiffOn (s := univ ×ˢ univ)).continuousOn_iteratedDerivWithin_prod_right
      (by simpa only [univ_prod_univ] using uniqueDiffOn_univ) 2 le_rfl
    simp only [iteratedDerivWithin_univ, univ_prod_univ, continuousOn_univ] at h
    exact h
  have hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T) :=
    hX.ae_continuous.mono fun ω hω ↦ .of_bound
      (hq.comp (measurable_id.prodMk hω.measurable)).aestronglyMeasurable C
      ((ae_mem_Ioc_timeMeasure T).mono fun s hs ↦ hC s hs _)
  rw [hX.integral_exp_integral_mul_eq hW hq hqi (fun t ht y ↦ (le_abs_self _).trans (hC t ht y))
    (hu.of_le one_le_two) hu₂ hu₂c hM hpde]
  simp

end TauCeti.Probability
