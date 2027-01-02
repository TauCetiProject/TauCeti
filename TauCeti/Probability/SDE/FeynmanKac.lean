/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Probability.SDE.StrongSolution.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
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
a pre-Brownian motion relative to the filtration `ℱ`. Let `u t x` be bounded and continuous on
`[0, T] × ℝ`, and a classical solution of the backward equation

`∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u = 0`

on `(0, T) × ℝ`. If `q` is jointly measurable, bounded above there and integrable in time along the
paths of `X`, then

`E[exp (∫₀ᵀ q(s, X s) ds) u(T, X T)] = E[u(0, ξ)]`.

For `ξ = x` the right side is `u(0, x)`, so this value is determined by the values of `u` at the
time `T`, for each `x` from which the stochastic differential equation has a strong solution. The
terminal value `u(T, ·)` is any bounded continuous function that `u` attains continuously. More
precisely, `t ↦ exp (∫₀ᵗ q(s, X s) ds) u(t, X t)` is a martingale on `[0, T]`.

Let first `u` be of class `C^{1,2}` on `ℝ × ℝ`, and let the equation hold with a source term `f`,
that is, `∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u + f = 0`. By Itô's formula and the product rule,
`exp (∫₀ᵗ q(s, X s) ds) u(t, X t) + ∫₀ᵗ exp (∫₀ˢ q(r, X r) dr) f(s, X s) ds` is `u(0, ξ)` plus an
Itô integral, also if `u`, `q` and `f` are unbounded. If `u` and `f` are bounded and `q` is bounded
above, then the Itô integral is bounded on `[0, T]`, so it is a martingale there, whatever the size
of `σ ∂u/∂x`. In particular the derivatives of `u` may be unbounded, and the coefficients need not
be Lipschitz or of linear growth once the solution `X` is given. The potential `q` may be unbounded
below.

If `u` is of class `C^{1,2}` only on `(0, T) × ℝ`, this applies to `χ(t) u(t, x)`, for a smooth
function `χ` supported in `(0, T)` and equal to one on `[s, r]`. The source term `-χ'(t) u(t, x)` is
bounded and vanishes on `[s, r]`, which gives the martingale property between the times `s` and `r`.
The times `0` and `T` follow by dominated convergence, since `u` is bounded and continuous on
`[0, T] × ℝ`.

## Main results

* `TauCeti.Probability.IsStrongSolution.exists_exp_integral_mul_eq_add`: the weighted process, with
  the time integral of the source term, as `u(0, ξ)` plus an Itô integral, which is a local
  martingale, without bounds on `u`, `q` and `f`.
* `TauCeti.Probability.IsStrongSolution.exp_integral_mul_ae_eq_condExp`: the martingale property.
* `TauCeti.Probability.IsStrongSolution.integral_exp_integral_mul_eq`: the Feynman–Kac formula.
* `TauCeti.Probability.feynmanKac_scalar`: the formula for a bounded `q`, a `C²` function `u` and a
  deterministic initial value, as a representation of `u 0 x`.

## References

* I. Karatzas and S. E. Shreve, *Brownian Motion and Stochastic Calculus*, second edition,
  Springer, 1991, Theorem 5.7.6.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W X : ℝ≥0 → Ω → ℝ} {b σ q : ℝ≥0 → ℝ → ℝ} {ξ : Ω → ℝ} {u : ℝ → ℝ → ℝ} {T : ℝ≥0}

/-- The potential along the path, stopped at the horizon `T`. -/
private def potential (q : ℝ≥0 → ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (T s : ℝ≥0) (ω : Ω) : ℝ :=
  if s ≤ T then q s (X s ω) else 0

private theorem potential_of_le {s : ℝ≥0} (hs : s ≤ T) (ω : Ω) :
    potential q X T s ω = q s (X s ω) := by
  simp [potential, hs]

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

/-- The weighted process `exp (∫₀ᵗ q(s, X s) ds) u(t, X t)` is adapted on `[0, T]`. -/
private theorem stronglyMeasurable_exp_integral_mul (hX : IsStronglyProgressive ℱ X)
    (hq : Measurable (Function.uncurry q)) {t : ℝ≥0} (ht : t ≤ T) (hu : Continuous (u t)) :
    StronglyMeasurable[ℱ t]
      fun ω ↦ Real.exp (∫ s, q s (X s ω) ∂timeMeasure t) * u t (X t ω) := by
  have h := stronglyAdapted_exp_integral_potential (T := T) hX hq t
  simp only [integral_potential_eq ht] at h
  exact h.mul (hu.comp_stronglyMeasurable (hX.stronglyAdapted t))

/-- The exponential weight is bounded on `[0, T]` if the potential is bounded above. If the
potential is not integrable, then its integral is 0 and the weight is 1. -/
private theorem norm_exp_integral_mul_le {C : ℝ} {c : ℝ≥0 → ℝ}
    (hC : ∀ s ∈ Ioo 0 T, c s ≤ C) {t : ℝ≥0} (ht : t ≤ T) {y D : ℝ} (hy : |y| ≤ D) :
    ‖Real.exp (∫ s, c s ∂timeMeasure t) * y‖ ≤ Real.exp (max C 0 * T) * D := by
  have hle : ∫ s, c s ∂timeMeasure t ≤ max C 0 * T := by
    by_cases hc : Integrable c (timeMeasure t)
    swap
    · rw [integral_undef hc]
      positivity
    calc ∫ s, c s ∂timeMeasure t ≤ ∫ _, max C 0 ∂timeMeasure t :=
          integral_mono_ae hc (integrable_const _) (by
            filter_upwards [ae_mem_Ioo_timeMeasure t] with s hs
            exact (hC s ⟨hs.1, hs.2.trans_le ht⟩).trans (le_max_left _ _))
      _ = max C 0 * t := by simp [Measure.real, mul_comm]
      _ ≤ max C 0 * T := by gcongr
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs]
  exact mul_le_mul (Real.exp_le_exp.2 hle) hy (abs_nonneg _) (Real.exp_nonneg _)

/-- The time integral of a bounded source term, with the exponential weight, is bounded on
`[0, T]`. -/
private theorem norm_integral_exp_integral_mul_le {C : ℝ} {c g : ℝ≥0 → ℝ}
    (hC : ∀ s ∈ Ioo 0 T, c s ≤ C) {K : ℝ}
    (hg : ∀ s ≤ T, |g s| ≤ K) {t : ℝ≥0} (ht : t ≤ T) :
    ‖∫ s, Real.exp (∫ r, c r ∂timeMeasure s) * g s ∂timeMeasure t‖ ≤
      Real.exp (max C 0 * T) * K * T := by
  refine (norm_integral_le_of_norm_le_const (C := Real.exp (max C 0 * T) * K) ?_).trans ?_
  · filter_upwards [ae_mem_Ioc_timeMeasure t] with s hs
    exact norm_exp_integral_mul_le hC (hs.2.trans ht) (hg s (hs.2.trans ht))
  · have := (abs_nonneg _).trans (hg 0 zero_le)
    simp only [Measure.real, timeMeasure_univ, ENNReal.coe_toReal]
    gcongr

/-- A function `u` of class `C^{1,2}` on `(0, T) × ℝ`, multiplied with a `C¹` function of time
supported in `(0, T)`, is of class `C^{1,2}` on `ℝ × ℝ`. -/
private theorem contDiff_cutoff_mul {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχT : tsupport χ ⊆ Ioo 0 (T : ℝ))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hu₂ : ∀ t ∈ Ioo 0 (T : ℝ), ContDiff ℝ 2 (u t))
    (hu₂c : ContinuousOn (Function.uncurry fun t ↦ iteratedDeriv 2 (u t))
      (Ioo 0 (T : ℝ) ×ˢ univ)) :
    ContDiff ℝ 1 (Function.uncurry fun t x ↦ χ t * u t x) ∧
      (∀ t, ContDiff ℝ 2 fun x ↦ χ t * u t x) ∧
      Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 fun x ↦ χ t * u t x) := by
  have hT : IsOpen (Ioo 0 (T : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hsupp : tsupport (fun p : ℝ × ℝ ↦ χ p.1) ⊆ Ioo 0 (T : ℝ) ×ˢ univ := fun p hp ↦
    ⟨hχT (tsupport_comp_subset_preimage χ continuous_fst hp), mem_univ _⟩
  refine ⟨hu.contDiff_smul_of_tsupport_subset hT (hχ.comp contDiff_fst).contDiffOn hsupp,
    fun t ↦ ?_, ?_⟩
  · by_cases ht : t ∈ Ioo 0 (T : ℝ)
    · exact contDiff_const.mul (hu₂ t ht)
    · simpa [image_eq_zero_of_notMem_tsupport fun h ↦ ht (hχT h)] using contDiff_const
  · have h : (Function.uncurry fun t ↦ iteratedDeriv 2 fun x ↦ χ t * u t x) =
        fun p : ℝ × ℝ ↦ χ p.1 * iteratedDeriv 2 (u p.1) p.2 := by
      ext p
      simp [Function.uncurry, iteratedDeriv_const_mul_field]
    rw [h]
    exact ((hχ.continuous.comp continuous_fst).continuousOn.mul hu₂c).continuous_of_tsupport_subset
      hT ((tsupport_mul_subset_left (f := fun p : ℝ × ℝ ↦ χ p.1)).trans hsupp)

namespace IsStrongSolution

/-- **The Feynman–Kac local martingale.** Let `X` be a strong solution of
`dX = b(t, X) dt + σ(t, X) dW` with initial value `ξ`, for a pre-Brownian motion `W` relative to the
filtration. Let `u t x` be of class `C¹` in `(t, x)` and of class `C²` in `x`, with a jointly
continuous second derivative in `x`, and let `∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u + f = 0` on
`(0, T) × ℝ`, with a source term `f`. Let `q` be jointly measurable, and let `q(s, X s)` be
integrable on `(0, T]` along almost every path. No bounds on `u`, `q` or `f` are assumed. There are
a predictable version `G` of `exp (∫₀ˢ q(r, X r) dr) ∂u/∂x (s, X s) σ(s, X s)` on `(0, T]` and a
progressive Itô integral `L` of `G`, which is a local martingale, such that almost surely
`exp (∫₀ᵗ q(s, X s) ds) u(t, X t) + ∫₀ᵗ exp (∫₀ˢ q(r, X r) dr) f(s, X s) ds = u(0, ξ) + L t` for all
`t ≤ T`. -/
theorem exists_exp_integral_mul_eq_add (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T))
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu₂ : ∀ t, ContDiff ℝ 2 (u t))
    (hu₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (u t)))
    {f : ℝ≥0 → ℝ → ℝ} (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun r ↦ u r x) t +
      b t x * deriv (u t) x + 1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x +
        f t x = 0) :
    ∃ G L : ℝ≥0 → Ω → ℝ, IsItoIntegral ℱ P W G L ∧ IsStronglyProgressive ℱ L ∧
      Locally (fun Y ↦ Martingale Y ℱ P) ℱ L P ∧
      Function.uncurry (fun (t : ℝ≥0) ω ↦ Real.exp (∫ s, q s (X s ω) ∂timeMeasure t) *
        (deriv (u t) (X t ω) * σ t (X t ω))) =ᵐ[(timeMeasure T).prod P] Function.uncurry G ∧
      ∀ᵐ ω ∂P, ∀ t ≤ T, Real.exp (∫ s, q s (X s ω) ∂timeMeasure t) * u t (X t ω) +
        ∫ s, Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * f s (X s ω) ∂timeMeasure t =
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
      exact (h1 t).mul_continuous_timeMeasure h2) (by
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
    have hsource : ∫ s, (potential q X T s ω * Real.exp (∫ r, potential q X T r ω ∂timeMeasure s) *
        u s (X s ω) + Real.exp (∫ r, potential q X T r ω ∂timeMeasure s) *
        (deriv (fun r ↦ u r (X s ω)) s + b s (X s ω) * deriv (u s) (X s ω) +
          1 / 2 * σ s (X s ω) ^ 2 * iteratedDeriv 2 (u s) (X s ω))) ∂timeMeasure t =
        -∫ s, Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * f s (X s ω) ∂timeMeasure t := by
      rw [← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ioo_timeMeasure t] with s hs
      have hsT := hs.2.trans_le ht
      rw [potential_of_le hsT.le, integral_potential_eq hsT.le]
      linear_combination Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) *
        hpde s ⟨hs.1, hsT⟩ (X s ω)
    have h := h1 t
    rw [hsource, integral_potential_eq ht] at h
    simp only [timeMeasure_zero, integral_zero_measure, Real.exp_zero, one_mul, NNReal.coe_zero,
      h2] at h
    linear_combination h

/-- **The Feynman–Kac martingale with a bounded source term.** If `u` is of class `C^{1,2}` on
`ℝ × ℝ` and solves the equation with a bounded source term `f`, then the increments of the process
`exp (∫₀ᵗ q(s, X s) ds) u(t, X t) + ∫₀ᵗ exp (∫₀ˢ q(r, X r) dr) f(s, X s) ds` after the time `s` have
integral 0 over the events of `ℱ s`. -/
private theorem setIntegral_sub_eq_zero_of_source (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T)) {C : ℝ}
    (hqC : ∀ t ∈ Ioo 0 T, ∀ x, q t x ≤ C)
    (hu : ContDiff ℝ 1 (Function.uncurry u)) (hu₂ : ∀ t, ContDiff ℝ 2 (u t))
    (hu₂c : Continuous (Function.uncurry fun t ↦ iteratedDeriv 2 (u t)))
    {M : ℝ} (huM : ∀ t ≤ T, ∀ x, |u t x| ≤ M) {f : ℝ≥0 → ℝ → ℝ}
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun r ↦ u r x) t + b t x * deriv (u t) x +
      1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x + f t x = 0)
    {K : ℝ} (hfK : ∀ t ≤ T, ∀ x, |f t x| ≤ K) {s r : ℝ≥0} (hsr : s ≤ r) (hrT : r ≤ T)
    {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, ((Real.exp (∫ v, q v (X v ω) ∂timeMeasure r) * u r (X r ω) +
        ∫ v, Real.exp (∫ w, q w (X w ω) ∂timeMeasure v) * f v (X v ω) ∂timeMeasure r) -
      (Real.exp (∫ v, q v (X v ω) ∂timeMeasure s) * u s (X s ω) +
        ∫ v, Real.exp (∫ w, q w (X w ω) ∂timeMeasure v) * f v (X v ω) ∂timeMeasure s)) ∂P = 0 := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨_, L, hLI, hLp, hLm, -, hL⟩ :=
    hX.exists_exp_integral_mul_eq_add hW hq hqi hu hu₂ hu₂c hpde
  have hLbound : ∀ᵐ ω ∂P, ∀ t ≤ T, ‖L t ω‖ ≤
      Real.exp (max C 0 * T) * M + Real.exp (max C 0 * T) * K * T + M := by
    filter_upwards [hL] with ω h t ht
    rw [← sub_eq_iff_eq_add'.2 (h t ht)]
    exact (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      (norm_exp_integral_mul_le (fun s hs ↦ hqC s hs _) ht (huM t ht _))
      (norm_integral_exp_integral_mul_le (fun s hs ↦ hqC s hs _) (fun s hs ↦ hfK s hs _) ht)))
      (huM 0 zero_le _))
  have hLi {t : ℝ≥0} (ht : t ≤ T) : IntegrableOn (L t) A P :=
    (Integrable.of_bound ((hLp.stronglyAdapted t).mono (ℱ.le t)).aestronglyMeasurable _
      (hLbound.mono fun _ h ↦ h t ht)).integrableOn
  -- The local martingale `L` is bounded on `[0, T]`, so optional sampling applies.
  have key := hLm.setIntegral_stoppedValue_eq_of_dominated
    (hLI.ae_continuous.mono fun _ h ↦ h.isRightContinuous) (isStoppingTime_const ℱ s)
    (isStoppingTime_const ℱ r) (.of_forall fun _ ↦ WithTop.coe_le_coe.2 hsr)
    (.of_forall fun _ ↦ WithTop.coe_ne_top) (integrable_const _)
    (hLbound.mono fun _ h t ht ↦ h t ((WithTop.coe_le_coe.1 ht).trans hrT)) (A := A)
    (by rwa [IsStoppingTime.measurableSpace_const])
  simp only [stoppedValue_const] at key
  rw [← sub_eq_zero.2 key.symm, ← integral_sub (hLi hrT) (hLi (hsr.trans hrT))]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [hL] with ω h
  rw [h r hrT, h s (hsr.trans hrT), add_sub_add_left_eq_sub]

/-- The martingale property strictly inside `(0, T)`, where `u` may be multiplied with a smooth
function of time that is supported in `(0, T)` and equal to one between the two times. -/
private theorem setIntegral_exp_integral_mul_eq_of_mem_Ioo (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T)) {C : ℝ}
    (hqC : ∀ t ∈ Ioo 0 T, ∀ x, q t x ≤ C)
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hu₂ : ∀ t ∈ Ioo 0 (T : ℝ), ContDiff ℝ 2 (u t))
    (hu₂c : ContinuousOn (Function.uncurry fun t ↦ iteratedDeriv 2 (u t)) (Ioo 0 (T : ℝ) ×ˢ univ))
    {M : ℝ} (huM : ∀ t ≤ T, ∀ x, |u t x| ≤ M)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun r ↦ u r x) t + b t x * deriv (u t) x +
      1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x = 0) {s r : ℝ≥0} (h0s : 0 < s)
    (hsr : s ≤ r) (hrT : r < T) {A : Set Ω} (hA : MeasurableSet[ℱ s] A) :
    ∫ ω in A, Real.exp (∫ v, q v (X v ω) ∂timeMeasure s) * u s (X s ω) ∂P =
      ∫ ω in A, Real.exp (∫ v, q v (X v ω) ∂timeMeasure r) * u r (X r ω) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨χ, hχ, hχr, hχ1, hχc, hχs⟩ := (isCompact_Icc (a := (s : ℝ)) (b := r))
    |>.exists_contDiff_cutoff_eventuallyEq_one (isOpen_Ioo (a := 0) (b := (T : ℝ)))
      (Icc_subset_Ioo (NNReal.coe_pos.2 h0s) (NNReal.coe_lt_coe.2 hrT))
  have hχ' : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  obtain ⟨D, hD⟩ := hχc.deriv.exists_bound_of_continuous (hχ'.continuous_deriv le_rfl)
  obtain ⟨hv, hv₂, hv₂c⟩ := contDiff_cutoff_mul hχ' hχs hu hu₂ hu₂c
  have hmem {t : ℝ≥0} (h1 : s ≤ t) (h2 : t ≤ r) : (t : ℝ) ∈ Icc (s : ℝ) r :=
    ⟨NNReal.coe_le_coe.2 h1, NNReal.coe_le_coe.2 h2⟩
  have h := hX.setIntegral_sub_eq_zero_of_source hW hq hqi hqC hv hv₂ hv₂c (M := M)
    (fun t ht x ↦ by
      have h1 := hχr (mem_range_self (t : ℝ))
      rw [abs_mul, abs_of_nonneg h1.1]
      exact (mul_le_mul h1.2 (huM t ht x) (abs_nonneg _) zero_le_one).trans_eq (one_mul M))
    (f := fun t x ↦ -(deriv χ t * u t x)) (fun t ht x ↦ by
      have ht' : (t : ℝ) ∈ Ioo 0 (T : ℝ) := ⟨NNReal.coe_pos.2 ht.1, NNReal.coe_lt_coe.2 ht.2⟩
      have hd : DifferentiableAt ℝ (fun r ↦ u r x) t :=
        ((hu.contDiffAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (x := ((t : ℝ), x))
          ⟨ht', mem_univ _⟩)).comp (t : ℝ)
            (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero
      rw [deriv_fun_mul (hχ'.differentiable one_ne_zero _) hd, deriv_const_mul_field,
        iteratedDeriv_const_mul_field]
      linear_combination χ t * hpde t ht x) (K := D * M)
    (fun t ht x ↦ by
      rw [abs_neg, abs_mul]
      exact mul_le_mul (hD t) (huM t ht x) (abs_nonneg _) ((norm_nonneg _).trans (hD 0)))
    hsr hrT.le hA
  -- The source term vanishes on `(s, r]`, and `χ` is one at `s` and `r`.
  have hf (ω : Ω) := integral_timeMeasure_eq_of_forall_eq_zero hsr (g := fun v ↦
    Real.exp (∫ w, q w (X w ω) ∂timeMeasure v) * -(deriv χ v * u v (X v ω))) fun t ht ↦ by
      have h1 : deriv χ t = 0 := (EventuallyEq.deriv_eq (hχ1 t (hmem ht.1.le ht.2))).trans
        (deriv_const _ _)
      simp [h1]
  simp only [hf, add_sub_add_right_eq_sub, (hχ1 s (hmem le_rfl hsr)).self_of_nhds,
    (hχ1 r (hmem hsr le_rfl)).self_of_nhds, one_mul] at h
  have hi {t : ℝ≥0} (h0 : 0 < t) (ht : t < T) : IntegrableOn
      (fun ω ↦ Real.exp (∫ v, q v (X v ω) ∂timeMeasure t) * u t (X t ω)) A P :=
    (Integrable.of_bound ((stronglyMeasurable_exp_integral_mul hX.isStronglyProgressive hq ht.le
      (hu₂ t ⟨NNReal.coe_pos.2 h0, NNReal.coe_lt_coe.2 ht⟩).continuous).mono
        (ℱ.le t)).aestronglyMeasurable _ (.of_forall fun ω ↦
          norm_exp_integral_mul_le (fun t ht ↦ hqC t ht _) ht.le (huM t ht.le _))).integrableOn
  rw [integral_sub (hi (h0s.trans_le hsr) hrT) (hi h0s (hsr.trans_lt hrT)), sub_eq_zero] at h
  exact h.symm

/-- **The Feynman–Kac martingale.** Let `X` be a strong solution of `dX = b(t, X) dt + σ(t, X) dW`
with initial value `ξ`, for a pre-Brownian motion `W` relative to the filtration. Let `u t x` be
bounded and continuous on `[0, T] × ℝ`. On `(0, T) × ℝ` let `u` be of class `C¹` in `(t, x)` and of
class `C²` in `x`, with a jointly continuous second derivative in `x`, and let
`∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u = 0`. Let `q` be jointly measurable and bounded above on
`(0, T) × ℝ`, and let `q(s, X s)` be integrable on `(0, T]` along almost every path. Then for
`t ≤ T`, `exp (∫₀ᵗ q(s, X s) ds) u(t, X t)` is the conditional expectation of
`exp (∫₀ᵀ q(s, X s) ds) u(T, X T)` given `ℱ t`. The initial and terminal values of `u` need not be
differentiable. -/
theorem exp_integral_mul_ae_eq_condExp (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T)) {C : ℝ}
    (hqC : ∀ t ∈ Ioo 0 T, ∀ x, q t x ≤ C)
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 (T : ℝ) ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hu₂ : ∀ t ∈ Ioo 0 (T : ℝ), ContDiff ℝ 2 (u t))
    (hu₂c : ContinuousOn (Function.uncurry fun t ↦ iteratedDeriv 2 (u t)) (Ioo 0 (T : ℝ) ×ˢ univ))
    {M : ℝ} (huM : ∀ t ≤ T, ∀ x, |u t x| ≤ M)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun r ↦ u r x) t + b t x * deriv (u t) x +
      1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x = 0) {t : ℝ≥0} (ht : t ≤ T) :
    (fun ω ↦ Real.exp (∫ s, q s (X s ω) ∂timeMeasure t) * u t (X t ω)) =ᵐ[P]
      P[fun ω ↦ Real.exp (∫ s, q s (X s ω) ∂timeMeasure T) * u T (X T ω) | ℱ t] := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hmem {s : ℝ≥0} (hs : s ≤ T) : (s : ℝ) ∈ Icc 0 (T : ℝ) :=
    ⟨s.coe_nonneg, NNReal.coe_le_coe.2 hs⟩
  have hmeas {s : ℝ≥0} (hs : s ≤ T) := stronglyMeasurable_exp_integral_mul
    hX.isStronglyProgressive hq hs (u := u) (continuousOn_univ.1
      (huc.comp (f := fun x ↦ ((s : ℝ), x)) (by fun_prop) fun x _ ↦ ⟨hmem hs, mem_univ x⟩))
  have hbound (ω : Ω) {s : ℝ≥0} (hs : s ≤ T) :
      ‖Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω)‖ ≤ Real.exp (max C 0 * T) * M :=
    norm_exp_integral_mul_le (fun t ht ↦ hqC t ht _) hs (huM s hs _)
  have hint {s : ℝ≥0} (hs : s ≤ T) : Integrable
      (fun ω ↦ Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω)) P :=
    .of_bound ((hmeas hs).mono (ℱ.le s)).aestronglyMeasurable _ (.of_forall fun ω ↦ hbound ω hs)
  refine ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le t) (hint le_rfl)
    (fun _ _ _ ↦ (hint ht).integrableOn) (fun A hA _ ↦ ?_) (hmeas ht).aestronglyMeasurable
  obtain rfl | htT := ht.eq_or_lt
  · rfl
  -- The integral over `A` is continuous in time on `[t, T]` and constant on `(t, T)`.
  have hc : ContinuousOn (fun s : ℝ≥0 ↦
      ∫ ω in A, Real.exp (∫ r, q r (X r ω) ∂timeMeasure s) * u s (X s ω) ∂P) (Icc t T) := by
    refine continuousOn_of_dominated (fun s hs ↦ (hint hs.2).aestronglyMeasurable.restrict)
      (fun s hs ↦ .of_forall fun ω ↦ hbound ω hs.2) (integrable_const _)
      (ae_restrict_of_ae ?_)
    filter_upwards [hqi, hX.ae_continuous] with ω h1 h2
    exact ((Real.continuous_exp.comp_continuousOn (continuousOn_integral_timeMeasure h1)).mono
      Icc_subset_Iic_self).mul (huc.comp (NNReal.continuous_coe.prodMk h2).continuousOn
        fun s hs ↦ ⟨hmem hs.2, mem_univ _⟩)
  obtain ⟨m, hm⟩ := exists_between htT
  have h := EqOn.of_subset_closure (fun s hs ↦ ?_) hc (continuousOn_const (c :=
    ∫ ω in A, Real.exp (∫ r, q r (X r ω) ∂timeMeasure m) * u m (X m ω) ∂P)) Ioo_subset_Icc_self
    (closure_Ioo htT.ne).ge
  · exact (h (left_mem_Icc.2 ht)).trans (h (right_mem_Icc.2 ht)).symm
  · have key {s r : ℝ≥0} (hs : t < s) (hsr : s ≤ r) (hr : r < T) :=
      hX.setIntegral_exp_integral_mul_eq_of_mem_Ioo hW hq hqi hqC hu hu₂ hu₂c huM hpde
        (zero_le.trans_lt hs) hsr hr (ℱ.mono hs.le A hA)
    obtain hsm | hms := le_total s m
    · exact key hs.1 hsm hm.2
    · exact (key hm.1 hms hs.2).symm

/-- **The Feynman–Kac formula.** Let `X` be a strong solution of `dX = b(t, X) dt + σ(t, X) dW` with
initial value `ξ`, for a pre-Brownian motion `W` relative to the filtration. Let `u t x` be bounded
and continuous on `[0, T] × ℝ`. On `(0, T) × ℝ` let `u` be of class `C¹` in `(t, x)` and of class
`C²` in `x`, with a jointly continuous second derivative in `x`, and let
`∂u/∂t + b ∂u/∂x + 1/2 σ² ∂²u/∂x² + q u = 0`. Let `q` be jointly measurable and bounded above on
`(0, T) × ℝ`, and let `q(s, X s)` be integrable on `(0, T]` along almost every path. Then
`E[exp (∫₀ᵀ q(s, X s) ds) u(T, X T)] = E[u(0, ξ)]`. The terminal value `u(T, ·)` need not be
differentiable. -/
theorem integral_exp_integral_mul_eq (hX : IsStrongSolution ℱ P W b σ ξ X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqi : ∀ᵐ ω ∂P, Integrable (fun s ↦ q s (X s ω)) (timeMeasure T)) {C : ℝ}
    (hqC : ∀ t ∈ Ioo 0 T, ∀ x, q t x ≤ C)
    (huc : ContinuousOn (Function.uncurry u) (Icc 0 (T : ℝ) ×ˢ univ))
    (hu : ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 (T : ℝ) ×ˢ univ))
    (hu₂ : ∀ t ∈ Ioo 0 (T : ℝ), ContDiff ℝ 2 (u t))
    (hu₂c : ContinuousOn (Function.uncurry fun t ↦ iteratedDeriv 2 (u t)) (Ioo 0 (T : ℝ) ×ˢ univ))
    {M : ℝ} (huM : ∀ t ≤ T, ∀ x, |u t x| ≤ M)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x, deriv (fun r ↦ u r x) t + b t x * deriv (u t) x +
      1 / 2 * σ t x ^ 2 * iteratedDeriv 2 (u t) x + q t x * u t x = 0) :
    ∫ ω, Real.exp (∫ s, q s (X s ω) ∂timeMeasure T) * u T (X T ω) ∂P = ∫ ω, u 0 (ξ ω) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  rw [← integral_condExp (ℱ.le 0), ← integral_congr_ae
    (hX.exp_integral_mul_ae_eq_condExp hW hq hqi hqC huc hu hu₂ hu₂c huM hpde zero_le)]
  refine integral_congr_ae ?_
  filter_upwards [hX.eval_zero_ae_eq] with ω h
  simp [h]

end IsStrongSolution

/-- **The Feynman–Kac formula for a deterministic initial value.** Let `X` be a strong solution of
`dX = b(t, X) dt + σ(t, X) dW` with initial value `x`, for a pre-Brownian motion `W` relative to the
filtration. Let `q` be jointly measurable and bounded on `(0, T) × ℝ`, and let the `C²` function
`u t y` be bounded on `[0, T] × ℝ` and solve `∂u/∂t + b ∂u/∂y + 1/2 σ² ∂²u/∂y² + q u = 0` on
`(0, T) × ℝ`. Then `u 0 x = E[exp (∫₀ᵀ q(s, X s) ds) u(T, X T)]`. -/
theorem feynmanKac_scalar {x : ℝ} (hX : IsStrongSolution ℱ P W b σ (fun _ ↦ x) X)
    (hW : IsFilteredPreBrownianReal ℱ W P) (hq : Measurable (Function.uncurry q))
    (hqb : ∃ C, ∀ t ∈ Ioo 0 T, ∀ y, |q t y| ≤ C) (hu : ContDiff ℝ 2 (Function.uncurry u))
    (hub : ∃ M, ∀ t ≤ T, ∀ y, |u t y| ≤ M)
    (hpde : ∀ t ∈ Ioo 0 T, ∀ y, deriv (fun r ↦ u r y) t + b t y * deriv (u t) y +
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
      ((ae_mem_Ioo_timeMeasure T).mono fun s hs ↦ hC s hs _)
  rw [hX.integral_exp_integral_mul_eq hW hq hqi (fun t ht y ↦ (le_abs_self _).trans (hC t ht y))
    hu.continuous.continuousOn (hu.of_le one_le_two).contDiffOn (fun t _ ↦ hu₂ t)
    hu₂c.continuousOn hM hpde]
  simp

end TauCeti.Probability
