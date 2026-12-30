/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.SDE.StrongSolution.Basic
public import TauCeti.Probability.SquaredBessel.Basic
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.MeasureTheory.Measure.WithDensity.Trim
import TauCeti.Probability.BrownianMotion.Integral.Ito.Local
import TauCeti.Probability.BrownianMotion.Integral.Ito.ProductRule
import TauCeti.Probability.Martingale.Local.Dominated
import TauCeti.Probability.Martingale.Local.Exponential
import TauCeti.Probability.Process.Indistinguishable

/-!
# Solutions of the squared Bessel equation

For `δ, x ≥ 0` and a Brownian motion `W` relative to a filtration, every solution of the
**squared Bessel equation**

`Z_t = x + δ t + ∫₀ᵗ 2 √(Z_s) dW_s`

has the squared Bessel law of dimension `δ` from `x`, in the law-level sense of
`TauCeti.Probability.IsBESQLaw`. With the uniqueness of that law
(`TauCeti.Probability.IsBESQLaw.identDistrib`), any two solutions, possibly on different probability
spaces, have the same finite-dimensional laws, although the diffusion coefficient `2 √z` is not
Lipschitz.

The square root is `Real.sqrt`, which is `0` on negative reals, so the equation makes sense before
`Z ≥ 0` is known. Nonnegativity is part of the conclusion.

## Main results

* `TauCeti.Probability.IsItoIntegral.ae_forall_nonneg_of_eq_zero_of_neg`: a process
  `x + δ t + ∫₀ᵗ H dW` with `δ, x ≥ 0`, whose integrand vanishes where the process is negative, is
  nonnegative.
* `TauCeti.Probability.IsItoIntegral.isBESQLaw_of_sde`: solutions of the squared Bessel equation
  have the squared Bessel law. `TauCeti.Probability.IsStrongSolution.isBESQLaw` is the statement for
  strong solutions.
* `TauCeti.Probability.exists_isStrongSolution_not_isBESQLaw`: the signs of `δ` and `x` matter.

## Implementation notes

*Nonnegativity.* An Itô integral does not move while its integrand vanishes. So after the last time
`s` at which `Z ≥ 0`, a negative path would satisfy `Z_t = Z_s + δ (t - s) ≥ 0`.

*Laplace transition.* Fix a level `b` and `λ > 0`, and let `φ(s) = λ / (1 + 2λ(b - s))`, so that
`φ' = 2 φ²` and `φ(b) = λ`. The product rule computes `∫ φ dI = φ I - ∫ φ' I ds`. The exponential
local martingale of `-∫ φ dI`, whose bracket is `∫ 4 φ² Z ds`, is up to time `b` a constant multiple
of `(1 + 2λ(b - t))^{-δ/2} exp(-φ(t) Z_t)`. This is bounded as `Z ≥ 0`, so its integrals over an
event known at time `a` agree at the times `a` and `b`. No moments of `Z` are needed.

## References

* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, third edition, Springer, 1999,
  Chapter XI, §1.
* T. Shiga and S. Watanabe, *Bessel diffusions as a one-parameter family of diffusion processes*,
  Z. Wahrscheinlichkeitstheorie verw. Gebiete 27 (1973), 37–46.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace TauCeti.Probability

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
  {W H I Z : ℝ≥0 → Ω → ℝ} {δ x : ℝ}

/-- **Nonnegativity of solutions.** Let `Z_t = x + δ t + I_t` for all `t` almost surely, where
`δ, x ≥ 0` and `I` is an Itô integral of an integrand `H` which vanishes almost everywhere where
`Z < 0`. Then almost every path of `Z` is nonnegative. In particular this holds for `H = 2 √Z`,
because `√z = 0` for `z ≤ 0`. -/
theorem IsItoIntegral.ae_forall_nonneg_of_eq_zero_of_neg (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hδ : 0 ≤ δ) (hx : 0 ≤ x)
    (hH : ∀ T, ∀ᵐ p ∂(timeMeasure T).prod P, Z p.1 p.2 < 0 → H p.1 p.2 = 0)
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = x + δ * t + I t ω) : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hH' : ∀ᵐ ω ∂P, ∀ n : ℕ, ∀ᵐ u ∂timeMeasure n, Z u ω < 0 → H u ω = 0 :=
    ae_all_iff.2 fun n ↦ Measure.ae_ae_snd_of_ae_prod _ _ (hH n)
  filter_upwards [hI.ae_forall_apply_eq_of_ae_eq_zero hW, hH', hZ, hI.ae_continuous,
    hI.eval_zero_ae_eq_zero] with ω hconst hHω hZω hc h0 t
  have hcZ : Continuous (Z · ω) := by
    simp only [hZω]
    fun_prop
  have hZ0 : 0 ≤ Z 0 ω := by simpa [hZω 0, h0] using hx
  by_contra! hneg
  -- the last time `s` before `t` at which the path is nonnegative
  let S := Icc 0 t ∩ (Z · ω) ⁻¹' Ici 0
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hcZ)
  obtain ⟨s, hsS, hs⟩ := hS.exists_isGreatest ⟨0, ⟨le_rfl, zero_le⟩, hZ0⟩
  have hst : s ≤ t := hsS.1.2
  obtain ⟨n, hn⟩ := exists_nat_ge t
  have hI' := hconst s t hst <| by
    filter_upwards [ae_mono (timeMeasure_mono hn) (hHω n), ae_mem_Ioc_timeMeasure t]
      with u hu hut hsu
    exact hu (not_le.1 fun h ↦ (hs ⟨⟨zero_le, hut.2⟩, h⟩).not_gt hsu)
  have h1 : 0 ≤ Z s ω := hsS.2
  have h2 : δ * s ≤ δ * t := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.2 hst) hδ
  rw [hZω] at h1 hneg
  linarith

/-! ### The Laplace transition -/

/-- The exponent `φ(s) = λ / (1 + 2λ(b - s))` of the squared Bessel transition up to the level `b`,
frozen after `b`. It solves `φ' = 2 φ²` on `[0, b]`, with `φ(b) = λ`. -/
private def laplaceExponent (lam : ℝ) (b s : ℝ≥0) : ℝ := lam / (1 + 2 * lam * (b - s : ℝ≥0))

private theorem laplaceExponent_eq (lam : ℝ) {b s : ℝ≥0} (hs : s ≤ b) :
    laplaceExponent lam b s = lam / (1 + 2 * lam * ((b : ℝ) - s)) := by
  rw [laplaceExponent, NNReal.coe_sub hs]

private theorem laplaceExponent_nonneg {lam : ℝ} (hlam : 0 < lam) (b s : ℝ≥0) :
    0 ≤ laplaceExponent lam b s := by
  unfold laplaceExponent
  positivity

private theorem continuous_laplaceExponent {lam : ℝ} (hlam : 0 < lam) (b : ℝ≥0) :
    Continuous (laplaceExponent lam b) := by
  unfold laplaceExponent
  exact continuous_const.div (by fun_prop) fun s ↦ by positivity

private theorem laplaceExponent_min (lam : ℝ) (b s : ℝ≥0) :
    laplaceExponent lam b (min b s) = laplaceExponent lam b s := by
  rcases le_total b s with h | h <;> simp [laplaceExponent, h, tsub_eq_zero_of_le]

/-- The integral of `2 φ(s)² (x + δ s)` up to a level `t ≤ b`, for `φ' = 2 φ²`. -/
private theorem integral_laplaceExponent {lam : ℝ} (hlam : 0 < lam) (δ x : ℝ) {b t : ℝ≥0}
    (ht : t ≤ b) :
    ∫ s, 2 * laplaceExponent lam b s ^ 2 * (x + δ * s) ∂timeMeasure t =
      laplaceExponent lam b t * (x + δ * t) - laplaceExponent lam b 0 * x +
        δ / 2 * (Real.log (1 + 2 * lam * ((b : ℝ) - t)) - Real.log (1 + 2 * lam * b)) := by
  have hd {r : ℝ} (hr : r ≤ b) : 0 < 1 + 2 * lam * ((b : ℝ) - r) := by
    have := mul_nonneg hlam.le (sub_nonneg.2 hr)
    linarith
  have hle : ∀ r ∈ uIcc (0 : ℝ) t, r ≤ b := fun r hr ↦ by
    rw [uIcc_of_le t.coe_nonneg] at hr
    exact hr.2.trans (NNReal.coe_le_coe.2 ht)
  have hderiv : ∀ r ∈ uIcc (0 : ℝ) t, HasDerivAt
      (fun r : ℝ ↦ lam / (1 + 2 * lam * (b - r)) * (x + δ * r) +
        δ / 2 * Real.log (1 + 2 * lam * (b - r)))
      (2 * (lam / (1 + 2 * lam * (b - r))) ^ 2 * (x + δ * r)) r := fun r hr ↦ by
    have hr0 := (hd (hle r hr)).ne'
    have h1 : HasDerivAt (fun r : ℝ ↦ 1 + 2 * lam * (b - r)) (-(2 * lam)) r := by
      simpa using (((hasDerivAt_id r).const_sub (b : ℝ)).const_mul (2 * lam)).const_add 1
    have h2 : HasDerivAt (fun r : ℝ ↦ x + δ * r) δ r := by
      simpa using ((hasDerivAt_id r).const_mul δ).const_add x
    convert (((hasDerivAt_const r lam).fun_div h1 hr0).fun_mul h2).fun_add
      ((h1.log hr0).const_mul (δ / 2)) using 1
    field_simp
    ring
  have hcongr : ∫ s, 2 * laplaceExponent lam b s ^ 2 * (x + δ * s) ∂timeMeasure t =
      ∫ s : ℝ≥0, 2 * (lam / (1 + 2 * lam * (b - (s : ℝ)))) ^ 2 * (x + δ * s) ∂timeMeasure t :=
    integral_congr_ae <| (ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ by
      simp only [laplaceExponent_eq lam (hs.2.trans ht)]
  rw [hcongr, integral_coe_timeMeasure t fun r ↦
      2 * (lam / (1 + 2 * lam * (b - r))) ^ 2 * (x + δ * r),
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv, laplaceExponent_eq lam ht,
    laplaceExponent_eq lam zero_le]
  · simp only [NNReal.coe_zero, sub_zero, mul_zero, add_zero]
    ring
  · refine ContinuousOn.intervalIntegrable fun r hr ↦ ContinuousAt.continuousWithinAt ?_
    have := (hd (hle r hr)).ne'
    fun_prop (disch := assumption)

/-- The frozen exponent is the integral of its derivative. -/
private theorem laplaceExponent_eq_add_integral {lam : ℝ} (hlam : 0 < lam) (b t : ℝ≥0) :
    laplaceExponent lam b t = laplaceExponent lam b 0 +
      ∫ s, (if s ≤ b then 2 * laplaceExponent lam b s ^ 2 else 0) ∂timeMeasure t := by
  have h := integral_laplaceExponent hlam 0 1 (min_le_left b t)
  simp only [zero_mul, add_zero, mul_one, zero_div, laplaceExponent_min] at h
  rw [integral_ite_le_timeMeasure, h]
  ring

/-- The exponent of the exponential local martingale of `-∫ φ dI`, along a path `z = x + δ t + i`
whose diffusion coefficient is `h = 2 √z`. -/
private theorem laplaceExponent_exponent_eq {lam : ℝ} (hlam : 0 < lam) {b t : ℝ≥0} (ht : t ≤ b)
    {z h i : ℝ≥0 → ℝ} (hi : Continuous i) (hz : ∀ s, z s = x + δ * s + i s) (hz0 : ∀ s, 0 ≤ z s)
    (hh : h =ᵐ[timeMeasure t] fun s ↦ 2 * √(z s)) :
    -(laplaceExponent lam b t * i t -
        ∫ s, (if s ≤ b then 2 * laplaceExponent lam b s ^ 2 else 0) * i s ∂timeMeasure t) -
        (∫ s, (laplaceExponent lam b s * h s) ^ 2 ∂timeMeasure t) / 2 =
      laplaceExponent lam b 0 * x + δ / 2 * Real.log (1 + 2 * lam * b) -
        δ / 2 * Real.log (1 + 2 * lam * ((b : ℝ) - t)) - laplaceExponent lam b t * z t := by
  have hφ := continuous_laplaceExponent hlam b
  have hint {f : ℝ≥0 → ℝ} (hf : Continuous f) : Integrable f (timeMeasure t) :=
    (hf.memLp_timeMeasure 1 t).integrable le_rfl
  have h1 : ∫ s, (if s ≤ b then 2 * laplaceExponent lam b s ^ 2 else 0) * i s ∂timeMeasure t =
      ∫ s, 2 * laplaceExponent lam b s ^ 2 * i s ∂timeMeasure t :=
    integral_congr_ae <| (ae_mem_Ioc_timeMeasure t).mono fun s hs ↦ by simp [hs.2.trans ht]
  have h2 : ∫ s, (laplaceExponent lam b s * h s) ^ 2 ∂timeMeasure t =
      2 * ∫ s, 2 * laplaceExponent lam b s ^ 2 * (x + δ * s) +
        2 * laplaceExponent lam b s ^ 2 * i s ∂timeMeasure t := by
    rw [← integral_const_mul]
    refine integral_congr_ae <| hh.mono fun s hs ↦ ?_
    simp only [hs, mul_pow, Real.sq_sqrt (hz0 s)]
    rw [hz]
    ring
  rw [h1, h2, integral_add (hint (by fun_prop)) (hint (by fun_prop)),
    integral_laplaceExponent hlam δ x ht, hz t]
  ring

private theorem one_le_laplaceDenominator {lam : ℝ} (hlam : 0 < lam) {b t : ℝ≥0} (ht : t ≤ b) :
    1 ≤ 1 + 2 * lam * ((b : ℝ) - t) := by
  have := mul_nonneg hlam.le (sub_nonneg.2 (NNReal.coe_le_coe.2 ht))
  linarith

/-- Up to the time `b`, the process `(1 + 2λ(b - t))^{-δ/2} exp(-φ(t) Z_t)` agrees, up to a constant
factor, with a continuous local martingale: the exponential local martingale of the Itô integral
of `-φ H`. -/
private theorem exists_locally_martingale_exp (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P] fun p ↦ 2 * √(Z p.1 p.2))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = x + δ * t + I t ω) (hZ0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (b : ℝ≥0) {lam : ℝ} (hlam : 0 < lam) :
    ∃ (X : ℝ≥0 → Ω → ℝ) (C : ℝ), 0 < C ∧ Locally (fun Y ↦ Martingale Y ℱ P) ℱ X P ∧
      (∀ᵐ ω ∂P, Continuous (X · ω)) ∧
      ∀ᵐ ω ∂P, ∀ t ≤ b, X t ω = C * ((1 + 2 * lam * ((b : ℝ) - t)) ^ (-(δ / 2)) *
        Real.exp (-(laplaceExponent lam b t * Z t ω))) := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hφ := continuous_laplaceExponent hlam b
  -- the Itô integral `J` of `φ H`, by the product rule
  obtain ⟨J, hJp, hJ, hJI⟩ := (hI.mul_sub_integral hW (a := fun t _ ↦ laplaceExponent lam b t)
    (a' := fun s _ ↦ if s ≤ b then 2 * laplaceExponent lam b s ^ 2 else 0)
    (StronglyAdapted.isStronglyPredictable_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ hφ)
    (.of_forall fun _ T ↦ ((((Continuous.memLp_timeMeasure
      (f := fun s ↦ 2 * laplaceExponent lam b s ^ 2) (by fun_prop) 1 T).integrable
        le_rfl).indicator (measurableSet_Iic (a := b))).congr
          (.of_forall fun s ↦ by simp only [indicator_apply, mem_Iic])))
    (.of_forall fun _ t ↦ laplaceExponent_eq_add_integral hlam b t)
    ).exists_isStronglyPredictable_indist hW.adapted
  have hJl := hJ.locallyBrownianIntegrable
  have hexp := (hJp.isStronglyProgressive.stronglyAdapted.tfae_locally_martingale_exp
    hJ.isStronglyPredictable.stronglyAdapted_integral_sq_timeMeasure hJ.ae_continuous
    hJl.ae_continuous_integral_sq_timeMeasure hJl.ae_monotone_integral_sq_timeMeasure).out 1 3
  refine ⟨fun t ω ↦ Real.exp (-1 * J t ω -
      (-1) ^ 2 / 2 * ∫ s, (laplaceExponent lam b s * H s ω) ^ 2 ∂timeMeasure t),
    Real.exp (laplaceExponent lam b 0 * x + δ / 2 * Real.log (1 + 2 * lam * b)), Real.exp_pos _,
    hexp.1 ⟨hJ.locally_martingale hW hJp.isStronglyProgressive,
      hJ.locally_martingale_sq_sub hW hJp.isStronglyProgressive⟩ (-1), ?_, ?_⟩
  · filter_upwards [hJ.ae_continuous, hJl.ae_continuous_integral_sq_timeMeasure] with ω h1 h2
    fun_prop
  · filter_upwards [hJI, hZ, hZ0, hI.ae_continuous, Measure.ae_ae_snd_of_ae_prod _ _ (hH b)]
      with ω h1 h2 h3 h4 h5 t ht
    have key := laplaceExponent_exponent_eq hlam ht (z := (Z · ω)) (h := (H · ω)) h4 h2 h3
      (ae_mono (timeMeasure_mono ht) h5)
    have hd := zero_lt_one.trans_le (one_le_laplaceDenominator hlam ht)
    simp only [h1 t, Real.rpow_def_of_pos hd, ← Real.exp_add]
    congr 1
    linarith

/-- The squared Bessel transition over an event known at time `a`, for a solution of the
equation. -/
private theorem setIntegral_exp_neg_mul_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hδ : 0 ≤ δ)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P] fun p ↦ 2 * √(Z p.1 p.2))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = x + δ * t + I t ω) (hZ0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    {a b : ℝ≥0} (hab : a ≤ b) {lam : ℝ} (hlam : 0 < lam) {A : Set Ω} (hA : MeasurableSet[ℱ a] A) :
    ∫ ω in A, Real.exp (-(lam * Z b ω)) ∂P =
      (1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2)) *
        ∫ ω in A, Real.exp (-(lam / (1 + 2 * lam * ((b : ℝ) - a)) * Z a ω)) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  obtain ⟨X, C, hC, hX, hXc, hXZ⟩ := exists_locally_martingale_exp hW hI hH hZ hZ0 b hlam
  -- the local martingale is bounded by `C` up to time `b`, so optional sampling applies
  have key := hX.setIntegral_stoppedValue_eq_of_dominated
    (hXc.mono fun _ h ↦ h.isRightContinuous) (isStoppingTime_const ℱ a) (isStoppingTime_const ℱ b)
    (.of_forall fun _ ↦ WithTop.coe_le_coe.2 hab) (.of_forall fun _ ↦ WithTop.coe_ne_top)
    (integrable_const C) (by
      filter_upwards [hXZ, hZ0] with ω h1 h2 t ht
      have ht := WithTop.coe_le_coe.1 ht
      have hd := one_le_laplaceDenominator hlam ht
      have hr := Real.rpow_nonneg (zero_le_one.trans hd) (-(δ / 2))
      rw [h1 t ht, Real.norm_of_nonneg (mul_nonneg hC.le (mul_nonneg hr (Real.exp_pos _).le))]
      refine mul_le_of_le_one_right hC.le ((mul_le_of_le_one_right hr ?_).trans
        (Real.rpow_le_one_of_one_le_of_nonpos hd (by linarith)))
      exact Real.exp_le_one_iff.2 (neg_nonpos.2
        (mul_nonneg (laplaceExponent_nonneg hlam b t) (h2 t))))
    (A := A) (by rwa [IsStoppingTime.measurableSpace_const])
  simp only [stoppedValue_const] at key
  have hset {t : ℝ≥0} (ht : t ≤ b) : ∫ ω in A, X t ω ∂P =
      C * ((1 + 2 * lam * ((b : ℝ) - t)) ^ (-(δ / 2)) *
        ∫ ω in A, Real.exp (-(laplaceExponent lam b t * Z t ω)) ∂P) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (ae_restrict_of_ae (hXZ.mono fun ω h ↦ h t ht))
  rw [hset hab, hset le_rfl] at key
  simpa [laplaceExponent_eq lam hab, laplaceExponent_eq lam le_rfl] using
    (mul_left_cancel₀ hC.ne' key).symm

/-- The squared Bessel transition against functionals of the past path, for an adapted solution of
the equation. -/
private theorem lintegral_mul_exp_neg_mul_eq (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hδ : 0 ≤ δ) (hZa : StronglyAdapted ℱ Z)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P] fun p ↦ 2 * √(Z p.1 p.2))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = x + δ * t + I t ω) (hZ0 : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    {a b : ℝ≥0} (hab : a ≤ b) {lam : ℝ} (hlam : 0 < lam)
    {G : (Iic a → ℝ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ ω, G (fun c : Iic a ↦ Z c ω) * ENNReal.ofReal (Real.exp (-(lam * Z b ω))) ∂P =
      ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2))) *
        ∫⁻ ω, G (fun c : Iic a ↦ Z c ω) *
          ENNReal.ofReal (Real.exp (-(lam / (1 + 2 * lam * ((b : ℝ) - a)) * Z a ω))) ∂P := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hd := zero_lt_one.trans_le (one_le_laplaceDenominator hlam hab)
  have hZm (t : ℝ≥0) : Measurable (Z t) := ((hZa t).mono (ℱ.le t)).measurable
  have hGm : Measurable[ℱ a] fun ω ↦ G fun c : Iic a ↦ Z c ω :=
    hG.comp <| @Measurable.of_eval _ _ _ (ℱ a) _ _ fun c ↦
      ((hZa c).mono (ℱ.mono c.property)).measurable
  have hset {c : ℝ} (hc : 0 ≤ c) (t : ℝ≥0) (A : Set Ω) :
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(c * Z t ω))) ∂P =
        ENNReal.ofReal (∫ ω in A, Real.exp (-(c * Z t ω)) ∂P) := by
    refine (ofReal_integral_eq_lintegral_ofReal ?_ (.of_forall fun _ ↦ (Real.exp_pos _).le)).symm
    exact (TauCeti.MeasureTheory.integrable_exp_neg_of_ae_nonneg
      ((hZm t).const_mul c).aemeasurable (hZ0.mono fun ω h ↦ mul_nonneg hc (h t))).integrableOn
  have hmain (A : Set Ω) (hA : MeasurableSet[ℱ a] A) :
      ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-(lam * Z b ω))) ∂P =
        ∫⁻ ω in A, ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2))) *
          ENNReal.ofReal (Real.exp (-(lam / (1 + 2 * lam * ((b : ℝ) - a)) * Z a ω))) ∂P := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hset hlam.le, hset (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      setIntegral_exp_neg_mul_eq hW hI hδ hH hZ hZ0 hab hlam hA]
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [mul_left_comm (ENNReal.ofReal ((1 + 2 * lam * ((b : ℝ) - a)) ^ (-(δ / 2))))]
  exact le_antisymm
    (lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (ℱ.le a) (by fun_prop)
      (by fun_prop) hGm fun A hA ↦ (hmain A hA).le)
    (lintegral_mul_le_lintegral_mul_of_forall_setLIntegral_le (ℱ.le a) (by fun_prop)
      (by fun_prop) hGm fun A hA ↦ (hmain A hA).ge)

/-- **Solutions of the squared Bessel equation have the squared Bessel law.** Let `δ ≥ 0`, `x ≥ 0`
and let `W` be a pre-Brownian motion relative to a filtration. If almost surely
`Z_t = x + δ t + ∫₀ᵗ 2 √(Z_s) dW_s` for all `t`, then `Z` has the squared Bessel law of dimension
`δ` from `x` on the horizon `∞`; in particular `Z` is nonnegative. The integral is the Itô integral
`I` of a predictable process `H` equal to `2 √Z` almost everywhere on every finite horizon.

No moments of `Z` are assumed, and `Z` need not be adapted: it is indistinguishable from an adapted
process. For `δ < 0` or `x < 0` the conclusion can fail, see
`TauCeti.Probability.exists_isStrongSolution_not_isBESQLaw`. -/
theorem IsItoIntegral.isBESQLaw_of_sde (hW : IsFilteredPreBrownianReal ℱ W P)
    (hI : IsItoIntegral ℱ P W H I) (hδ : 0 ≤ δ) (hx : 0 ≤ x)
    (hH : ∀ T, Function.uncurry H =ᵐ[(timeMeasure T).prod P]
      Function.uncurry fun t ω ↦ 2 * √(Z t ω))
    (hZ : ∀ᵐ ω ∂P, ∀ t, Z t ω = x + δ * t + I t ω) : IsBESQLaw P δ x ⊤ Z := by
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  -- an adapted version of the solution
  obtain ⟨V, hVp, hV, hVI⟩ := hI.exists_isStronglyPredictable_indist hW.adapted
  let Y (t : ℝ≥0) (ω : Ω) : ℝ := x + δ * t + V t ω
  have hYa : StronglyAdapted ℱ Y := fun t ↦
    stronglyMeasurable_const.add (hVp.isStronglyProgressive.stronglyAdapted t)
  have hYZ : Y ≡ᵐ[P] Z := by
    filter_upwards [hVI, hZ] with ω h1 h2 t
    simp only [Y, h1 t, h2 t]
  have hHY (T : ℝ≥0) : Function.uncurry H =ᵐ[(timeMeasure T).prod P] fun p ↦ 2 * √(Y p.1 p.2) :=
    (hH T).trans <| (hYZ.uncurry_ae_eq_prod (timeMeasure T)).mono fun p hp ↦ by
      simp only [Function.uncurry] at hp ⊢
      rw [hp]
  have hY0 := hV.ae_forall_nonneg_of_eq_zero_of_neg hW hδ hx (Z := Y)
    (fun T ↦ (hHY T).mono fun p hp h ↦ by
      simpa [Function.uncurry, Real.sqrt_eq_zero_of_nonpos h.le] using hp)
    (.of_forall fun _ _ ↦ rfl)
  refine IsBESQLaw.congr (Z := Y) ?_ (hYZ.mono fun ω h t _ ↦ h t)
  exact {
    aemeasurable := fun t _ ↦ ((hYa t).mono (ℱ.le t)).measurable.aemeasurable
    ae_continuousOn := hV.ae_continuous.mono fun ω h ↦ Continuous.continuousOn (by fun_prop)
    ae_nonneg := fun t _ ↦ hY0.mono fun ω h ↦ h t
    ae_eq_start := hV.eval_zero_ae_eq_zero.mono fun ω h ↦ by simp [Y, h]
    lintegral_mul_exp := fun a b hab _ lam hlam G hG ↦ lintegral_mul_exp_neg_mul_eq hW hV hδ hYa
      hHY (.of_forall fun _ _ ↦ rfl) hY0 hab hlam hG }

/-- A strong solution of the squared Bessel equation `dZ = δ dt + 2 √Z dW`, `Z 0 = x`, with
`δ, x ≥ 0`, has the squared Bessel law of dimension `δ` from `x` on the horizon `∞`. -/
theorem IsStrongSolution.isBESQLaw (hZ : IsStrongSolution ℱ P W (fun _ _ ↦ δ)
      (fun _ z ↦ 2 * √z) (fun _ ↦ x) Z) (hW : IsFilteredPreBrownianReal ℱ W P)
    (hδ : 0 ≤ δ) (hx : 0 ≤ x) : IsBESQLaw P δ x ⊤ Z := by
  obtain ⟨H, I, hI, hH, heq⟩ := hZ.exists_isItoIntegral
  refine hI.isBESQLaw_of_sde hW hδ hx (fun T ↦ (hH T).symm) (heq.mono fun ω h t ↦ ?_)
  simp [h t, measureReal_def, mul_comm]

/-- The conditions `δ ≥ 0` and `x ≥ 0` in `TauCeti.Probability.IsStrongSolution.isBESQLaw` are
needed: if `δ, x ≤ 0` are not both zero, then `Z_t = x + δ t` solves the squared Bessel equation,
since `√z = 0` for `z ≤ 0`, and it is negative at positive times. -/
theorem exists_isStrongSolution_not_isBESQLaw [NeZero P] (hδ : δ ≤ 0) (hx : x ≤ 0)
    (h : δ < 0 ∨ x < 0) : ∃ Z, IsStrongSolution ℱ P W (fun _ _ ↦ δ) (fun _ z ↦ 2 * √z)
      (fun _ ↦ x) Z ∧ ¬ IsBESQLaw P δ x ⊤ Z := by
  have hle (t : ℝ≥0) : x + δ * t ≤ 0 :=
    add_nonpos hx (mul_nonpos_of_nonpos_of_nonneg hδ t.coe_nonneg)
  refine ⟨fun t _ ↦ x + δ * t, ⟨measurable_const, by fun_prop, ?_, .of_forall fun _ ↦ by fun_prop,
    .of_forall fun _ _ ↦ integrable_const _, 0, 0, .zero, fun T ↦ .of_forall fun p ↦ ?_,
    .of_forall fun _ t ↦ ?_⟩, fun hB ↦ ?_⟩
  · exact StronglyAdapted.isStronglyProgressive_of_continuous (fun _ ↦ stronglyMeasurable_const)
      fun _ ↦ by fun_prop
  · simp [Function.uncurry, Real.sqrt_eq_zero_of_nonpos (hle _)]
  · simp [measureReal_def, mul_comm]
  · obtain ⟨_, hω⟩ := (hB.ae_nonneg 1 le_top).exists
    simp only [NNReal.coe_one, mul_one] at hω
    rcases h with h | h <;> linarith

end TauCeti.Probability
