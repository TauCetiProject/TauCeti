/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import TauCeti.Analysis.Convex.ContinuousFDeriv
import TauCeti.Analysis.Fourier.VanDerCorput
import TauCeti.Analysis.SpecialFunctions.Gamma.EulerIntegralForms

/-!
# Stationary phase at an endpoint: the leading term

Let `φ` be a real phase on `(0, b)` with a nondecreasing derivative and with `φ(x)/x^μ → c` as
`x → 0+`, where `μ > 1` and `c > 0`. Then, as `t → +∞`,

`t^{1/μ} ∫₀^b e^{itφ(x)} dx → c^{-1/μ} Γ(1 + 1/μ) e^{πi/(2μ)}`.

So the leading term comes from the endpoint `0`, where the phase is stationary; for `μ = 2` this
is a half of the usual contribution of a nondegenerate stationary point, and for `μ = 3` it is the
contribution of a cubic one. The other endpoint contributes `O(1/t)`.

In the proof the substitution `x = t^{-1/μ} s` turns the integral over `[0, t^{-1/μ} R]` into one
that converges to `∫₀^R e^{ics^μ} ds` for every fixed `R`, by dominated convergence. The rest of
the integral, multiplied by `t^{1/μ}`, is at most `4/(c R^{μ-1})` by van der Corput's lemma for the
first derivative, for all large `t`. The model integral `∫₀^∞ e^{is^μ} ds` converges only
conditionally. Its value is the limit of Euler's integral `∫₀^∞ e^{-(ε - i)s^μ} ds` as `ε → 0+`,
again because van der Corput's lemma bounds the tails uniformly in `ε`.

## Main results

* `TauCeti.norm_integral_cexp_rpow_mul_I_sub_le`: `∫₀^R e^{is^μ} ds` differs from
  `Γ(1 + 1/μ) e^{πi/(2μ)}` by at most `2/(μ R^{μ-1})`, for `μ ≥ 1` and `R > 0`.
* `TauCeti.tendsto_integral_cexp_rpow_mul_I`, `TauCeti.tendsto_integral_cexp_mul_rpow_mul_I`: the
  value of the model integral as a limit, without and with a coefficient `c > 0` in the phase.
* `TauCeti.norm_integral_cexp_neg_mul_rpow_le`: the bound for the tails, with damping.
* `TauCeti.tendsto_rpow_mul_integral_cexp_of_tendsto_div_rpow`: the leading term of stationary
  phase at an endpoint.

## References

* F. W. J. Olver, *Asymptotics and Special Functions*, Academic Press, 1974, Ch. 3, §13.
* R. Wong, *Asymptotic Approximations of Integrals*, SIAM, 2001, Ch. II, §3.

The case `μ = 3` for a phase of class `C²` is in B. Braams, `lean-DLMF`,
<https://github.com/bjbraams/lean-DLMF>, file
`DLMFMathlib/Analysis/Asymptotics/StationaryPhase.lean` (`Complex.StationaryPhase.tendsto_cubic`).
The proof here is different.
-/

public section

open Complex Filter MeasureTheory Set

open scoped Real Topology

namespace TauCeti

variable {μ : ℝ}

/-! ### The model integral -/

/-- **Tails of the damped model integral.** For `μ ≥ 1`, `ε ≥ 0` and `0 < R ≤ S`, the integral
`∫_R^S e^{-(ε - i)x^μ} dx` is at most `2/(μ R^{μ-1})` in norm, uniformly in the damping `ε`. -/
theorem norm_integral_cexp_neg_mul_rpow_le (hμ : 1 ≤ μ) {ε R S : ℝ} (hε : 0 ≤ ε)
    (hR : 0 < R) (hRS : R ≤ S) :
    ‖∫ x in R..S, cexp (-(ε - I) * (x ^ μ : ℝ))‖ ≤ 2 / (μ * R ^ (μ - 1)) := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hpos : ∀ x ∈ Icc R S, 0 < x := fun x hx ↦ hR.trans_le hx.1
  set d : ℝ → ℝ := fun x ↦ Real.exp (-ε * x ^ μ)
  set d' : ℝ → ℝ := fun x ↦ Real.exp (-ε * x ^ μ) * (-ε * (μ * x ^ (μ - 1)))
  have hd (x : ℝ) : HasDerivAt d (d' x) x :=
    ((Real.hasDerivAt_rpow_const (.inr hμ)).const_mul (-ε)).exp
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt
  have hd'c : Continuous d' := by
    have := Real.continuous_rpow_const (sub_nonneg.2 hμ)
    exact hdc.mul (by fun_prop)
  have hd'0 : ∀ x ∈ Icc R S, d' x ≤ 0 := fun x hx ↦ by
    have := Real.rpow_nonneg (hpos x hx).le (μ - 1)
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
      (by rw [neg_mul]; exact neg_nonpos.2 (by positivity))
  have hvar : ‖(d S : ℂ)‖ + ∫ x in R..S, ‖(d' x : ℂ)‖ ≤ 1 := by
    have h : ∫ x in R..S, ‖(d' x : ℂ)‖ = ∫ x in R..S, -d' x :=
      intervalIntegral.integral_congr fun x hx ↦ by
        rw [uIcc_of_le hRS] at hx
        simp only [norm_real, Real.norm_of_nonpos (hd'0 x hx)]
    rw [h, intervalIntegral.integral_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hd x) (hd'c.intervalIntegrable _ _), norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    have : d R ≤ 1 := Real.exp_le_one_iff.2
      (by rw [neg_mul]; exact neg_nonpos.2 (mul_nonneg hε (Real.rpow_nonneg hR.le _)))
    linarith
  have hmono : MonotoneOn (fun x : ℝ ↦ μ * x ^ (μ - 1)) (Icc R S) := fun x hx y _ hxy ↦
    mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (hpos x hx).le hxy (sub_nonneg.2 hμ)) hμ0.le
  have key := norm_integral_mul_cexp_le_of_le_abs_deriv (t := 1) (μ := μ * R ^ (μ - 1))
    (φ := fun x ↦ x ^ μ) (ψ := fun x ↦ d x) (ψ' := fun x ↦ d' x) hRS one_ne_zero (by positivity)
    (fun x _ ↦ (Real.hasDerivAt_rpow_const (.inr hμ)).hasDerivWithinAt)
    (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.2 hμ))).continuousOn
    (.inl hmono)
    (fun x hx ↦ (hmono (left_mem_Icc.2 hRS) hx hx.1).trans (le_abs_self _))
    (continuous_ofReal.comp hdc).continuousOn (fun x _ ↦ (hd x).ofReal_comp)
    ((continuous_ofReal.comp hd'c).intervalIntegrable _ _)
  have hint : ∫ x in R..S, cexp (-(ε - I) * (x ^ μ : ℝ)) =
      ∫ x in R..S, (d x : ℂ) * cexp ((1 : ℝ) * (x ^ μ : ℝ) * I) :=
    intervalIntegral.integral_congr fun x _ ↦ by
      simp only [d]
      rw [ofReal_exp, ← Complex.exp_add]
      congr 1
      push_cast
      ring
  rw [hint]
  refine key.trans ?_
  rw [abs_one, one_mul]
  exact mul_le_of_le_one_right (by positivity) hvar

/-- Euler's value of the damped model integral over `[0, ∞)` converges as the damping tends to
`0`. -/
private theorem tendsto_Gamma_mul_sub_I_cpow (μ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (Gamma (1 + 1 / μ) * (ε - I) ^ (-(1 / μ : ℂ)) : ℂ)) (𝓝[>] 0)
      (𝓝 (Real.Gamma (1 + 1 / μ) * cexp ((π / (2 * μ) : ℝ) * I))) := by
  have hval : (-I) ^ (-(1 / μ : ℂ)) = cexp ((π / (2 * μ) : ℝ) * I) := by
    rw [cpow_def_of_ne_zero (neg_ne_zero.2 I_ne_zero), log_neg_I]
    congr 1
    push_cast
    ring
  have hc : ContinuousAt (fun ε : ℝ ↦ (Gamma (1 + 1 / μ) * (ε - I) ^ (-(1 / μ : ℂ)) : ℂ)) 0 := by
    refine continuousAt_const.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_)
    simp [mem_slitPlane_iff]
  have h := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  rw [ofReal_zero, zero_sub, hval] at h
  rwa [← Gamma_ofReal, ofReal_add, ofReal_one, ofReal_div, ofReal_one]

/-- **The model integral of stationary phase, with an error bound.** For `μ ≥ 1` and `R > 0`, the
integral `∫₀^R e^{is^μ} ds` differs from `Γ(1 + 1/μ) e^{πi/(2μ)}` by at most `2/(μ R^{μ-1})`. -/
theorem norm_integral_cexp_rpow_mul_I_sub_le (hμ : 1 ≤ μ) {R : ℝ} (hR : 0 < R) :
    ‖(∫ x in (0 : ℝ)..R, cexp ((x ^ μ : ℝ) * I)) -
      Real.Gamma (1 + 1 / μ) * cexp ((π / (2 * μ) : ℝ) * I)‖ ≤ 2 / (μ * R ^ (μ - 1)) := by
  have hμ0 : 0 < μ := one_pos.trans_le hμ
  have hcont : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.1 - I) * (p.2 ^ μ : ℝ)) := by
    have := (Real.continuous_rpow_const hμ0.le).comp (continuous_snd (X := ℝ) (Y := ℝ))
    fun_prop
  -- The damped integrals, over `[0, R]` and over `[0, ∞)`, converge as the damping tends to `0`.
  have h1 : Tendsto (fun ε : ℝ ↦ ∫ x in (0 : ℝ)..R, cexp (-(ε - I) * (x ^ μ : ℝ))) (𝓝[>] 0)
      (𝓝 (∫ x in (0 : ℝ)..R, cexp ((x ^ μ : ℝ) * I))) := by
    have h := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (μ := volume) (f := fun (ε x : ℝ) ↦ cexp (-(ε - I) * (x ^ μ : ℝ))) hcont 0 R).tendsto 0
    simp only [ofReal_zero, zero_sub, neg_neg, mul_comm I] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto (h1.sub (tendsto_Gamma_mul_sub_I_cpow μ)).norm ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  -- For positive damping, the difference is a tail of an absolutely convergent integral.
  have hre : 0 < (ε - I : ℂ).re := by simpa using hε
  have hJ : ∫ x in Ioi (0 : ℝ), cexp (-(ε - I) * (x ^ μ : ℝ)) =
      Gamma (1 + 1 / μ) * (ε - I) ^ (-(1 / μ : ℂ)) := by
    have h := integral_Ioi_exp_neg_mul_rpow hμ0 (ν := 1) one_pos hre
    simp only [sub_self, cpow_zero, mul_one] at h
    rw [add_comm (1 : ℂ), Gamma_add_one _ (by simpa using hμ0.ne'), ← h]
    refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
    simp only [ofReal_cpow hx.le]
  have hint : IntegrableOn (fun x : ℝ ↦ cexp (-(ε - I) * (x ^ μ : ℝ))) (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 0) (by norm_num) hμ0 hε
    refine h.mono' (hcont.comp (Continuous.prodMk_right ε)).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    rw [Real.rpow_zero, one_mul, norm_exp]
    simp
  have hT := (intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id).const_sub
    (∫ x in (0 : ℝ)..R, cexp (-(ε - I) * (x ^ μ : ℝ)))
  rw [hJ] at hT
  refine le_of_tendsto hT.norm ?_
  filter_upwards [eventually_ge_atTop R] with S hRS
  have hii (a b : ℝ) : IntervalIntegrable (fun x : ℝ ↦ cexp (-(ε - I) * (x ^ μ : ℝ))) volume a b :=
    (hcont.comp (Continuous.prodMk_right ε)).intervalIntegrable a b
  rw [id_eq, norm_sub_rev, intervalIntegral.integral_interval_sub_left (hii _ _) (hii _ _)]
  exact norm_integral_cexp_neg_mul_rpow_le hμ hε.le hR hRS

/-- **The model integral of stationary phase.** For `μ > 1`, `∫₀^R e^{is^μ} ds` tends to
`Γ(1 + 1/μ) e^{πi/(2μ)}` as `R → ∞`. -/
theorem tendsto_integral_cexp_rpow_mul_I (hμ : 1 < μ) :
    Tendsto (fun R : ℝ ↦ ∫ x in (0 : ℝ)..R, cexp ((x ^ μ : ℝ) * I)) atTop
      (𝓝 (Real.Gamma (1 + 1 / μ) * cexp ((π / (2 * μ) : ℝ) * I))) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ((eventually_gt_atTop 0).mono fun R hR ↦
    norm_integral_cexp_rpow_mul_I_sub_le hμ.le hR) ?_
  exact ((tendsto_rpow_atTop (sub_pos.2 hμ)).const_mul_atTop (one_pos.trans hμ)).const_div_atTop 2

/-- **The model integral with a coefficient in the phase.** For `μ > 1` and `c > 0`,
`∫₀^R e^{ics^μ} ds` tends to `c^{-1/μ} Γ(1 + 1/μ) e^{πi/(2μ)}` as `R → ∞`. -/
theorem tendsto_integral_cexp_mul_rpow_mul_I {c : ℝ} (hμ : 1 < μ) (hc : 0 < c) :
    Tendsto (fun R : ℝ ↦ ∫ s in (0 : ℝ)..R, cexp ((c * s ^ μ : ℝ) * I)) atTop
      (𝓝 ((c ^ (-(1 / μ)) : ℝ) *
        (Real.Gamma (1 + 1 / μ) * cexp ((π / (2 * μ) : ℝ) * I)))) := by
  have hμ0 : 0 < μ := one_pos.trans hμ
  have hcμ : 0 < c ^ (1 / μ) := Real.rpow_pos_of_pos hc _
  refine (((tendsto_integral_cexp_rpow_mul_I hμ).comp
    (tendsto_id.const_mul_atTop hcμ)).const_mul _).congr' ?_
  filter_upwards [eventually_ge_atTop 0] with R hR
  have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := R)
    (fun x : ℝ ↦ cexp ((x ^ μ : ℝ) * I)) (c ^ (1 / μ))
  rw [mul_zero] at h
  rw [Function.comp_apply, id_eq, ← h, real_smul, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add hc,
    neg_add_cancel, Real.rpow_zero, ofReal_one, one_mul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le hR] at hs
  simp only [Real.mul_rpow hcμ.le hs.1, ← Real.rpow_mul hc.le, one_div_mul_cancel hμ0.ne',
    Real.rpow_one]

/-! ### A general phase -/

section Phase

variable {φ φ' : ℝ → ℝ} {b c : ℝ}

private theorem intervalIntegrable_cexp_phase (hφ : ContinuousOn φ (Ioo 0 b)) (t : ℝ) {A B : ℝ}
    (hA : 0 ≤ A) (hAB : A ≤ B) (hB : B ≤ b) :
    IntervalIntegrable (fun x ↦ cexp (t * φ x * I)) volume A B := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hAB]
  have hsub : Ioo A B ⊆ Ioo 0 b := Ioo_subset_Ioo hA hB
  refine Integrable.of_bound (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) 1
    (.of_forall fun x ↦ ?_)
  · have := hφ.mono hsub
    fun_prop
  · rw [← ofReal_mul, norm_exp_ofReal_mul_I]

/-- Van der Corput's bound for the part of the integral away from the stationary point. -/
private theorem norm_integral_cexp_phase_le (hφ : ∀ x ∈ Ioo 0 b, HasDerivAt φ (φ' x) x)
    (hφ' : MonotoneOn φ' (Ioo 0 b)) (h0 : Tendsto φ (𝓝[>] 0) (𝓝 0)) (hc : 0 < c) {A t : ℝ}
    (ht : 0 < t) (hA : A ∈ Ioo 0 b) (hcA : c * A ^ μ ≤ φ A) :
    ‖∫ x in A..b, cexp (t * φ x * I)‖ ≤ 2 / (t * (c * A ^ (μ - 1))) := by
  have hφc : ContinuousOn φ (Ioo 0 b) := fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have hconv : ConvexOn ℝ (Ioo 0 b) φ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ioo 0 b) hφc ?_ ?_ <;> rw [interior_Ioo]
    · exact fun x hx ↦ (hφ x hx).differentiableAt.differentiableWithinAt
    · exact hφ'.congr fun x hx ↦ (hφ x hx).deriv.symm
  have hφ'c : ContinuousOn φ' (Ioo 0 b) := by
    have h := hconv.continuousOn_fderiv isOpen_Ioo
      fun x hx ↦ (hφ x hx).differentiableAt.differentiableWithinAt
    refine (h.clm_apply (continuousOn_const (c := 1))).congr fun x hx ↦ ?_
    simp only [fderiv_apply_one_eq_deriv, (hφ x hx).deriv]
  have hlow : c * A ^ (μ - 1) ≤ φ' A := by
    rw [Real.rpow_sub_one hA.1.ne', ← mul_div_assoc, div_le_iff₀ hA.1]
    -- By convexity `φ A - φ y ≤ (A - y) φ'(A)` for `0 < y < A`; let `y → 0+`.
    refine hcA.trans (le_of_tendsto_of_tendsto (b := 𝓝[>] 0) (f := fun y ↦ φ A - φ y)
      (g := fun y ↦ φ' A * (A - y)) (by simpa using h0.const_sub (φ A)) ?_ ?_)
    · have : ContinuousAt (fun y ↦ φ' A * (A - y)) 0 := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hA.1] with y hy
      have h := hconv.slope_le_of_hasDerivAt ⟨hy.1, hy.2.trans hA.2⟩ hA hy.2 (hφ A hA)
      rwa [slope_def_field, div_le_iff₀ (sub_pos.2 hy.2)] at h
  have hm : 0 < c * A ^ (μ - 1) := mul_pos hc (Real.rpow_pos_of_pos hA.1 _)
  have hlim : Tendsto (fun B ↦ ∫ x in A..B, cexp (t * φ x * I)) (𝓝[Ioo A b] b)
      (𝓝 (∫ x in A..b, cexp (t * φ x * I))) := by
    have h := intervalIntegral.continuousOn_primitive_interval'
      (intervalIntegrable_cexp_phase hφc t hA.1.le hA.2.le le_rfl) left_mem_uIcc
    rw [uIcc_of_le hA.2.le] at h
    exact (h b (right_mem_Icc.2 hA.2.le)).mono_left (nhdsWithin_mono _ Ioo_subset_Icc_self)
  have : (𝓝[Ioo A b] b).NeBot := right_nhdsWithin_Ioo_neBot hA.2
  refine le_of_tendsto hlim.norm ?_
  filter_upwards [self_mem_nhdsWithin] with B hB
  have hsub : Icc A B ⊆ Ioo 0 b := Icc_subset_Ioo hA.1 hB.2
  have h := norm_integral_cexp_le_of_le_abs_deriv hB.1.le ht.ne' hm
    (fun x hx ↦ (hφ x (hsub hx)).hasDerivWithinAt) (hφ'c.mono hsub) (.inl (hφ'.mono hsub))
    fun x hx ↦ (hlow.trans (hφ' hA (hsub hx) hx.1)).trans (le_abs_self _)
  rwa [abs_of_pos ht] at h

/-- The rescaled points `t^{-1/μ} s` tend to `0` from the right as `t → +∞`. -/
private theorem tendsto_rpow_neg_mul_nhdsGT (hμ : 0 < μ) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun t : ℝ ↦ t ^ (-(1 / μ)) * s) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.2
    ⟨by simpa using (tendsto_rpow_neg_atTop (one_div_pos.2 hμ)).mul_const s,
    (eventually_gt_atTop 0).mono fun t ht ↦ mul_pos (Real.rpow_pos_of_pos ht _) hs⟩

/-- The part of the integral near the stationary point, after rescaling. -/
private theorem tendsto_rpow_mul_integral_cexp_head (hμ : 0 < μ) (hb : 0 < b)
    (hφ : ContinuousOn φ (Ioo 0 b)) (hlim : Tendsto (fun x ↦ φ x / x ^ μ) (𝓝[>] 0) (𝓝 c))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun t : ℝ ↦ ((t ^ (1 / μ) : ℝ) : ℂ) *
      ∫ x in (0 : ℝ)..t ^ (-(1 / μ)) * R, cexp (t * φ x * I)) atTop
      (𝓝 (∫ s in (0 : ℝ)..R, cexp ((c * s ^ μ : ℝ) * I))) := by
  have hscale : (fun t : ℝ ↦ ∫ s in (0 : ℝ)..R, cexp (t * φ (t ^ (-(1 / μ)) * s) * I)) =ᶠ[atTop]
      fun t : ℝ ↦ ((t ^ (1 / μ) : ℝ) : ℂ) *
        ∫ x in (0 : ℝ)..t ^ (-(1 / μ)) * R, cexp (t * φ x * I) := by
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := R)
      (fun x ↦ cexp (t * φ x * I)) (t ^ (-(1 / μ)))
    rw [mul_zero] at h
    rw [← h, real_smul, ← mul_assoc, ← ofReal_mul, ← Real.rpow_add ht, add_neg_cancel,
      Real.rpow_zero, ofReal_one, one_mul]
  refine Tendsto.congr' hscale ?_
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1) ?_
    (.of_forall fun t ↦ .of_forall fun s _ ↦ ?_) intervalIntegrable_const
    (.of_forall fun s hs ↦ ?_)
  · filter_upwards [(tendsto_rpow_neg_mul_nhdsGT hμ hR).eventually (Ioo_mem_nhdsGT hb),
      eventually_gt_atTop 0] with t htR ht
    rw [uIoc_of_le hR.le]
    have hmaps : MapsTo (fun s ↦ t ^ (-(1 / μ)) * s) (Ioc 0 R) (Ioo 0 b) := fun s hs ↦
      ⟨mul_pos (Real.rpow_pos_of_pos ht _) hs.1,
        (mul_le_mul_of_nonneg_left hs.2 (Real.rpow_nonneg ht.le _)).trans_lt htR.2⟩
    have := hφ.comp (by fun_prop) hmaps
    exact ContinuousOn.aestronglyMeasurable (by fun_prop) measurableSet_Ioc
  · rw [← ofReal_mul, norm_exp_ofReal_mul_I]
  · rw [uIoc_of_le hR.le] at hs
    have h := (hlim.comp (tendsto_rpow_neg_mul_nhdsGT hμ hs.1)).mul_const (s ^ μ)
    have hexp := ((by fun_prop : Continuous fun y : ℝ ↦ cexp (y * I)).tendsto (c * s ^ μ)).comp h
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have hts : (t ^ (-(1 / μ)) * s) ^ μ = t⁻¹ * s ^ μ := by
      rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hs.1.le, ← Real.rpow_mul ht.le, neg_mul,
        one_div_mul_cancel hμ.ne', Real.rpow_neg_one]
    have hsμ : s ^ μ ≠ 0 := (Real.rpow_pos_of_pos hs.1 μ).ne'
    simp only [Function.comp_apply, hts]
    rw [← ofReal_mul]
    congr 3
    field_simp

/-- The powers of `t` in van der Corput's bound at the rescaled point `t^{-1/μ} R`. -/
private theorem mul_rpow_neg_one_div_rpow_sub_one (hμ : μ ≠ 0) {t : ℝ} (ht : 0 < t) :
    t * (t ^ (-(1 / μ))) ^ (μ - 1) = t ^ (1 / μ) := by
  nth_rewrite 1 [← Real.rpow_one t]
  rw [← Real.rpow_mul ht.le, ← Real.rpow_add ht]
  congr 1
  field_simp
  ring

/-- **Stationary phase at an endpoint, leading term.** Let `φ` have the nondecreasing derivative
`φ'` on `(0, b)`, and let `φ(x)/x^μ → c` as `x → 0+`, with `μ > 1` and `c > 0`. Then
`t^{1/μ} ∫₀^b e^{itφ(x)} dx → c^{-1/μ} Γ(1 + 1/μ) e^{πi/(2μ)}` as `t → +∞`. -/
theorem tendsto_rpow_mul_integral_cexp_of_tendsto_div_rpow (hμ : 1 < μ) (hb : 0 < b) (hc : 0 < c)
    (hφ : ∀ x ∈ Ioo 0 b, HasDerivAt φ (φ' x) x) (hφ' : MonotoneOn φ' (Ioo 0 b))
    (hlim : Tendsto (fun x ↦ φ x / x ^ μ) (𝓝[>] 0) (𝓝 c)) :
    Tendsto (fun t : ℝ ↦ ((t ^ (1 / μ) : ℝ) : ℂ) * ∫ x in (0 : ℝ)..b, cexp (t * φ x * I)) atTop
      (𝓝 ((c ^ (-(1 / μ)) : ℝ) *
        (Real.Gamma (1 + 1 / μ) * cexp ((π / (2 * μ) : ℝ) * I)))) := by
  have hμ0 : 0 < μ := one_pos.trans hμ
  have hφc : ContinuousOn φ (Ioo 0 b) := fun x hx ↦ (hφ x hx).continuousAt.continuousWithinAt
  have h0 : Tendsto φ (𝓝[>] 0) (𝓝 0) := by
    have h := hlim.mul (((Real.continuous_rpow_const hμ0.le).tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0)))
    rw [Real.zero_rpow hμ0.ne', mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact div_mul_cancel₀ _ (Real.rpow_pos_of_pos hx μ).ne'
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose `R` so large that the tail and the error of the model integral are small.
  have htail : Tendsto (fun R : ℝ ↦ 2 / (c / 2 * R ^ (μ - 1))) atTop (𝓝 0) :=
    ((tendsto_rpow_atTop (sub_pos.2 hμ)).const_mul_atTop (half_pos hc)).const_div_atTop 2
  obtain ⟨R, hR, hRtail, hRmodel⟩ := ((eventually_gt_atTop 0).and
    ((htail.eventually_lt_const (by positivity : 0 < ε / 3)).and
      (Metric.tendsto_nhds.1 (tendsto_integral_cexp_mul_rpow_mul_I hμ hc) (ε / 3)
        (by positivity)))).exists
  have hA := tendsto_rpow_neg_mul_nhdsGT hμ0 hR
  filter_upwards [eventually_gt_atTop 0, hA.eventually (Ioo_mem_nhdsGT hb),
    hA.eventually (hlim.eventually (lt_mem_nhds (half_lt_self hc))),
    Metric.tendsto_nhds.1 (tendsto_rpow_mul_integral_cexp_head hμ0 hb hφc hlim hR) (ε / 3)
      (by positivity)] with t ht htA htc hthead
  have h1 := norm_integral_cexp_phase_le hφ hφ' h0 (half_pos hc) ht htA
    ((lt_div_iff₀ (Real.rpow_pos_of_pos htA.1 μ)).1 htc).le
  have h3 : ‖((t ^ (1 / μ) : ℝ) : ℂ) *
      ∫ x in t ^ (-(1 / μ)) * R..b, cexp (t * φ x * I)‖ < ε / 3 := by
    rw [norm_mul, norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    refine ((mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg ht.le _)).trans_eq ?_).trans_lt
      hRtail
    rw [Real.mul_rpow (Real.rpow_nonneg ht.le _) hR.le, mul_left_comm (c / 2), ← mul_assoc t,
      mul_rpow_neg_one_div_rpow_sub_one hμ0.ne' ht, ← mul_div_assoc,
      mul_div_mul_left _ _ (Real.rpow_pos_of_pos ht _).ne']
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_cexp_phase hφc t le_rfl htA.1.le htA.2.le)
    (intervalIntegrable_cexp_phase hφc t htA.1.le htA.2.le le_rfl), mul_add]
  have h4 := (dist_triangle _ _ _).trans_lt (add_lt_add hthead hRmodel)
  rw [dist_eq_norm] at h4 ⊢
  rw [add_sub_right_comm]
  linarith [norm_add_le (((t ^ (1 / μ) : ℝ) : ℂ) *
      (∫ x in (0 : ℝ)..t ^ (-(1 / μ)) * R, cexp (t * φ x * I)) - (c ^ (-(1 / μ)) : ℝ) *
        (Real.Gamma (1 + 1 / μ) * cexp ((π / (2 * μ) : ℝ) * I)))
    (((t ^ (1 / μ) : ℝ) : ℂ) * ∫ x in t ^ (-(1 / μ)) * R..b, cexp (t * φ x * I))]

end Phase

end TauCeti
