/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LaplaceTransform.Basic
import TauCeti.Analysis.Complex.ParametricIntegralHolomorphy
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# The Laplace transform of `(πt)^{-1/2} exp (-a² / (4t))`

For complex `a` with `Re a² ≥ 0` and `Re a ≥ 0`, that is `a = 0` or `|arg a| ≤ π / 4`, and for
`Re s > 0`,

`∫₀^∞ e^{-st} (πt)^{-1/2} e^{-a² / (4t)} dt = e^{-a √s} / √s`,

with principal square roots and absolute convergence. For real `a` the function
`(πt)^{-1/2} e^{-a² / (4t)}` is twice the Gauss–Weierstrass kernel at time `t` and position `a`.

On the two boundary rays `a² = ± 4ic` with `c > 0` the exponential is purely oscillatory, and the
mean of the two transforms is that of `(πt)^{-1/2} cos (c / t)`. For `c = 1` this function
oscillates without a limit as `t → 0+`, with unbounded amplitude, although its transform tends to
`0` faster than every power of `s` along the positive real axis.

The transform is computed first for real `a, s > 0`, from the mean of the inverse Gaussian law.
Writing `a = √w`, it is holomorphic in `s` and in `w` on the right half-plane, and the identity
theorem is applied in each variable. The boundary `Re w = 0` follows by dominated convergence.

## Main results

* `TauCeti.hasLaplace_cpow_neg_half_mul_cexp`: the transform of `(πt)^{-1/2} e^{-a² / (4t)}`.
* `TauCeti.hasLaplace_cpow_neg_half_mul_cos_div`: the transform of `(πt)^{-1/2} cos (c / t)`
  for real `c ≥ 0`.

## References

* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*, Springer
  (1974), table of transforms, p. 320, no. 50, and p. 321, no. 57; the case `c = 1` of the latter
  is the counterexample of p. 226.
* The transform at real `a ≥ 0` is also in B. Braams, `lean-SFIT`
  (<https://github.com/bjbraams/lean-SFIT>), files `SFIT/Laplace/HalfKernel.lean` and
  `SFIT/Laplace/HeatKernel.lean`, from which the statement here is adapted.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TauCeti

/-- The integrand `e^{-st} (πt)^{-1/2} e^{-w / (4t)}` of the transform, as a function of `t`. -/
private def integrand (s w : ℂ) (t : ℝ) : ℂ :=
  cexp (-s * t) • (((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (-w / (4 * t)))

private theorem aestronglyMeasurable_integrand (s w : ℂ) :
    AEStronglyMeasurable (integrand s w) (volume.restrict (Ioi 0)) := by
  unfold integrand
  exact Measurable.aestronglyMeasurable (by fun_prop)

/-- For `Re w ≥ 0` the integrand is bounded by `(πt)^{-1/2} e^{-(Re s) t}`. -/
private theorem norm_integrand_le (s : ℂ) {w : ℂ} (hw : 0 ≤ w.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖integrand s w t‖ ≤ π ^ (-(1 / 2 : ℝ)) * (t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-s.re * t ^ (1 : ℝ))) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [integrand, zero_cpow, Real.zero_rpow]
  have hre : (-w / (4 * t)).re = -(w.re / (4 * t)) := by
    rw [← neg_div, ← neg_re, ← div_ofReal_re]
    push_cast
    with_reducible rfl
  have hle : ‖cexp (-w / (4 * t))‖ ≤ 1 := by
    rw [norm_exp, hre, Real.exp_le_one_iff, neg_nonpos]
    positivity
  have hpow : ‖((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖ =
      π ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) := by
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity), ← Real.mul_rpow Real.pi_nonneg ht.le]
    norm_num
  have hexp : ‖cexp (-s * t)‖ = Real.exp (-s.re * t ^ (1 : ℝ)) := by
    rw [norm_exp, Real.rpow_one]
    simp
  rw [integrand, norm_smul, norm_mul, hpow, hexp]
  calc Real.exp (-s.re * t ^ (1 : ℝ)) *
        (π ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * ‖cexp (-w / (4 * t))‖)
      ≤ Real.exp (-s.re * t ^ (1 : ℝ)) * (π ^ (-(1 / 2 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * 1) := by
        gcongr
    _ = _ := by ring

/-- The majorant of `norm_integrand_le` is integrable on `(0, ∞)` for `Re s > 0`. -/
private theorem integrable_majorant {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun t : ℝ ↦ π ^ (-(1 / 2 : ℝ)) * (t ^ (-(1 / 2 : ℝ)) *
      Real.exp (-s.re * t ^ (1 : ℝ)))) (volume.restrict (Ioi 0)) :=
  (integrableOn_rpow_mul_exp_neg_mul_rpow (by norm_num) one_pos hs).const_mul _

/-- For `Re s > 0` and `Re w ≥ 0` the transform converges absolutely. -/
private theorem integrable_integrand {s w : ℂ} (hs : 0 < s.re) (hw : 0 ≤ w.re) :
    Integrable (integrand s w) (volume.restrict (Ioi 0)) :=
  (integrable_majorant hs).mono' (aestronglyMeasurable_integrand s w)
    ((ae_restrict_mem measurableSet_Ioi).mono fun _ ht ↦ norm_integrand_le s hw (le_of_lt ht))

/-- The inverse Gaussian density with mean `q / (2p)` and shape `q² / 2`, times the variable, is a
multiple of the integrand at `s = p²` and `w = q²`. -/
private theorem eqOn_inverseGaussianPDFReal_mul {p q : ℝ} (hp : 0 < p) (hq : 0 ≤ q) :
    EqOn (fun t ↦ Probability.inverseGaussianPDFReal (q / (2 * p)) (q ^ 2 / 2) t * t)
      (fun t ↦ q / 2 * Real.exp (q * p) * (Real.exp (-p ^ 2 * t) *
        ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-q ^ 2 / (4 * t))))) (Ioi 0) := by
  intro t (ht : 0 < t)
  rcases hq.eq_or_lt with rfl | hq
  · simp
  have hsq : q ^ 2 / 2 / (2 * π * t ^ 3) = q ^ 2 / ((2 * t) ^ 2 * (π * t)) := by
    field_simp
  have hcoef : √(q ^ 2 / 2 / (2 * π * t ^ 3)) * t = q / 2 * (π * t) ^ (-(1 / 2 : ℝ)) := by
    rw [hsq, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg q),
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hq.le, Real.sqrt_sq (by positivity)]
    field_simp
  have hexp : -(q ^ 2 / 2 * (t - q / (2 * p)) ^ 2) / (2 * (q / (2 * p)) ^ 2 * t) =
      q * p + (-p ^ 2 * t + -q ^ 2 / (4 * t)) := by
    field_simp
    ring
  dsimp only
  rw [Probability.inverseGaussianPDFReal_of_pos (by positivity) (by positivity) ht, hexp,
    Real.exp_add, Real.exp_add, mul_right_comm, hcoef]
  ring

/-- The mean of the inverse Gaussian law gives the transform at real `s = p²` and `w = q²`. -/
private theorem eqOn_integral_integrand_ofReal_sq {p : ℝ} (hp : 0 < p) :
    EqOn (fun q : ℝ ↦ ∫ t in Ioi (0 : ℝ), integrand ((p ^ 2 : ℝ) : ℂ) ((q ^ 2 : ℝ) : ℂ) t)
      (fun q ↦ cexp (-(q * p)) / p) (Ioi 0) := by
  intro q (hq : 0 < q)
  have hmean := Probability.integral_id_inverseGaussianMeasure
    (show 0 < q / (2 * p) by positivity) (show 0 < q ^ 2 / 2 by positivity)
  rw [Probability.integral_inverseGaussianMeasure_eq,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi 0) fun t ht ↦ by
      rw [Probability.inverseGaussianPDFReal_of_nonpos (notMem_Ioi.mp ht), zero_smul]] at hmean
  simp only [smul_eq_mul] at hmean
  rw [setIntegral_congr_fun measurableSet_Ioi (eqOn_inverseGaussianPDFReal_mul hp hq.le),
    integral_const_mul] at hmean
  have hreal : ∫ t in Ioi (0 : ℝ), integrand ((p ^ 2 : ℝ) : ℂ) ((q ^ 2 : ℝ) : ℂ) t =
      ((∫ t in Ioi (0 : ℝ), Real.exp (-p ^ 2 * t) *
        ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-q ^ 2 / (4 * t))) : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hpow : (((π * t) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = ((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) := by
      rw [ofReal_cpow (by positivity)]
      norm_num
    rw [integrand, smul_eq_mul, ofReal_mul (Real.exp _), ofReal_mul ((π * t) ^ (-(1 / 2 : ℝ))),
      hpow]
    push_cast
    with_reducible rfl
  have hval : ∫ t in Ioi (0 : ℝ), Real.exp (-p ^ 2 * t) *
      ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-q ^ 2 / (4 * t))) = Real.exp (-(q * p)) / p := by
    rw [Real.exp_neg]
    set J := ∫ t in Ioi (0 : ℝ), Real.exp (-p ^ 2 * t) *
      ((π * t) ^ (-(1 / 2 : ℝ)) * Real.exp (-q ^ 2 / (4 * t)))
    field_simp at hmean ⊢
    linarith
  dsimp only
  rw [hreal, hval]
  push_cast
  with_reducible rfl

/-- The transform at `s` and `w` in the open right half-plane, by analytic continuation in `s` and
then in `w`. -/
private theorem eqOn_integral_integrand {s : ℂ} (hs : 0 < s.re) :
    EqOn (fun w ↦ ∫ t in Ioi (0 : ℝ), integrand s w t)
      (fun w ↦ cexp (-(w ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ)) {w | 0 < w.re} := by
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hconn : IsPreconnected {z : ℂ | 0 < z.re} := (convex_halfSpace_re_gt 0).isPreconnected
  have hone : ((1 : ℝ) : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
  have hpos : ∀ᶠ t : ℝ in 𝓝[≠] 1, 0 < t :=
    eventually_nhdsWithin_of_eventually_nhds (lt_mem_nhds one_pos)
  have hroot : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ (1 / 2 : ℂ)) {z | 0 < z.re} :=
    differentiableOn_id.cpow_const fun z hz ↦ Or.inl hz
  have hne : ∀ z ∈ {z : ℂ | 0 < z.re}, z ^ (1 / 2 : ℂ) ≠ 0 := fun z hz ↦
    cpow_ne_zero_iff.mpr (Or.inl (ne_zero_of_re_pos hz))
  have hsqrt {x : ℝ} (hx : 0 < x) : (x : ℂ) ^ (1 / 2 : ℂ) = (√x : ℂ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow hx.le]
    norm_num
  -- continuation in `s` at a fixed real `w > 0`
  have hreal {x : ℝ} (hx : 0 < x) : ∫ t in Ioi (0 : ℝ), integrand s x t =
      cexp (-((x : ℂ) ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ) := by
    refine (differentiableOn_of_hasLaplace_re_gt fun _ hs ↦ (integrable_integrand hs
      (w := x) (by simpa using hx.le)).hasLaplace).eqOn_of_frequently_ofReal_eq
      ((hroot.const_mul _).neg.cexp.div hroot hne) hopen hconn hone
      (hpos.mono fun u hu ↦ ?_).frequently hs
    have h := eqOn_integral_integrand_ofReal_sq (Real.sqrt_pos.mpr hu) (Real.sqrt_pos.mpr hx)
    dsimp only at h
    rw [Real.sq_sqrt hu.le, Real.sq_sqrt hx.le, ← hsqrt hu, ← hsqrt hx] at h
    exact h
  refine (analyticOnNhd_integral_of_dominated hopen
    (fun w _ ↦ aestronglyMeasurable_integrand s w) (fun w hw ↦ ?_)
    (Eventually.of_forall fun t ↦ ?_)).differentiableOn.eqOn_of_frequently_ofReal_eq
    ((hroot.mul_const _).neg.cexp.div_const _) hopen hconn hone
    (hpos.mono fun _ hu ↦ hreal hu).frequently
  · refine ⟨_, hopen.mem_nhds hw, _, integrable_majorant hs, ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht z hz
    exact norm_integrand_le s (le_of_lt hz) (le_of_lt ht)
  · unfold integrand
    fun_prop

/-- The transform at `s` in the open right half-plane and `w` in the closed one, by continuity
in `w`. -/
private theorem integral_integrand {s w : ℂ} (hs : 0 < s.re) (hw : 0 ≤ w.re) :
    ∫ t in Ioi (0 : ℝ), integrand s w t =
      cexp (-(w ^ (1 / 2 : ℂ) * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ) := by
  refine EqOn.of_subset_closure (eqOn_integral_integrand hs)
    (continuousOn_of_dominated (fun w _ ↦ aestronglyMeasurable_integrand s w) (fun w hw ↦ ?_)
      (integrable_majorant hs) (Eventually.of_forall fun t ↦ ?_)) (fun w hw ↦ ?_)
    (ofPred_subset_ofPred.mpr fun _ hw ↦ hw.le) (closure_setOfPred_lt_re 0).ge hw
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      using norm_integrand_le s hw (le_of_lt ht)
  · unfold integrand
    fun_prop
  · exact (((continuousAt_cpow_const_of_re_pos (Or.inl hw) (by norm_num)).mul_const _).neg.cexp
      |>.div_const _).continuousWithinAt

/-- **The Laplace transform of `(πt)^{-1/2} e^{-a² / (4t)}`.** For `Re a² ≥ 0`, `Re a ≥ 0` and
`Re s > 0` the transform converges absolutely at `s` and equals `e^{-a √s} / √s`, with principal
square roots. -/
theorem hasLaplace_cpow_neg_half_mul_cexp {a s : ℂ} (ha : 0 ≤ (a ^ 2).re) (ha' : 0 ≤ a.re)
    (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ ((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * cexp (-a ^ 2 / (4 * t))) s
      (cexp (-(a * s ^ (1 / 2 : ℂ))) / s ^ (1 / 2 : ℂ)) := by
  have hroot : (a ^ 2) ^ (1 / 2 : ℂ) = a := by
    rcases ha'.eq_or_lt with h0 | ha'
    · -- `Re a = 0` and `Re a² = - (Im a)² ≥ 0` force `a = 0`
      have him : a.im = 0 := by
        simp only [sq, mul_re, ← h0, mul_zero, zero_sub] at ha
        nlinarith
      have ha0 : a = 0 := Complex.ext h0.symm him
      norm_num [ha0]
    · have h := abs_lt.mp (abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha'))
      simpa using pow_cpow_nat_inv (x := a) (n := 2) (by simpa using h.1) (by simpa using h.2.le)
  have h := integral_integrand hs ha
  rw [hroot] at h
  exact HasLaplace.intro (integrable_integrand hs ha) h

/-- **The Laplace transform of `(πt)^{-1/2} cos (c / t)`.** For real `c ≥ 0` and `Re s > 0` the
transform converges absolutely at `s` and equals `e^{-√(2c) √s} cos (√(2c) √s) / √s`, with
principal square roots. -/
theorem hasLaplace_cpow_neg_half_mul_cos_div {c : ℝ} (hc : 0 ≤ c) {s : ℂ} (hs : 0 < s.re) :
    HasLaplace (fun t : ℝ ↦ ((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * Complex.cos (c / t)) s
      (cexp (-(√(2 * c) * s ^ (1 / 2 : ℂ))) * Complex.cos (√(2 * c) * s ^ (1 / 2 : ℂ)) /
        s ^ (1 / 2 : ℂ)) := by
  set r : ℂ := (√(2 * c) : ℂ)
  have hr : r ^ 2 = 2 * c := by
    rw [← ofReal_pow, Real.sq_sqrt (by positivity), ofReal_mul, ofReal_ofNat]
  have hre : 0 ≤ r.re := Real.sqrt_nonneg _
  have him : r.im = 0 := ofReal_im _
  -- the pairs at `a = √(2c) (1 ∓ i)`, where `a² = ∓ 4ic`
  have h₁ : (r * (1 - I)) ^ 2 = -(4 * c * I) := by
    linear_combination (1 - I) ^ 2 * hr + 2 * c * I_sq
  have h₂ : (r * (1 + I)) ^ 2 = 4 * c * I := by
    linear_combination (1 + I) ^ 2 * hr + 2 * c * I_sq
  have hm := hasLaplace_cpow_neg_half_mul_cexp (a := r * (1 - I)) (by simp [h₁])
    (by simpa [him] using hre) hs
  have hp := hasLaplace_cpow_neg_half_mul_cexp (a := r * (1 + I)) (by simp [h₂])
    (by simpa [him] using hre) hs
  rw [h₁] at hm
  rw [h₂] at hp
  convert! (hm.add hp).const_smul (2⁻¹ : ℂ) using 1
  · ext t
    have e₁ : -(-(4 * c * I)) / (4 * t) = (c / t : ℂ) * I := by ring
    have e₂ : -(4 * c * I) / (4 * t) = -(c / t : ℂ) * I := by ring
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, e₁, e₂]
    linear_combination (2⁻¹ * ((π * t : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))) * two_cos (c / t : ℂ)
  · set u := s ^ (1 / 2 : ℂ)
    have e₁ : cexp (-(r * (1 - I) * u)) = cexp (-(r * u)) * cexp (r * u * I) := by
      rw [← Complex.exp_add]
      ring_nf
    have e₂ : cexp (-(r * (1 + I) * u)) = cexp (-(r * u)) * cexp (-(r * u) * I) := by
      rw [← Complex.exp_add]
      ring_nf
    rw [smul_eq_mul, e₁, e₂]
    linear_combination (2⁻¹ * cexp (-(r * u)) / u) * two_cos (r * u)

end TauCeti
