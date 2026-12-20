/-
Copyright (c) 2026 Tau Ceti. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti
-/
module

public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Barnes.Continuation
public import TauCeti.Analysis.SpecialFunctions.Hypergeometric.EulerIntegral.Basic
import TauCeti.Analysis.Complex.NormSq
import TauCeti.Analysis.Complex.RealIdentity
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Pfaff’s transformation

`Complex.integral_eulerIntegrand_pfaff` reflects the variable in the Euler integral, and
`Complex.eulerIntegral_pfaff` gives the normalized identity.
`Complex.regularizedGaussHGFun_pfaff` transfers this identity to the Gauss series using
analyticity in its parameters.
`Complex.ordinaryHypergeometric_pfaff` and `Real.ordinaryHypergeometric_pfaff` give the ordinary
forms for complex and real arguments when the lower parameter is not a nonpositive integer.
`Complex.mellinBarnesRegularizedGaussHGFun_eq_pfaff` continues the identity to the left half-plane.

The right side `(1 - z)^(-a) 𝐅(a, c - b; c; z / (z - 1))` is holomorphic on the half-plane
`re z < 1/2` (`Complex.analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one`), so it
continues `𝐅(a, b; c; ·)` there, for all parameters and without excluding Gamma poles.
`Complex.regularizedGaussHGFun_pfaff_of_re_lt_half` gives Pfaff’s transformation at complex
arguments of the disc in that half-plane, so near each such argument the right side agrees with
`𝐅(a, b; c; ·)` (`Complex.one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_eventuallyEq`). On
the half-plane the continuation is symmetric in `a` and `b`
(`Complex.one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_comm`) and solves Gauss’s
hypergeometric equation (`Complex.one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_ode`).
-/

public section

open Filter Set
open scoped Topology

namespace Complex

/-- Reflection of the unnormalized Euler integral gives Pfaff’s transformation
(DLMF 15.8.1) for a real argument below the branch cut. -/
theorem integral_eulerIntegrand_pfaff (a b c : ℂ) {z : ℝ} (hz : z < 1) :
    (∫ t : ℝ in 0..1, (t : ℂ) ^ (b - 1) * (1 - (t : ℂ)) ^ (c - b - 1) *
      (1 - (z : ℂ) * t) ^ (-a)) =
      (1 - (z : ℂ)) ^ (-a) *
        ∫ t : ℝ in 0..1, (t : ℂ) ^ (c - b - 1) * (1 - (t : ℂ)) ^ (b - 1) *
          (1 - ((z / (z - 1) : ℝ) : ℂ) * t) ^ (-a) := by
  let w : ℝ := z / (z - 1)
  let f (t : ℝ) : ℂ :=
    (t : ℂ) ^ (c - b - 1) * (1 - (t : ℂ)) ^ (b - 1) * (1 - (w : ℂ) * t) ^ (-a)
  have hsub : (∫ t : ℝ in 0..1, f (1 - t)) = ∫ t : ℝ in 0..1, f t := by
    simpa only [sub_self, sub_zero] using intervalIntegral.integral_comp_sub_left f
      (a := 0) (b := 1) 1
  rw [← hsub, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hfactor : 1 - z * t = (1 - z) * (1 - w * (1 - t)) := by
    dsimp only [w]
    have hn : z - 1 ≠ 0 := ne_of_lt (sub_neg.mpr hz)
    field
  have hpow : (1 - (z : ℂ) * t) ^ (-a) =
      (1 - (z : ℂ)) ^ (-a) * (1 - (w : ℂ) * (1 - (t : ℂ))) ^ (-a) := by
    have h := congrArg (fun x : ℝ => (x : ℂ) ^ (-a)) hfactor
    rw [ofReal_mul, ofReal_mul_cpow (sub_pos.mpr hz).le] at h
    simpa only [ofReal_sub, ofReal_one, ofReal_mul] using h
  simp only [f, ofReal_sub, ofReal_one, sub_sub_cancel, hpow]
  ring

/-- Pfaff’s transformation (DLMF 15.8.1) for the normalized Euler integral at a real
argument below the branch cut. -/
theorem eulerIntegral_pfaff (a b c : ℂ) {z : ℝ} (hz : z < 1) :
    eulerIntegral a b c (z : ℂ) =
      (1 - (z : ℂ)) ^ (-a) * eulerIntegral a (c - b) c ((z : ℂ) / ((z : ℂ) - 1)) := by
  have hc : c - (c - b) = b := by ring
  have hPfaff := integral_eulerIntegrand_pfaff a b c hz
  simp only [ofReal_div, ofReal_sub, ofReal_one] at hPfaff
  -- Reflection exchanges the two Gamma factors in the normalization.
  rw [eulerIntegral_def, eulerIntegral_def, hc, hPfaff,
    mul_comm (Gamma (c - b)) (Gamma b), mul_left_comm]

/-- Pfaff’s transformation (DLMF 15.8.1) for the regularized Gauss series at a real
argument when both series arguments lie in the open unit disc. -/
theorem regularizedGaussHGFun_pfaff (a b c : ℂ) {z : ℝ} (hz : ‖z‖ < 1)
    (hw : ‖z / (z - 1)‖ < 1) :
    regularizedGaussHGFun a b c (z : ℂ) =
      (1 - (z : ℂ)) ^ (-a) *
        regularizedGaussHGFun a (c - b) c ((z : ℂ) / ((z : ℂ) - 1)) := by
  let w : ℂ := (z : ℂ) / ((z : ℂ) - 1)
  have hzC : ‖(z : ℂ)‖ < 1 := by simpa only [norm_real] using hz
  have hwC : ‖w‖ < 1 := by
    simpa only [w, ← ofReal_one, ← ofReal_sub, ← ofReal_div, norm_real] using hw
  have h₁ : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => regularizedGaussHGFun a p.1 p.2 z) univ :=
    fun _ _ => analyticAt_const.regularizedGaussHGFun analyticAt_fst analyticAt_snd
      analyticAt_const hzC
  have h₂ : AnalyticOnNhd ℂ (fun p : ℂ × ℂ => (1 - (z : ℂ)) ^ (-a) *
      regularizedGaussHGFun a (p.2 - p.1) p.2 w) univ :=
    fun _ _ => analyticAt_const.mul (analyticAt_const.regularizedGaussHGFun
      (analyticAt_snd.sub analyticAt_fst) analyticAt_snd analyticAt_const hwC)
  -- The Euler convergence region contains a neighborhood of the parameter pair (1, 2).
  have hpos : ∀ᶠ p : ℂ × ℂ in 𝓝 (1, 2), 0 < p.1.re ∧ p.1.re < p.2.re := by
    apply ((isOpen_lt continuous_const (continuous_re.comp continuous_fst)).inter
      (isOpen_lt (continuous_re.comp continuous_fst) (continuous_re.comp continuous_snd))).mem_nhds
    norm_num
  have heq := h₁.eq_of_eventuallyEq h₂ (hpos.mono fun p hp => by
    have hcb : 0 < (p.2 - p.1).re := by rw [sub_re]; exact sub_pos.mpr hp.2
    have hbc : (p.2 - p.1).re < p.2.re := by rw [sub_re]; linarith [hp.1]
    simpa only [regularizedGaussHGFun_eq_eulerIntegral a hp.1 hp.2 hzC,
      regularizedGaussHGFun_eq_eulerIntegral a hcb hbc hwC] using
      eulerIntegral_pfaff a p.1 p.2 (abs_lt.mp (Real.norm_eq_abs z ▸ hz)).2)
  exact congrFun heq (b, c)

/-- The right side of Pfaff’s transformation, `(1 - z)^(-a) 𝐅(a, b; c; z / (z - 1))`, is analytic
on the half-plane `re z < 1/2`, which `z ↦ z / (z - 1)` maps into the open unit disc. -/
theorem analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one (a b c : ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ => (1 - z) ^ (-a) * regularizedGaussHGFun a b c (z / (z - 1)))
      {z | z.re < 1 / 2} := by
  intro z (hz : z.re < 1 / 2)
  have hne : z - 1 ≠ 0 := fun h => by
    have := congrArg re h
    rw [sub_re, one_re, zero_re] at this
    linarith
  have hp : 1 - z ∈ slitPlane := .inl (by rw [sub_re, one_re]; linarith)
  exact ((analyticAt_const.sub analyticAt_id).cpow analyticAt_const hp).mul
    (analyticAt_const.regularizedGaussHGFun analyticAt_const analyticAt_const
      (analyticAt_id.div (analyticAt_id.sub analyticAt_const) hne)
      (norm_div_sub_one_lt_one_of_re_lt_half hz))

/-- Pfaff’s transformation (DLMF 15.8.1) for the regularized Barnes continuation in the
left half-plane, away from the upper-parameter Gamma poles. -/
theorem mellinBarnesRegularizedGaussHGFun_eq_pfaff {a b : ℂ} (c : ℂ) {z : ℂ}
    (ha : ∀ k : ℕ, a ≠ -k) (hb : ∀ k : ℕ, b ≠ -k) (hz : z.re < 0) :
    mellinBarnesRegularizedGaussHGFun a b c z =
      (1 - z) ^ (-a) * regularizedGaussHGFun a (c - b) c (z / (z - 1)) := by
  let U : Set ℂ := {w | w.re < 0}
  have hslit {w : ℂ} (hw : w.re < 0) : -w ∈ slitPlane :=
    .inl (by simpa only [neg_re, neg_pos] using hw)
  have hF : AnalyticOnNhd ℂ (mellinBarnesRegularizedGaussHGFun a b c) U :=
    fun w hw => analyticAt_const.mellinBarnesRegularizedGaussHGFun
      analyticAt_const analyticAt_const analyticAt_id ha hb (hslit hw)
  have hG : DifferentiableOn ℂ (fun w : ℂ => (1 - w) ^ (-a) *
      regularizedGaussHGFun a (c - b) c (w / (w - 1))) U :=
    ((analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one a (c - b) c).mono
      (show U ⊆ {w | w.re < 1 / 2} from fun w (hw : w.re < 0) => show w.re < 1 / 2 by
        linarith)).differentiableOn
  refine hF.differentiableOn.eqOn_of_frequently_ofReal_eq hG
    (isOpen_lt continuous_re continuous_const) (convex_halfSpace_re_lt 0).isPreconnected
    (t₀ := (-1 / 2 : ℝ)) (by norm_num [U]) ?_ hz
  have hI : ∀ᶠ x : ℝ in 𝓝 (-1 / 2), x ∈ Ioo (-1 : ℝ) 0 :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine (eventually_nhdsWithin_of_eventually_nhds (hI.mono fun x hx => ?_)).frequently
  have hx₁ : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_neg hx.2]; linarith [hx.1]
  have hw := Real.norm_div_sub_one_lt_one_of_lt_half (by linarith [hx.2] : x < 1 / 2)
  rw [← regularizedGaussHGFun_eq_mellinBarnesRegularizedGaussHGFun c ha hb
    (by simpa only [norm_real] using hx₁) (hslit (by rw [ofReal_re]; exact hx.2))]
  exact regularizedGaussHGFun_pfaff a b c hx₁ hw

/-- Pfaff’s transformation (DLMF 15.8.1) for the regularized Gauss series at a complex argument
of the open unit disc with `re z < 1/2`, where `z / (z - 1)` lies in the disc as well. -/
theorem regularizedGaussHGFun_pfaff_of_re_lt_half (a b c : ℂ) {z : ℂ} (hz : ‖z‖ < 1)
    (hre : z.re < 1 / 2) :
    regularizedGaussHGFun a b c z =
      (1 - z) ^ (-a) * regularizedGaussHGFun a (c - b) c (z / (z - 1)) := by
  let Ω : Set ℂ := Metric.ball 0 1 ∩ {w | w.re < 1 / 2}
  have hΩ : IsOpen Ω := Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)
  have hconn : IsPreconnected Ω :=
    ((convex_ball (0 : ℂ) 1).inter (convex_halfSpace_re_lt _)).isPreconnected
  -- Both sides are holomorphic on `Ω` and agree on the real points of `Ω` near `0`.
  refine ((analyticOnNhd_regularizedGaussHGFun a b c).mono inter_subset_left).differentiableOn
    |>.eqOn_of_frequently_ofReal_eq
      ((analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one a (c - b) c).mono
        inter_subset_right).differentiableOn
      hΩ hconn (t₀ := 0) (by norm_num [Ω]) ?_ ⟨mem_ball_zero_iff.mpr hz, hre⟩
  have hI : ∀ᶠ x : ℝ in 𝓝 0, x ∈ Ioo (-1 / 2 : ℝ) (1 / 2) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  refine (eventually_nhdsWithin_of_eventually_nhds (hI.mono fun x hx => ?_)).frequently
  have hx₁ : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  exact regularizedGaussHGFun_pfaff a b c hx₁ (Real.norm_div_sub_one_lt_one_of_lt_half hx.2)

/-- Pfaff's transformation (DLMF 15.8.1) for `₂F₁` on the part `re z < 1/2` of the unit disc, for
`c ∉ −ℕ`. -/
theorem ordinaryHypergeometric_pfaff (a b : ℂ) {c : ℂ} (hc : ∀ k : ℕ, c ≠ -k) {z : ℂ}
    (hz : ‖z‖ < 1) (hre : z.re < 1 / 2) :
    ₂F₁ a b c z = (1 - z) ^ (-a) * ₂F₁ a (c - b) c (z / (z - 1)) := by
  have hΓ : Gamma c ≠ 0 := Gamma_ne_zero hc
  have h₁ := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := b) (z := z) hc
  have h₂ := ordinaryHypergeometric_div_Gamma_eq (a := a) (b := c - b) (z := z / (z - 1)) hc
  rw [div_eq_iff hΓ] at h₁ h₂
  rw [h₁, h₂, regularizedGaussHGFun_pfaff_of_re_lt_half a b c hz hre]
  ring

end Complex

namespace Real

/-- Pfaff's transformation (DLMF 15.8.1) for the real `₂F₁` on `-1 < x < 1/2`, for `c ∉ −ℕ`. -/
theorem ordinaryHypergeometric_pfaff (a b : ℝ) {c : ℝ} (hc : ∀ k : ℕ, c ≠ -k) {x : ℝ}
    (hx : -1 < x) (hx' : x < 1 / 2) :
    ₂F₁ a b c x = (1 - x) ^ (-a) * ₂F₁ a (c - b) c (x / (x - 1)) := by
  have h := Complex.ordinaryHypergeometric_pfaff a b (c := c) (fun k => mod_cast hc k) (z := x)
    (by rw [Complex.norm_real, norm_eq_abs]; exact abs_lt.2 ⟨hx, by linarith⟩)
    (by rwa [Complex.ofReal_re])
  have h1 : 0 ≤ 1 - x := by linarith
  apply Complex.ofReal_injective
  push_cast [Complex.ofReal_cpow h1]
  exact h

end Real

namespace Complex

/-- Near each point `z` of the open unit disc with `re z < 1/2`, the right side of Pfaff’s
transformation, `(1 - w)^(-a) 𝐅(a, c - b; c; w / (w - 1))`, agrees with `𝐅(a, b; c; w)`. -/
theorem one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_eventuallyEq (a b c : ℂ) {z : ℂ}
    (hz : ‖z‖ < 1) (hre : z.re < 1 / 2) :
    (fun w : ℂ => (1 - w) ^ (-a) * regularizedGaussHGFun a (c - b) c (w / (w - 1))) =ᶠ[𝓝 z]
      regularizedGaussHGFun a b c := by
  filter_upwards [(Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)).mem_nhds
    (show z ∈ Metric.ball 0 1 ∩ {w : ℂ | w.re < 1 / 2} from ⟨mem_ball_zero_iff.mpr hz, hre⟩)]
    with w hw
  exact (regularizedGaussHGFun_pfaff_of_re_lt_half a b c (mem_ball_zero_iff.mp hw.1) hw.2).symm

/-- The two forms of Pfaff’s transformation agree on the half-plane `re z < 1/2`:
`(1 - z)^(-a) 𝐅(a, c - b; c; z / (z - 1)) = (1 - z)^(-b) 𝐅(b, c - a; c; z / (z - 1))`.
Both continue `𝐅(a, b; c; z)`, which is symmetric in `a` and `b`, from the unit disc. -/
theorem one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_comm (a b c : ℂ) {z : ℂ}
    (hz : z.re < 1 / 2) :
    (1 - z) ^ (-a) * regularizedGaussHGFun a (c - b) c (z / (z - 1)) =
      (1 - z) ^ (-b) * regularizedGaussHGFun b (c - a) c (z / (z - 1)) := by
  refine (analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one a (c - b) c)
    |>.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one b (c - a) c)
      (convex_halfSpace_re_lt _).isPreconnected (z₀ := 0) (by norm_num) ?_ hz
  filter_upwards [one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_eventuallyEq a b c
      (z := 0) (by norm_num) (by norm_num),
    one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_eventuallyEq b a c
      (z := 0) (by norm_num) (by norm_num)] with w hab hba
  rw [hab, hba, regularizedGaussHGFun_symm]

/-- **Gauss’s hypergeometric equation** (DLMF 15.10.1) for the continuation given by Pfaff’s
transformation: on the half-plane `re z < 1/2`, `w(z) = (1 - z)^(-a) 𝐅(a, c - b; c; z / (z - 1))`
satisfies `z (1 - z) w''(z) + (c - (a + b + 1) z) w'(z) - a b w(z) = 0`, for all complex `a`, `b`,
`c`. -/
theorem one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_ode (a b c : ℂ) {z : ℂ}
    (hz : z.re < 1 / 2) :
    z * (1 - z) * deriv^[2]
        (fun w : ℂ => (1 - w) ^ (-a) * regularizedGaussHGFun a (c - b) c (w / (w - 1))) z +
      (c - (a + b + 1) * z) *
        deriv (fun w : ℂ => (1 - w) ^ (-a) * regularizedGaussHGFun a (c - b) c (w / (w - 1))) z -
      a * b * ((1 - z) ^ (-a) * regularizedGaussHGFun a (c - b) c (z / (z - 1))) = 0 := by
  set U := fun w : ℂ => (1 - w) ^ (-a) * regularizedGaussHGFun a (c - b) c (w / (w - 1))
  have hU := analyticOnNhd_one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one a (c - b) c
  -- The left side is holomorphic on the half-plane, and vanishes near `0`, where `U` is the
  -- Gauss series.
  have hE : AnalyticOnNhd ℂ (fun w => w * (1 - w) * deriv^[2] U w +
      (c - (a + b + 1) * w) * deriv U w - a * b * U w) {w | w.re < 1 / 2} :=
    ((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul
      (hU.iterated_deriv 2)).add ((analyticOnNhd_const.sub
        (analyticOnNhd_const.mul analyticOnNhd_id)).mul hU.deriv) |>.sub
      (analyticOnNhd_const.mul hU)
  refine hE.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_re_lt _).isPreconnected (z₀ := 0) (by norm_num) ?_ hz
  filter_upwards [(one_sub_cpow_mul_regularizedGaussHGFun_div_sub_one_eventuallyEq a b c
      (z := 0) (by norm_num) (by norm_num)).eventuallyEq_nhds,
    Metric.ball_mem_nhds (0 : ℂ) one_pos] with w (hev : U =ᶠ[𝓝 w] _) hw
  have h2 : deriv^[2] U w = deriv^[2] (regularizedGaussHGFun a b c) w := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id]
    exact hev.deriv.deriv_eq
  simpa only [Pi.zero_apply, h2, hev.deriv_eq, hev.eq_of_nhds] using
    regularizedGaussHGFun_ode a b c (mem_ball_zero_iff.mp hw)

end Complex
