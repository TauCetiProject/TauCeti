/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Conformal.Bieberbach
public import TauCeti.Analysis.Complex.Conformal.Moebius
public import TauCeti.Analysis.Calculus.Deriv.Mobius
public import TauCeti.Analysis.Complex.Conformal.PreSchwarzian
public import TauCeti.Analysis.Complex.Conformal.LocalDegree
public import TauCeti.Analysis.Complex.BranchLogRoot
public import TauCeti.Analysis.Convex.SimplyConnected

/-!
# A coarse distortion bound for univalent functions

This file proves `TauCeti.UnivalentDistortionBound`, the compact-subset distortion estimate for
univalent functions on the unit disc needed to obtain normality of the derivative-normalized Green
factors in the parabolic case of the uniformization theorem.

The proof uses Bieberbach's first coefficient bound (`TauCeti.bieberbachFirstCoefficient`) to
obtain the pre-Schwarzian estimate
`‖(1 - z * conj z) * f''(z) / f'(z) - 2 * conj z‖ ≤ 4`
for normalized univalent `f`, by precomposing `f` with the disc automorphism sending `0` to `z`
and applying the coefficient bound to the resulting normalized map. A holomorphic logarithm of
`f'` on the disc then bounds `‖f'‖` on compact subsets by the exponential of an integral of the
pre-Schwarzian estimate, and the fundamental theorem of calculus gives the corresponding bound on
`‖f z‖`.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real Topology

namespace TauCeti

/-- **Coarse univalent distortion bound.** For every `ρ < 1` there is `C(ρ) > 0` such that every
injective holomorphic `F : 𝔻 → ℂ` with `F(0) = 0` satisfies
`‖F z‖ ≤ C(ρ) ‖deriv F 0‖` on `closedBall 0 ρ`. -/
abbrev UnivalentDistortionBound : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : ℝ, 0 < C ∧
    ∀ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) →
      Set.InjOn F (Metric.ball 0 1) → F 0 = 0 →
      ∀ z ∈ Metric.closedBall (0 : ℂ) ρ, ‖F z‖ ≤ C * ‖deriv F 0‖

/-- The norm of `1 - z * conj z` is `1 - ‖z‖ ^ 2`. -/
private lemma norm_one_sub_mul_conj {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖1 - z * conj z‖ = 1 - ‖z‖ ^ 2 := by
  have h : (1 - z * conj z : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj']
    push_cast
    ring
  rw [h, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg]
  nlinarith [hz, norm_nonneg z]

/-- **Pre-Schwarzian estimate from Bieberbach's coefficient bound.** -/
private lemma preSchwarzian_bound {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖(1 - z * conj z) * (deriv (deriv f) z / deriv f z) - 2 * conj z‖ ≤ 4 := by
  intro z hz
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hz_norm_sq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z, hz_norm]
  let K : ℂ := 1 - z * conj z
  have hK_ne : K ≠ 0 := by
    have hK_eq : K = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) := by
      dsimp only [K]
      rw [Complex.mul_conj']
      push_cast
      ring
    rw [hK_eq]
    exact_mod_cast (by linarith : (1 - ‖z‖ ^ 2 : ℝ) ≠ 0)
  let T : ℂ → ℂ := fun w => (w + z) / (1 + conj z * w)
  have hT_eq : T = fun w : ℂ => (w - (-z)) / (1 - conj (-z) * w) := by
    funext w
    simp [T, map_neg]
  have hT_maps : MapsTo T (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
    have hmaps := mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (a := -z)
      (by simpa using hz_norm)
    rw [hT_eq]
    exact hmaps
  have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, 1 + conj z * w ≠ 0 := by
    intro w hw hzero
    have hw_norm : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
    have h1 : conj z * w = -1 := by
      rw [add_comm] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    have h2 : ‖conj z * w‖ = 1 := by rw [h1, norm_neg, norm_one]
    rw [norm_mul, Complex.norm_conj] at h2
    have hprod : ‖z‖ * ‖w‖ < 1 := by
      calc ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw_norm.le (norm_nonneg z)
        _ = ‖z‖ := mul_one _
        _ < 1 := hz_norm
    rw [h2] at hprod
    exact lt_irrefl _ hprod
  have hT_diff : DifferentiableOn ℂ T (Metric.ball 0 1) := by
    intro w hw
    have hden := hden_ne w hw
    have h := hasDerivAt_mul_add_div_mul_add (k := (1 : ℂ)) (l := z) (m := conj z) (n := 1)
      (z := w) (by rwa [add_comm])
    have hfun : (fun w : ℂ => (1 * w + z) / (conj z * w + 1)) = T := by
      funext u
      simp [T, add_comm, mul_comm]
    rw [hfun] at h
    exact h.differentiableAt.differentiableWithinAt
  have hT0 : T 0 = z := by simp [T]
  have hT_deriv0 : HasDerivAt T K 0 := by
    have h := hasDerivAt_mul_add_div_mul_add (k := (1 : ℂ)) (l := z) (m := conj z) (n := 1)
      (z := 0) (by norm_num)
    have hfun : (fun w : ℂ => (1 * w + z) / (conj z * w + 1)) = T := by
      funext u
      simp [T, add_comm, mul_comm]
    rw [hfun] at h
    have hK : (1 * 1 - z * conj z) / (conj z * 0 + 1) ^ 2 = K := by
      simp [K]
    rwa [hK] at h
  have hT_inj : Set.InjOn T (Metric.ball 0 1) := by
    have hleft := leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one (a := -z)
      (by simpa using hz_norm)
    intro w1 hw1 w2 hw2 hEq
    rw [hT_eq] at hEq
    have h1 := hleft hw1
    have h2 := hleft hw2
    dsimp only at hEq h1 h2
    rw [hEq] at h1
    exact h1.symm.trans h2
  let h : ℂ → ℂ := fun w => f (T w)
  have hh_diff : DifferentiableOn ℂ h (Metric.ball 0 1) :=
    hf.differentiableOn.comp hT_diff hT_maps
  have hh_deriv0 : deriv h 0 = deriv f z * K := by
    have hcomp := HasDerivAt.comp (h := T) 0
      ((hf (T 0) (hT_maps h0ball)).differentiableAt.hasDerivAt) hT_deriv0
    have hcomp' : HasDerivAt h (deriv f z * K) 0 := by
      simpa [h, hT0, Function.comp_def] using hcomp
    exact hcomp'.deriv
  have hf_deriv_ne : deriv f z ≠ 0 :=
    deriv_ne_zero_of_injOn hf.differentiableOn hball hinj hz
  have hh_deriv0_ne : deriv h 0 ≠ 0 := by
    rw [hh_deriv0]
    exact mul_ne_zero hf_deriv_ne hK_ne
  let c : ℂ := (deriv h 0)⁻¹
  let g : ℂ → ℂ := fun w => c * (h w - h 0)
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (differentiableOn_const c).mul (hh_diff.sub_const (h 0))
  have hg_zero : g 0 = 0 := by simp [g]
  have hg_deriv0 : deriv g 0 = 1 := by
    have hh_at0 : DifferentiableAt ℂ h 0 := hh_diff.differentiableAt (hball.mem_nhds h0ball)
    have hsub : HasDerivAt (fun w => h w - h 0) (deriv h 0) 0 :=
      hh_at0.hasDerivAt.sub_const (h 0)
    have hmul : HasDerivAt g (c * deriv h 0) 0 := hsub.const_mul c
    have := hmul.deriv
    simpa [c, hh_deriv0_ne] using this
  have hg_inj : Set.InjOn g (Metric.ball 0 1) := by
    intro w1 hw1 w2 hw2 hEq
    dsimp only [g] at hEq
    have hc_ne : c ≠ 0 := inv_ne_zero hh_deriv0_ne
    have h1 : h w1 - h 0 = h w2 - h 0 := mul_left_cancel₀ hc_ne hEq
    have h2 : h w1 = h w2 := by
      have := congrArg (fun x => x + h 0) h1
      simpa using this
    have h3 : T w1 = T w2 := hinj (hT_maps hw1) (hT_maps hw2) h2
    exact hT_inj hw1 hw2 h3
  have hbieb : ‖iteratedDeriv 2 g 0‖ ≤ 4 :=
    bieberbachFirstCoefficient g hg_diff hg_inj hg_zero hg_deriv0
  have hh_second : deriv (deriv h) 0 =
      deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K) := by
    have hf_deriv_at : DifferentiableAt ℂ (deriv f) ((1 * 0 + z) / (conj z * 0 + 1)) := by
      simpa using (hf z hz).deriv.differentiableAt
    have hev : ∀ᶠ w in 𝓝 ((1 * 0 + z) / (conj z * 0 + 1)), DifferentiableAt ℂ f w := by
      simpa using hf.differentiableOn.eventually_differentiableAt (hball.mem_nhds hz)
    have hder := hasDerivAt_deriv_comp_mul_add_div_mul_add (f := f)
      (k := (1 : ℂ)) (l := z) (m := conj z) (n := 1) (z := 0) (by norm_num) hev hf_deriv_at
    have hfun : (fun w : ℂ => f ((1 * w + z) / (conj z * w + 1))) = h := by
      funext u
      simp [h, T, add_comm, mul_comm]
    rw [hfun] at hder
    have hK : (1 * 1 - z * conj z) = K := by simp [K]
    rw [hK] at hder
    simpa using hder.deriv
  have hh_iter : iteratedDeriv 2 h 0 =
      deriv (deriv f) z * K ^ 2 + deriv f z * (-2 * conj z * K) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
    exact hh_second
  have hg_deriv_eventually : deriv g =ᶠ[𝓝 0] fun w => c * deriv h w := by
    filter_upwards [hball.mem_nhds h0ball] with w hw
    have hdiff : DifferentiableAt ℂ h w := hh_diff.differentiableAt (hball.mem_nhds hw)
    have hsub : HasDerivAt (fun y => h y - h 0) (deriv h w) w :=
      hdiff.hasDerivAt.sub_const (h 0)
    exact (hsub.const_mul c).deriv
  have hg_second : deriv (deriv g) 0 = c * deriv (deriv h) 0 := by
    rw [hg_deriv_eventually.deriv_eq]
    have hh_deriv_at : DifferentiableAt ℂ (deriv h) 0 :=
      (hh_diff.analyticOnNhd hball 0 h0ball).deriv.differentiableAt
    exact (hh_deriv_at.hasDerivAt.const_mul c).deriv
  have hg_iter : iteratedDeriv 2 g 0 = c * iteratedDeriv 2 h 0 := by
    have hg2 : iteratedDeriv 2 g 0 = deriv (deriv g) 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
    have hh2 : iteratedDeriv 2 h 0 = deriv (deriv h) 0 := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ', iteratedDeriv_one]
    rw [hg2, hh2, hg_second]
  have hg_formula : iteratedDeriv 2 g 0 =
      K * (deriv (deriv f) z / deriv f z) - 2 * conj z := by
    rw [hg_iter, hh_iter]
    dsimp only [c]
    rw [hh_deriv0]
    field_simp [hf_deriv_ne, hK_ne]
    ring
  simpa [hg_formula] using hbieb

/-! ### Radial fundamental theorem of calculus and the derivative bound -/

/-- The fundamental theorem of calculus along the radial segment from `0` to `z` for a holomorphic
function on the unit disc. -/
private lemma sub_eq_intervalIntegral_radial {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1)) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    F z - F 0 = ∫ s in (0 : ℝ)..1, deriv F ((s : ℂ) * z) * z := by
  have hz_norm : ‖z‖ < 1 := by simpa [mem_ball_zero_iff] using hz
  have hmaps : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro s hs
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ < 1 := hz_norm
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => F ((t : ℂ) * z)) (deriv F ((s : ℂ) * z) * z) s := by
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hs
    have hw : (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := hmaps s hsI
    have hinner : HasDerivAt (fun w : ℂ => w * z) z (s : ℂ) := by
      simpa using (hasDerivAt_id (s : ℂ)).mul_const z
    have houter : HasDerivAt F (deriv F ((s : ℂ) * z)) ((s : ℂ) * z) :=
      (hF ((s : ℂ) * z) hw).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun w : ℂ => F (w * z)) (deriv F ((s : ℂ) * z) * z) (s : ℂ) :=
      HasDerivAt.comp (h := fun w : ℂ => w * z) (s : ℂ) houter hinner
    have hcompR : HasDerivAt (fun t : ℝ => F ((t : ℂ) * z))
        (deriv F ((s : ℂ) * z) * z) s := by
      have h := HasDerivAt.comp_ofReal (z := s) hcomp
      simpa [Function.comp_def] using h
    exact hcompR
  have hcont : ContinuousOn (fun s : ℝ => deriv F ((s : ℂ) * z) * z) (Set.Icc (0 : ℝ) 1) := by
    have hcont1 : ContinuousOn (fun s : ℝ => deriv F ((s : ℂ) * z)) (Set.Icc (0 : ℝ) 1) :=
      hF.deriv.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps
    exact hcont1.mul continuousOn_const
  have hint : IntervalIntegrable (fun s : ℝ => deriv F ((s : ℂ) * z) * z) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => F ((t : ℂ) * z)) (f' := fun s : ℝ => deriv F ((s : ℂ) * z) * z)
    hderiv hint
  simpa using h.symm

/-- A radial integral of the derivative of a holomorphic function on the unit disc is bounded by
`ρ * B` when the derivative is bounded by `B` on `closedBall 0 ρ`. -/
private lemma norm_radial_sub_le {F : ℂ → ℂ} (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {ρ B : ℝ} (hρ1 : ρ < 1)
    (hz_le : ‖z‖ ≤ ρ) (hB : 0 ≤ B)
    (hbound : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, ‖deriv F w‖ ≤ B) :
    ‖F z - F 0‖ ≤ ρ * B := by
  have hsize : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.closedBall (0 : ℂ) ρ := by
    intro s hs
    rw [mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hs.1]
    calc s * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right hs.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul _
      _ ≤ ρ := hz_le
  have hmaps : ∀ s ∈ Set.Icc (0 : ℝ) 1, (s : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun s hs =>
    mem_of_mem_of_subset (hsize s hs) (closedBall_subset_ball hρ1)
  have hcont : ContinuousOn (fun s : ℝ => ‖deriv F ((s : ℂ) * z) * z‖) (Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun s : ℝ => deriv F ((s : ℂ) * z)) (Set.Icc 0 1) :=
      hF.deriv.continuousOn.comp
        (Complex.continuous_ofReal.mul continuous_const).continuousOn hmaps
    exact (h1.mul continuousOn_const).norm
  have hint : IntervalIntegrable (fun s : ℝ => ‖deriv F ((s : ℂ) * z) * z‖) volume 0 1 :=
    hcont.intervalIntegrable_of_Icc zero_le_one
  rw [sub_eq_intervalIntegral_radial hF hz]
  calc ‖∫ s in (0 : ℝ)..1, deriv F ((s : ℂ) * z) * z‖
      ≤ ∫ s in (0 : ℝ)..1, ‖deriv F ((s : ℂ) * z) * z‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ _ in (0 : ℝ)..1, ρ * B := by
        refine intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const ?_
        intro s hs
        rw [norm_mul]
        have hderiv_le : ‖deriv F ((s : ℂ) * z)‖ ≤ B := hbound ((s : ℂ) * z) (hsize s hs)
        calc ‖deriv F ((s : ℂ) * z)‖ * ‖z‖ ≤ B * ‖z‖ :=
              mul_le_mul_of_nonneg_right hderiv_le (norm_nonneg z)
          _ ≤ B * ρ := mul_le_mul_of_nonneg_left hz_le hB
          _ = ρ * B := by ring
    _ = ρ * B := by simp

/-- Pointwise pre-Schwarzian bound in terms of the norm of the point. -/
private lemma norm_logDeriv_le {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ‖deriv (deriv f) w / deriv f w‖ ≤ (4 + 2 * ‖w‖) / (1 - ‖w‖ ^ 2) := by
  have hw_norm_lt : ‖w‖ < 1 := by simpa [mem_ball_zero_iff] using hw
  have hden_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have hpre := preSchwarzian_bound hf hinj w hw
  have hKnorm : ‖1 - w * conj w‖ = 1 - ‖w‖ ^ 2 :=
    norm_one_sub_mul_conj (by linarith : ‖w‖ ≤ 1)
  have hKa : ‖(1 - w * conj w) * (deriv (deriv f) w / deriv f w)‖ ≤ 4 + 2 * ‖w‖ := by
    calc ‖(1 - w * conj w) * (deriv (deriv f) w / deriv f w)‖
        = ‖((1 - w * conj w) * (deriv (deriv f) w / deriv f w) - 2 * conj w) + 2 * conj w‖ := by
          ring_nf
      _ ≤ ‖(1 - w * conj w) * (deriv (deriv f) w / deriv f w) - 2 * conj w‖ + ‖2 * conj w‖ :=
          norm_add_le _ _
      _ ≤ 4 + 2 * ‖w‖ := by
          have h2 : ‖2 * conj w‖ = 2 * ‖w‖ := by
            rw [norm_mul, Complex.norm_conj]
            norm_num
          rw [h2]
          linarith
  have hnormA : (1 - ‖w‖ ^ 2) * ‖deriv (deriv f) w / deriv f w‖ ≤ 4 + 2 * ‖w‖ := by
    simpa [norm_mul, hKnorm] using hKa
  rw [le_div_iff₀ hden_pos]
  linarith

/-- Derivative growth on a compact subdisc for a normalized univalent function. -/
private lemma norm_deriv_le_of_mem_closedBall {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) (hf'0 : deriv f 0 = 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv f z‖ ≤ Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) := by
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hKρ_nonneg : 0 ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
    apply div_nonneg (by linarith)
    nlinarith
  have hpoint : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv (deriv f) w / deriv f w‖ ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
    intro w hw
    have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hw
    have hw_lt : ‖w‖ < 1 := lt_of_le_of_lt hw_le hρ1
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; exact hw_lt
    have hden_w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have hden_ρ : 0 < 1 - ρ ^ 2 := by nlinarith
    have hbase := norm_logDeriv_le hf hinj hw_ball
    refine hbase.trans ?_
    rw [div_le_div_iff₀ hden_w hden_ρ]
    have hdiff : (4 + 2 * ρ) * (1 - ‖w‖ ^ 2) - (4 + 2 * ‖w‖) * (1 - ρ ^ 2) =
        (ρ - ‖w‖) * (2 + 4 * (ρ + ‖w‖) + 2 * ρ * ‖w‖) := by ring
    have hfac : 0 ≤ 2 + 4 * (ρ + ‖w‖) + 2 * ρ * ‖w‖ := by positivity
    have hprod : 0 ≤ (4 + 2 * ρ) * (1 - ‖w‖ ^ 2) - (4 + 2 * ‖w‖) * (1 - ρ ^ 2) := by
      rw [hdiff]
      exact mul_nonneg (sub_nonneg.mpr hw_le) hfac
    linarith
  have hSC : IsSimplyConnected (Metric.ball (0 : ℂ) 1) :=
    _root_.Convex.isSimplyConnected (_root_.convex_ball (0 : ℂ) 1) (nonempty_ball.2 zero_lt_one)
  have hderiv_ne : ∀ w ∈ Metric.ball (0 : ℂ) 1, deriv f w ≠ 0 := fun w hw =>
    deriv_ne_zero_of_injOn hf.differentiableOn hball hinj hw
  have h0not : (0 : ℂ) ∉ (deriv f) '' Metric.ball 0 1 := by
    rintro ⟨w, hw, hw0⟩
    exact hderiv_ne w hw hw0
  obtain ⟨L, hL_diff, hL_exp⟩ :=
    exists_differentiableOn_eqOn_exp_comp hSC hball hf.deriv.differentiableOn h0not
  have hL_an : AnalyticOnNhd ℂ L (Metric.ball 0 1) := hL_diff.analyticOnNhd hball
  have hL_deriv_bound : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖deriv L w‖ ≤ (4 + 2 * ρ) / (1 - ρ ^ 2) := by
    intro w hw
    have hw_le : ‖w‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hw
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hw_le hρ1
    rw [deriv_eq_logDeriv_of_eqOn_exp_comp hball hL_diff hL_exp hw_ball]
    rw [logDeriv_apply]
    exact hpoint w hw
  intro z hz
  have hz_le : ‖z‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz_le hρ1
  have hL_bound : ‖L z - L 0‖ ≤ ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)) :=
    norm_radial_sub_le hL_an hz_ball hρ1 hz_le hKρ_nonneg hL_deriv_bound
  have hL0_re : (L 0).re = 0 := by
    have h0 : Complex.exp (L 0) = deriv f 0 := by
      simpa [Function.comp_def] using hL_exp h0ball
    have hnorm : ‖Complex.exp (L 0)‖ = 1 := by
      rw [h0, hf'0, norm_one]
    rw [Complex.norm_exp] at hnorm
    exact Real.exp_injective (by simpa using hnorm)
  have hLre : (L z).re ≤ ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)) := by
    have h1 : (L z).re = (L z - L 0).re := by
      rw [Complex.sub_re, hL0_re, sub_zero]
    rw [h1]
    exact (Complex.re_le_norm (L z - L 0)).trans hL_bound
  have hnorm_deriv : ‖deriv f z‖ = Real.exp (L z).re := by
    have hzexp : Complex.exp (L z) = deriv f z := by
      simpa [Function.comp_def] using hL_exp hz_ball
    rw [← hzexp, Complex.norm_exp]
  rw [hnorm_deriv]
  exact Real.exp_le_exp.mpr hLre

/-- The growth bound for a normalized univalent function on a compact subdisc. -/
private lemma norm_le_of_mem_closedBall {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 1))
    (hinj : Set.InjOn f (Metric.ball 0 1)) (hf0 : f 0 = 0) (hf'0 : deriv f 0 = 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) ρ,
      ‖f z‖ ≤ ρ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) := by
  intro z hz
  have hz_le : ‖z‖ ≤ ρ := by simpa [mem_closedBall, dist_zero_right] using hz
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact lt_of_le_of_lt hz_le hρ1
  have hB_nonneg : 0 ≤ Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2))) := (Real.exp_pos _).le
  have hbound := norm_deriv_le_of_mem_closedBall hf hinj hf'0 hρ0 hρ1
  have h := norm_radial_sub_le hf hz_ball hρ1 hz_le hB_nonneg hbound
  simpa [hf0] using h

/-- **A coarse distortion bound for univalent functions on the unit disc.** -/
theorem univalentDistortionBound : UnivalentDistortionBound := by
  intro ρ hρ0 hρ1
  let C : ℝ := ρ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))
  have hC : 0 < C := by
    dsimp only [C]
    positivity
  refine ⟨C, hC, ?_⟩
  intro F hF hinj hF0 z hz
  have hball : IsOpen (Metric.ball (0 : ℂ) 1) := isOpen_ball
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  have hF0_ne : deriv F 0 ≠ 0 := deriv_ne_zero_of_injOn hF hball hinj h0ball
  let f : ℂ → ℂ := fun w => (deriv F 0)⁻¹ * F w
  have hf_an : AnalyticOnNhd ℂ f (Metric.ball 0 1) := by
    have hfd : DifferentiableOn ℂ f (Metric.ball 0 1) :=
      (differentiableOn_const (deriv F 0)⁻¹).mul hF
    exact hfd.analyticOnNhd hball
  have hf_inj : Set.InjOn f (Metric.ball 0 1) := by
    intro w1 hw1 w2 hw2 hEq
    dsimp only [f] at hEq
    have hc_ne : (deriv F 0)⁻¹ ≠ 0 := inv_ne_zero hF0_ne
    have h1 : F w1 = F w2 := mul_left_cancel₀ hc_ne hEq
    exact hinj hw1 hw2 h1
  have hf0 : f 0 = 0 := by simp [f, hF0]
  have hf'0 : deriv f 0 = 1 := by
    have hF_at0 : DifferentiableAt ℂ F 0 := hF.differentiableAt (hball.mem_nhds h0ball)
    have hderiv := (hF_at0.hasDerivAt.const_mul (deriv F 0)⁻¹).deriv
    exact hderiv.trans (inv_mul_cancel₀ hF0_ne)
  have hgrowth := norm_le_of_mem_closedBall hf_an hf_inj hf0 hf'0 hρ0 hρ1 z hz
  have hFz : F z = deriv F 0 * f z := by
    dsimp only [f]
    field_simp [hF0_ne]
  rw [hFz, norm_mul]
  calc ‖deriv F 0‖ * ‖f z‖
      ≤ ‖deriv F 0‖ * (ρ * Real.exp (ρ * ((4 + 2 * ρ) / (1 - ρ ^ 2)))) :=
        mul_le_mul_of_nonneg_left hgrowth (norm_nonneg _)
    _ = C * ‖deriv F 0‖ := by
        dsimp only [C]
        ring

end TauCeti

end

end
