/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Whittaker.Angular.Kernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters

/-!
# Uniform bounds for the angular Whittaker kernel

After factoring out the fixed power of the sine, the kernel and its first two
time derivatives extend continuously in the angular variable to both endpoints.
The factorization gives uniform bounds on compact sets of parameters.
-/

public section

open Complex Filter Set

namespace TauCeti

private noncomputable def shiftedKummer (μ s : ℂ) (t θ : ℝ) (k : ℕ) : ℂ :=
  regularizedHGFun {s - μ + k} {2 * s + k} ((2 * t * Real.sin θ : ℝ) : ℂ)

private noncomputable def angularTimeFactor (ε μ s : ℂ) (t θ : ℝ) : ℂ :=
  exp (ε * I * ((t : ℂ) * (Real.cos θ : ℂ) + μ * θ) -
    t * (Real.sin θ : ℂ) + s * (Real.log (2 * t) : ℂ))

private noncomputable def angularTimeRate (ε s : ℂ) (t θ : ℝ) : ℂ :=
  ε * I * (Real.cos θ : ℂ) - (Real.sin θ : ℂ) + s / (t : ℂ)

private noncomputable def angularSmoothKernel (ε μ s : ℂ) (t θ : ℝ) (n : ℕ) : ℂ :=
  let a := s - μ
  let b := 2 * (Real.sin θ : ℂ)
  let r := angularTimeRate ε s t θ
  angularTimeFactor ε μ s t θ *
    match n with
    | 0 => shiftedKummer μ s t θ 0
    | 1 => r * shiftedKummer μ s t θ 0 + (b * a) * shiftedKummer μ s t θ 1
    | _ => (r ^ 2 - s / (t : ℂ) ^ 2) * shiftedKummer μ s t θ 0 +
        (2 * r * b * a) * shiftedKummer μ s t θ 1 +
        (b ^ 2 * a * (a + 1)) * shiftedKummer μ s t θ 2

private theorem hasDerivAt_shiftedKummer (μ s : ℂ) (t θ : ℝ) (k : ℕ) :
    HasDerivAt (fun v ↦ shiftedKummer μ s v θ k)
      ((2 * (Real.sin θ : ℂ)) * (s - μ + k) * shiftedKummer μ s t θ (k + 1)) t := by
  have hz : HasDerivAt (fun v : ℝ ↦ ((2 * v * Real.sin θ : ℝ) : ℂ))
      (2 * (Real.sin θ : ℂ)) t := by
    simpa using (((hasDerivAt_id t).const_mul 2).mul_const (Real.sin θ)).ofReal_comp
  have h := (hasDerivAt_regularizedHGFun_singleton (s - μ + k) (2 * s + k)
    ((2 * t * Real.sin θ : ℝ) : ℂ)).comp t hz
  convert h using 1
  · rfl
  · simp only [shiftedKummer, Nat.cast_succ]
    ring_nf

private theorem hasDerivAt_angularTimeFactor (ε μ s : ℂ) {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (fun v ↦ angularTimeFactor ε μ s v θ)
      (angularTimeFactor ε μ s t θ * angularTimeRate ε s t θ) t := by
  have ht₂ : 2 * t ≠ 0 := mul_ne_zero two_ne_zero ht
  have hlog : HasDerivAt (fun v : ℝ ↦ Real.log (2 * v)) t⁻¹ t := by
    have h := (Real.hasDerivAt_log ht₂).comp t ((hasDerivAt_id t).const_mul 2)
    have hder : (2 * t)⁻¹ * (2 * (1 : ℝ)) = t⁻¹ := by field_simp [ht]
    exact hder ▸ h
  have hreal : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 t := by
    simpa only [id_eq, ofReal_one] using (hasDerivAt_id t).ofReal_comp
  have hphase := ((hreal.mul_const (Real.cos θ : ℂ)).add_const (μ * θ)).const_mul (ε * I)
  have h := (hphase.sub (hreal.mul_const (Real.sin θ : ℂ))).add (hlog.ofReal_comp.const_mul s)
  convert h.cexp using 1
  · rfl
  · dsimp only [angularTimeFactor, angularTimeRate, Pi.add_apply, Pi.sub_apply]
    push_cast
    ring

private theorem hasDerivAt_angularTimeRate (ε s : ℂ) {t : ℝ} (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (fun v ↦ angularTimeRate ε s v θ) (-s / (t : ℂ) ^ 2) t := by
  have h := (hasDerivAt_inv (ofReal_ne_zero.mpr ht)).comp t
    (ofRealCLM.hasDerivAt (x := t))
  convert (h.const_mul s).const_add (ε * I * (Real.cos θ : ℂ) - (Real.sin θ : ℂ)) using 1
  · funext v
    simp [angularTimeRate, div_eq_mul_inv]
  · simp [div_eq_mul_inv]

private theorem hasDerivAt_angularSmoothKernel_zero (ε μ s : ℂ) {t : ℝ}
    (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (fun v ↦ angularSmoothKernel ε μ s v θ 0)
      (angularSmoothKernel ε μ s t θ 1) t := by
  have h := (hasDerivAt_angularTimeFactor ε μ s ht θ).mul
    (hasDerivAt_shiftedKummer μ s t θ 0)
  convert h using 1
  · rfl
  · simp [angularSmoothKernel]
    ring

private theorem hasDerivAt_angularSmoothKernel_one (ε μ s : ℂ) {t : ℝ}
    (ht : t ≠ 0) (θ : ℝ) :
    HasDerivAt (fun v ↦ angularSmoothKernel ε μ s v θ 1)
      (angularSmoothKernel ε μ s t θ 2) t := by
  have hK (k : ℕ) := hasDerivAt_shiftedKummer μ s t θ k
  have hsum := ((hasDerivAt_angularTimeRate ε s ht θ).mul (hK 0)).add
    ((hK 1).const_mul (2 * (Real.sin θ : ℂ) * (s - μ)))
  have h := (hasDerivAt_angularTimeFactor ε μ s ht θ).mul hsum
  convert h using 1
  · rfl
  · simp [angularSmoothKernel, div_eq_mul_inv]
    ring

private theorem whittakerAngularKernel_eq_cpow_mul {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    whittakerAngularKernel ε μ s t θ =
      ((Real.sin θ : ℂ) ^ (s - 1) * Gamma (2 * s)) * angularSmoothKernel ε μ s t θ 0 := by
  have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht₂ : 0 < 2 * t := mul_pos two_pos ht
  have hp (x : ℝ) (hx : 0 < x) (q : ℂ) :
      (x : ℂ) ^ q = exp ((Real.log x : ℂ) * q) := by
    rw [cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), ← ofReal_log hx.le]
  have hsin : exp (Real.log (Real.sin θ) : ℂ) = Real.sin θ := by
    rw [← ofReal_exp, Real.exp_log hu]
  have hshift : (Real.log (Real.sin θ) : ℂ) * (s - 1) =
      (Real.log (Real.sin θ) : ℂ) * s - (Real.log (Real.sin θ) : ℂ) := by ring
  have harg : -(((2 * t * Real.sin θ : ℝ) : ℂ) / 2) = -(t * (Real.sin θ : ℂ)) := by
    push_cast
    ring
  have hpow : (((2 * t * Real.sin θ : ℝ) : ℂ) ^ s) =
      exp ((Real.log (2 * t) : ℂ) * s) * exp ((Real.log (Real.sin θ) : ℂ) * s) := by
    rw [hp _ (mul_pos ht₂ hu), Real.log_mul ht₂.ne' hu.ne', ofReal_add, add_mul, exp_add]
  have hpowPred : (Real.sin θ : ℂ) ^ (s - 1) =
      exp ((Real.log (Real.sin θ) : ℂ) * s) / (Real.sin θ : ℂ) := by
    rw [hp _ hu, hshift, exp_sub, hsin]
  rw [whittakerAngularKernel_def, whittakerAngularPrimitive_def, whittakerM_sub_half,
    hpow, hpowPred, harg]
  simp only [angularSmoothKernel, angularTimeFactor, shiftedKummer, Nat.cast_zero, add_zero,
    exp_add, sub_eq_add_neg, exp_neg]
  ring_nf

private theorem hasDerivAt_whittakerAngularKernel_normalized {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun v ↦ whittakerAngularKernel ε μ s v θ)
      (((Real.sin θ : ℂ) ^ (s - 1) * Gamma (2 * s)) * angularSmoothKernel ε μ s t θ 1) t := by
  refine ((hasDerivAt_angularSmoothKernel_zero ε μ s ht.ne' θ).const_mul _).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with v hv
  exact whittakerAngularKernel_eq_cpow_mul hv hθ

private theorem hasDerivAt_deriv_whittakerAngularKernel_normalized {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    HasDerivAt (deriv fun v ↦ whittakerAngularKernel ε μ s v θ)
      (((Real.sin θ : ℂ) ^ (s - 1) * Gamma (2 * s)) * angularSmoothKernel ε μ s t θ 2) t := by
  refine ((hasDerivAt_angularSmoothKernel_one ε μ s ht.ne' θ).const_mul _).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds ht] with v hv
  exact (hasDerivAt_whittakerAngularKernel_normalized hv hθ).deriv

private theorem iteratedDeriv_whittakerAngularKernel_eq_cpow_mul {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) {n : ℕ} (hn : n ≤ 2) :
    iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t =
      ((Real.sin θ : ℂ) ^ (s - 1) * Gamma (2 * s)) * angularSmoothKernel ε μ s t θ n := by
  interval_cases n
  · simpa only [iteratedDeriv_zero] using whittakerAngularKernel_eq_cpow_mul ht hθ
  · simpa only [iteratedDeriv_one] using (hasDerivAt_whittakerAngularKernel_normalized ht hθ).deriv
  · simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using
      (hasDerivAt_deriv_whittakerAngularKernel_normalized ht hθ).deriv

/-- The angular kernel has the indicated first and second time derivatives. -/
theorem hasDerivAt_iteratedDeriv_whittakerAngularKernel {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) {n : ℕ} (hn : n < 2) :
    HasDerivAt (iteratedDeriv n fun v ↦ whittakerAngularKernel ε μ s v θ)
      (iteratedDeriv (n + 1) (fun v ↦ whittakerAngularKernel ε μ s v θ) t) t := by
  rw [iteratedDeriv_whittakerAngularKernel_eq_cpow_mul ht hθ (by omega : n + 1 ≤ 2)]
  interval_cases n
  · simpa only [iteratedDeriv_zero] using hasDerivAt_whittakerAngularKernel_normalized ht hθ
  · simpa only [iteratedDeriv_one] using hasDerivAt_deriv_whittakerAngularKernel_normalized ht hθ

private abbrev AngularParameter := ℂ × ℂ × ℂ × ℝ

private def angularParameterDomain : Set (AngularParameter × ℝ) :=
  {p | 0 < p.1.2.2.2}

private theorem continuousOn_angularTimeFactor :
    ContinuousOn (fun p : AngularParameter × ℝ ↦
      angularTimeFactor p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      angularParameterDomain := by
  let t (p : AngularParameter × ℝ) := p.1.2.2.2
  have hc : Continuous (fun p : AngularParameter × ℝ ↦ 2 * t p) := by fun_prop
  have hlog : ContinuousOn (fun p : AngularParameter × ℝ ↦
      (Real.log (2 * t p) : ℂ)) angularParameterDomain := by
    intro p hp
    have htp : 0 < t p := hp
    have hl : ContinuousAt (Real.log ∘ fun q : AngularParameter × ℝ ↦ 2 * t q) p :=
      (Real.continuousAt_log (mul_pos two_pos htp).ne').tendsto.comp (hc.tendsto p)
    exact (continuous_ofReal.continuousAt.comp hl).continuousWithinAt
  have hphase : Continuous (fun p : AngularParameter × ℝ ↦
      p.1.1 * I * ((t p : ℂ) * (Real.cos p.2 : ℂ) + p.1.2.1 * p.2) -
        t p * (Real.sin p.2 : ℂ)) := by fun_prop
  have hs : Continuous (fun p : AngularParameter × ℝ ↦ p.1.2.2.1) := by fun_prop
  exact (hphase.continuousOn.add (hs.continuousOn.mul hlog)).cexp

private theorem continuousOn_angularSmoothKernel (n : ℕ) :
    ContinuousOn (fun p : AngularParameter × ℝ ↦
      angularSmoothKernel p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 n)
      angularParameterDomain := by
  let D := angularParameterDomain
  let ε (p : AngularParameter × ℝ) := p.1.1
  let μ (p : AngularParameter × ℝ) := p.1.2.1
  let s (p : AngularParameter × ℝ) := p.1.2.2.1
  let t (p : AngularParameter × ℝ) := p.1.2.2.2
  have hε : Continuous ε := by fun_prop
  have hμ : Continuous μ := by fun_prop
  have hs : Continuous s := by fun_prop
  have ht : Continuous t := by fun_prop
  have ha : Continuous (s - μ) := hs.sub hμ
  have hz : Continuous (fun p : AngularParameter × ℝ ↦
      ((2 * t p * Real.sin p.2 : ℝ) : ℂ)) := by fun_prop
  have hK (k : ℕ) : ContinuousOn
      (fun p : AngularParameter × ℝ ↦ shiftedKummer (μ p) (s p) (t p) p.2 k) D := by
    have hβ : Continuous (fun p : AngularParameter × ℝ ↦ 2 * s p + (k : ℂ)) := by fun_prop
    exact ((ha.add continuous_const).regularizedHGFun_singleton hβ hz).continuousOn
  have hP := continuousOn_angularTimeFactor
  have htC : Continuous (fun p : AngularParameter × ℝ ↦ (t p : ℂ)) := by fun_prop
  have ht₀ (p : AngularParameter × ℝ) (hp : p ∈ D) : (t p : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (show 0 < t p from hp).ne'
  have hr₀ : Continuous (fun p : AngularParameter × ℝ ↦
      ε p * I * (Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ)) := by fun_prop
  have hr : ContinuousOn (fun p : AngularParameter × ℝ ↦
      angularTimeRate (ε p) (s p) (t p) p.2) D :=
    hr₀.continuousOn.add (hs.continuousOn.div htC.continuousOn ht₀)
  have hb : ContinuousOn (fun p : AngularParameter × ℝ ↦ 2 * (Real.sin p.2 : ℂ)) D :=
    (by fun_prop : Continuous (fun p : AngularParameter × ℝ ↦ 2 * (Real.sin p.2 : ℂ))).continuousOn
  have ha' := ha.continuousOn (s := D)
  have hc : ContinuousOn (fun p : AngularParameter × ℝ ↦ s p / (t p : ℂ) ^ 2) D :=
    hs.continuousOn.div (htC.pow 2).continuousOn (fun p hp ↦ pow_ne_zero 2 (ht₀ p hp))
  cases n with
  | zero => exact hP.mul (hK 0)
  | succ n =>
    cases n with
    | zero => exact hP.mul ((hr.mul (hK 0)).add ((hb.mul ha').mul (hK 1)))
    | succ n =>
      exact hP.mul ((((hr.pow 2).sub hc).mul (hK 0)).add
        ((((continuousOn_const.mul hr).mul hb).mul ha').mul (hK 1)) |>.add
          ((((hb.pow 2).mul ha').mul (ha'.add continuousOn_const)).mul (hK 2)))

private theorem continuousOn_angularSmoothKernel_angle (ε μ s : ℂ) {t : ℝ}
    (ht : 0 < t) (n : ℕ) :
    ContinuousOn (fun θ ↦ angularSmoothKernel ε μ s t θ n) (Ioo 0 Real.pi) := by
  let pack : ℝ → AngularParameter × ℝ := fun θ ↦ ((ε, μ, s, t), θ)
  let H (p : AngularParameter × ℝ) :=
    angularSmoothKernel p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 n
  have hH : ContinuousOn H angularParameterDomain := continuousOn_angularSmoothKernel n
  have hc : Continuous pack := continuous_const.prodMk continuous_id
  have hm : MapsTo pack (Ioo 0 Real.pi) angularParameterDomain := fun _ _ ↦ ht
  have h : ContinuousOn (H ∘ pack) (Ioo 0 Real.pi) := hH.comp hc.continuousOn hm
  exact h

/-- The first three time derivative orders are continuous in the interior angle. -/
theorem continuousOn_iteratedDeriv_whittakerAngularKernel {ε μ s : ℂ} {t : ℝ}
    (ht : 0 < t) {n : ℕ} (hn : n ≤ 2) :
    ContinuousOn (fun θ ↦ iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t)
      (Ioo 0 Real.pi) := by
  have hP := continuousOn_angularSmoothKernel_angle ε μ s ht n
  let A (θ : ℝ) : ℂ := Real.sin θ
  have hsin : Continuous A := continuous_ofReal.comp Real.continuous_sin
  have hc : ContinuousOn (fun _ : ℝ ↦ s - 1) (Ioo 0 Real.pi) := continuousOn_const
  have hslit (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) : A θ ∈ slitPlane := by
    have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
    exact Complex.ofReal_mem_slitPlane.mpr hu
  have hpow : ContinuousOn (fun θ ↦ A θ ^ (s - 1)) (Ioo 0 Real.pi) :=
    hsin.continuousOn.cpow hc hslit
  have hΓ : ContinuousOn (fun _ : ℝ ↦ Gamma (2 * s)) (Ioo 0 Real.pi) := continuousOn_const
  refine ((hpow.mul hΓ).mul hP).congr ?_
  intro θ hθ
  exact iteratedDeriv_whittakerAngularKernel_eq_cpow_mul
    (ε := ε) (μ := μ) (s := s) (t := t) (θ := θ) ht hθ hn

private theorem exists_bound_angularSmoothKernel {K : Set AngularParameter}
    (hK : IsCompact K) (hpos : ∀ p ∈ K, 0 < p.2.2.2 ∧ 0 < p.2.2.1.re) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ θ ∈ Icc 0 Real.pi, ∀ n : ℕ, n ≤ 2 →
      ‖Gamma (2 * p.2.2.1) * angularSmoothKernel p.1 p.2.1 p.2.2.1 p.2.2.2 θ n‖ ≤ C := by
  let D := K ×ˢ Icc (0 : ℝ) Real.pi
  let B (p : AngularParameter × ℝ) (i : ℕ) :=
    ‖Gamma (2 * p.1.2.2.1) * angularSmoothKernel p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 i‖
  let F (p : AngularParameter × ℝ) := B p 0 + B p 1 + B p 2
  have hsub : D ⊆ angularParameterDomain := fun p hp ↦ (hpos p.1 hp.1).1
  have hΓ : ContinuousOn (fun p : AngularParameter × ℝ ↦ Gamma (2 * p.1.2.2.1)) D := by
    intro p hp
    have hr : 0 < p.1.2.2.1.re := (hpos p.1 hp.1).2
    have hpole (k : ℕ) : 2 * p.1.2.2.1 ≠ -(k : ℂ) := by
      intro hk
      have hre := congrArg Complex.re hk
      simp at hre
      linarith
    have hc : Continuous (fun p : AngularParameter × ℝ ↦ 2 * p.1.2.2.1) := by fun_prop
    have hcomp : ContinuousAt (Gamma ∘ fun q : AngularParameter × ℝ ↦ 2 * q.1.2.2.1) p :=
      (differentiableAt_Gamma _ hpole).continuousAt.tendsto.comp (hc.tendsto p)
    exact hcomp.continuousWithinAt
  have hB (n : ℕ) : ContinuousOn (fun p ↦ B p n) D :=
    (hΓ.mul ((continuousOn_angularSmoothKernel n).mono hsub)).norm
  have hF : ContinuousOn F D := ((hB 0).add (hB 1)).add (hB 2)
  obtain ⟨C, hC⟩ := ((hK.prod isCompact_Icc).image_of_continuousOn hF).bddAbove
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro p hp θ hθ n hn
  have h := (hC ⟨(p, θ), ⟨hp, hθ⟩, rfl⟩).trans (le_max_left C 1)
  have h₀ : 0 ≤ B (p, θ) 0 := norm_nonneg _
  have h₁ : 0 ≤ B (p, θ) 1 := norm_nonneg _
  have h₂ : 0 ≤ B (p, θ) 2 := norm_nonneg _
  dsimp only [F] at h
  interval_cases n <;> linarith

/-- On a compact parameter set, the angular kernel and its first two time derivatives
are uniformly dominated by the same power of the sine. The tuple is (ε, μ, s, t). -/
theorem exists_norm_iteratedDeriv_whittakerAngularKernel_le
    {K : Set (ℂ × ℂ × ℂ × ℝ)} (hK : IsCompact K) {σ : ℝ} (hσ : 0 < σ)
    (ht : ∀ p ∈ K, 0 < p.2.2.2) (hs : ∀ p ∈ K, σ ≤ p.2.2.1.re) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ θ ∈ Ioo 0 Real.pi, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedDeriv n (fun v ↦ whittakerAngularKernel p.1 p.2.1 p.2.2.1 v θ)
        p.2.2.2‖ ≤ C * Real.sin θ ^ (σ - 1) := by
  obtain ⟨C, hC, hB⟩ := exists_bound_angularSmoothKernel hK
    (fun p hp ↦ ⟨ht p hp, hσ.trans_le (hs p hp)⟩)
  refine ⟨C, hC, ?_⟩
  intro p hp θ hθ n hn
  have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have hpow : ‖(Real.sin θ : ℂ) ^ (p.2.2.1 - 1)‖ = Real.sin θ ^ (p.2.2.1.re - 1) := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]
  rw [iteratedDeriv_whittakerAngularKernel_eq_cpow_mul (ht p hp) hθ hn,
    mul_assoc ((Real.sin θ : ℂ) ^ (p.2.2.1 - 1)), norm_mul, hpow]
  have hpows := Real.rpow_le_rpow_of_exponent_ge hu (Real.sin_le_one θ)
    (sub_le_sub_right (hs p hp) 1)
  calc
    _ ≤ Real.sin θ ^ (σ - 1) * C :=
      mul_le_mul hpows (hB p hp θ ⟨hθ.1.le, hθ.2.le⟩ n hn)
        (norm_nonneg _) (Real.rpow_nonneg hu.le _)
    _ = _ := mul_comm _ _

/-- At fixed complex parameters, a compact time interval bounded away from zero
gives a single integrable sine-power bound on the first three time derivative orders. -/
theorem exists_norm_iteratedDeriv_whittakerAngularKernel_le_of_mem_Icc {ε μ s : ℂ} {a b : ℝ}
    (ha : 0 < a) (hs : 0 < s.re) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc a b, ∀ θ ∈ Ioo 0 Real.pi, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t‖ ≤
        C * |Real.sin θ| ^ (s.re - 1) := by
  let pack (v : ℝ) : ℂ × ℂ × ℂ × ℝ := (ε, μ, s, v)
  have hc : Continuous pack := by fun_prop
  have ht (p : ℂ × ℂ × ℂ × ℝ) (hp : p ∈ pack '' Icc a b) : 0 < p.2.2.2 := by
    obtain ⟨v, hv, rfl⟩ := hp
    exact ha.trans_le hv.1
  have hs' (p : ℂ × ℂ × ℂ × ℝ) (hp : p ∈ pack '' Icc a b) : s.re ≤ p.2.2.1.re := by
    obtain ⟨v, _, rfl⟩ := hp
    exact le_rfl
  obtain ⟨C, hC, hB⟩ := exists_norm_iteratedDeriv_whittakerAngularKernel_le
    (isCompact_Icc.image hc) hs ht hs'
  refine ⟨C, hC, ?_⟩
  intro t ht θ hθ n hn
  have hsin := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  simpa only [abs_of_pos hsin] using hB (pack t) ⟨t, ht, rfl⟩ θ hθ n hn

end TauCeti
