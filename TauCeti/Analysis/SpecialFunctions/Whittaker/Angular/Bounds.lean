/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import TauCeti.Analysis.SpecialFunctions.Whittaker.Angular.Kernel
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.Analysis.Calculus.IteratedDeriv.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Contiguous.Basic
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Parameters

/-!
# Uniform bounds for the angular Whittaker kernel

After factoring out the fixed power of the sine, the kernel and its first two
time derivatives extend continuously in the angular variable to both endpoints.
The factorization gives uniform bounds on compact sets of parameters.
The compact bound assumes t > 0 and 0 < σ ≤ Re s. On a positive compact
time interval with the other parameters fixed, the exponent is Re s − 1.

-/

public section

open Complex Filter Set
open scoped Topology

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
    have hreal : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 t := ofRealCLM.hasDerivAt
    simpa only [ofReal_mul, ofReal_ofNat, mul_one] using
      (hreal.const_mul (2 : ℂ)).mul_const (Real.sin θ : ℂ)
  have h := (hasDerivAt_regularizedHGFun_singleton (s - μ + k) (2 * s + k)
    ((2 * t * Real.sin θ : ℝ) : ℂ)).comp t hz
  convert h using 1
  · rfl -- Unfold shiftedKummer and the composition with the angular argument.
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
  have hreal : HasDerivAt (fun v : ℝ ↦ (v : ℂ)) 1 t := ofRealCLM.hasDerivAt
  have hphase := ((hreal.mul_const (Real.cos θ : ℂ)).add_const (μ * θ)).const_mul (ε * I)
  have h := (hphase.sub (hreal.mul_const (Real.sin θ : ℂ))).add (hlog.ofReal_comp.const_mul s)
  convert h.cexp using 1
  · rfl -- Unfold angularTimeFactor to the exponential of the phase and logarithm.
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
  · rfl -- The zero branch is the time factor times the unshifted Kummer function.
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
  · rfl -- The first branch is the time factor times the differentiated Kummer sum.
  · simp [angularSmoothKernel, div_eq_mul_inv]
    ring

private theorem whittakerAngularKernel_eq_cpow_mul {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) :
    whittakerAngularKernel ε μ s t θ =
      ((Real.sin θ : ℂ) ^ (s - 1) * Gamma (2 * s)) * angularSmoothKernel ε μ s t θ 0 := by
  have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  have ht₂ : 0 < 2 * t := mul_pos two_pos ht
  have harg : -(((2 * t * Real.sin θ : ℝ) : ℂ) / 2) = -(t * (Real.sin θ : ℂ)) := by
    push_cast
    ring
  have hpow : (((2 * t * Real.sin θ : ℝ) : ℂ) ^ s) =
      exp ((Real.log (2 * t) : ℂ) * s) * (Real.sin θ : ℂ) ^ s := by
    rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow ht₂.le,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr ht₂.ne'), ← ofReal_log ht₂.le]
  rw [whittakerAngularKernel_def, whittakerAngularNumerator_def, whittakerM_sub_half, harg,
    hpow, Complex.cpow_sub s 1 (ofReal_ne_zero.mpr hu.ne'), Complex.cpow_one]
  simp only [angularSmoothKernel, angularTimeFactor, shiftedKummer, Nat.cast_zero, add_zero,
    exp_add, sub_eq_add_neg, exp_neg]
  ring_nf

private theorem hasDerivAt_angularSmoothKernel (ε μ s : ℂ) {t : ℝ}
    (ht : t ≠ 0) (θ : ℝ) {n : ℕ} (hn : n < 2) :
    HasDerivAt (fun v ↦ angularSmoothKernel ε μ s v θ n)
      (angularSmoothKernel ε μ s t θ (n + 1)) t := by
  interval_cases n
  · exact hasDerivAt_angularSmoothKernel_zero ε μ s ht θ
  · exact hasDerivAt_angularSmoothKernel_one ε μ s ht θ

private theorem iteratedDeriv_whittakerAngularKernel_eq_cpow_mul {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) {n : ℕ} (hn : n ≤ 2) :
    iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t =
      ((Real.sin θ : ℂ) ^ (s - 1) * Gamma (2 * s)) * angularSmoothKernel ε μ s t θ n := by
  let F (i : ℕ) (v : ℝ) :=
    ((Real.sin θ : ℂ) ^ (s - 1) * Gamma (2 * s)) * angularSmoothKernel ε μ s v θ i
  have heq : (fun v ↦ whittakerAngularKernel ε μ s v θ) =ᶠ[𝓝 t] F 0 :=
    (eventually_gt_nhds ht).mono fun _ hv ↦ whittakerAngularKernel_eq_cpow_mul hv hθ
  exact (heq.iteratedDeriv_eq n).trans
    (iteratedDeriv_eqOn_of_derivative_tower (F := F) isOpen_Ioi
      (fun i hi v (hv : 0 < v) ↦
        (hasDerivAt_angularSmoothKernel ε μ s hv.ne' θ (hi.trans_le hn)).const_mul _) ht)

/-- At positive time and an angle in (0, π), the angular Whittaker kernel's time derivative
of order n < 2 has derivative given by order n + 1. -/
theorem hasDerivAt_iteratedDeriv_whittakerAngularKernel {ε μ s : ℂ} {t θ : ℝ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) {n : ℕ} (hn : n < 2) :
    HasDerivAt (iteratedDeriv n fun v ↦ whittakerAngularKernel ε μ s v θ)
      (iteratedDeriv (n + 1) (fun v ↦ whittakerAngularKernel ε μ s v θ) t) t := by
  rw [iteratedDeriv_whittakerAngularKernel_eq_cpow_mul ht hθ (by omega : n + 1 ≤ 2)]
  refine HasDerivAt.congr_of_eventuallyEq
    ((hasDerivAt_angularSmoothKernel ε μ s ht.ne' θ hn).const_mul _) ?_
  exact (eventually_gt_nhds ht).mono fun _ hv ↦
    iteratedDeriv_whittakerAngularKernel_eq_cpow_mul hv hθ hn.le

private abbrev AngularParameter := ℂ × ℂ × ℂ × ℝ

private def angularParameterDomain : Set (AngularParameter × ℝ) :=
  {p | 0 < p.1.2.2.2}

private theorem mem_angularParameterDomain {p : AngularParameter × ℝ} :
    p ∈ angularParameterDomain ↔ 0 < p.1.2.2.2 := by
  simp only [angularParameterDomain, mem_ofPred_eq]

private theorem continuousOn_angularTimeFactor :
    ContinuousOn (fun p : AngularParameter × ℝ ↦
      angularTimeFactor p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2)
      angularParameterDomain := by
  let t (p : AngularParameter × ℝ) := p.1.2.2.2
  have hc : Continuous (fun p : AngularParameter × ℝ ↦ 2 * t p) := by fun_prop
  have hlog : ContinuousOn (fun p : AngularParameter × ℝ ↦
      (Real.log (2 * t p) : ℂ)) angularParameterDomain := by
    intro p hp
    have htp : 0 < t p := mem_angularParameterDomain.mp hp
    have hl : ContinuousAt (Real.log ∘ fun q : AngularParameter × ℝ ↦ 2 * t q) p :=
      ContinuousAt.comp (f := fun q : AngularParameter × ℝ ↦ 2 * t q) (x := p)
        (Real.continuousAt_log (mul_pos two_pos htp).ne') hc.continuousAt
    exact (continuous_ofReal.continuousAt.comp hl).continuousWithinAt
  have hphase : Continuous (fun p : AngularParameter × ℝ ↦
      p.1.1 * I * ((t p : ℂ) * (Real.cos p.2 : ℂ) + p.1.2.1 * p.2) -
        t p * (Real.sin p.2 : ℂ)) := by fun_prop
  have hs : Continuous (fun p : AngularParameter × ℝ ↦ p.1.2.2.1) := by fun_prop
  simp only [angularTimeFactor]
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
  have ha : Continuous (fun p ↦ s p - μ p) := hs.sub hμ
  have hz : Continuous (fun p : AngularParameter × ℝ ↦
      ((2 * t p * Real.sin p.2 : ℝ) : ℂ)) := by fun_prop
  have hK (k : ℕ) : ContinuousOn
      (fun p : AngularParameter × ℝ ↦ shiftedKummer (μ p) (s p) (t p) p.2 k) D := by
    have hα : Continuous (fun p : AngularParameter × ℝ ↦ s p - μ p + (k : ℂ)) := by fun_prop
    have hβ : Continuous (fun p : AngularParameter × ℝ ↦ 2 * s p + (k : ℂ)) := by fun_prop
    simp only [shiftedKummer]
    exact (hα.regularizedHGFun_singleton hβ hz).continuousOn
  have hP := continuousOn_angularTimeFactor
  have htC : Continuous (fun p : AngularParameter × ℝ ↦ (t p : ℂ)) := by fun_prop
  have ht₀ (p : AngularParameter × ℝ) (hp : p ∈ D) : (t p : ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (mem_angularParameterDomain.mp hp).ne'
  have hr₀ : Continuous (fun p : AngularParameter × ℝ ↦
      ε p * I * (Real.cos p.2 : ℂ) - (Real.sin p.2 : ℂ)) := by fun_prop
  have hr : ContinuousOn (fun p : AngularParameter × ℝ ↦
      angularTimeRate (ε p) (s p) (t p) p.2) D := by
    simp only [angularTimeRate]
    exact hr₀.continuousOn.add (hs.continuousOn.div htC.continuousOn ht₀)
  have hb : ContinuousOn (fun p : AngularParameter × ℝ ↦ 2 * (Real.sin p.2 : ℂ)) D :=
    (by fun_prop : Continuous (fun p : AngularParameter × ℝ ↦ 2 * (Real.sin p.2 : ℂ))).continuousOn
  have ha' := ha.continuousOn (s := D)
  have hc : ContinuousOn (fun p : AngularParameter × ℝ ↦ s p / (t p : ℂ) ^ 2) D :=
    hs.continuousOn.div (htC.pow 2).continuousOn (fun p hp ↦ pow_ne_zero 2 (ht₀ p hp))
  cases n with
  | zero =>
    simp only [angularSmoothKernel]
    exact hP.mul (hK 0)
  | succ n =>
    cases n with
    | zero =>
      simp only [angularSmoothKernel]
      exact hP.mul ((hr.mul (hK 0)).add ((hb.mul ha').mul (hK 1)))
    | succ n =>
      simp only [angularSmoothKernel]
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
  have hm : MapsTo pack (Ioo 0 Real.pi) angularParameterDomain :=
    fun _ _ ↦ mem_angularParameterDomain.mpr ht
  simpa only [H, pack, Function.comp_def] using hH.comp hc.continuousOn hm

/-- At positive time, the kernel and its first two time derivatives
are continuous in θ on (0, π). -/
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
    (hK : IsCompact K) (ht : ∀ p ∈ K, 0 < p.2.2.2)
    (hΓ : ContinuousOn (fun p ↦ Gamma (2 * p.2.2.1)) K) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ θ ∈ Icc 0 Real.pi, ∀ n : ℕ, n ≤ 2 →
      ‖Gamma (2 * p.2.2.1) * angularSmoothKernel p.1 p.2.1 p.2.2.1 p.2.2.2 θ n‖ ≤ C := by
  let D := K ×ˢ Icc (0 : ℝ) Real.pi
  let B (p : AngularParameter × ℝ) (i : ℕ) :=
    ‖Gamma (2 * p.1.2.2.1) * angularSmoothKernel p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2 i‖
  let F (p : AngularParameter × ℝ) := B p 0 + B p 1 + B p 2
  have hsub : D ⊆ angularParameterDomain := fun p hp ↦
    mem_angularParameterDomain.mpr (ht p.1 hp.1)
  have hΓD : ContinuousOn (fun p : AngularParameter × ℝ ↦ Gamma (2 * p.1.2.2.1)) D :=
    hΓ.comp continuous_fst.continuousOn fun _ hp ↦ hp.1
  have hB (n : ℕ) : ContinuousOn (fun p ↦ B p n) D :=
    (hΓD.mul ((continuousOn_angularSmoothKernel n).mono hsub)).norm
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

private theorem norm_iteratedDeriv_whittakerAngularKernel_eq {ε μ s : ℂ} {t θ : ℝ} {n : ℕ}
    (ht : 0 < t) (hθ : θ ∈ Ioo 0 Real.pi) (hn : n ≤ 2) :
    ‖iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t‖ =
      Real.sin θ ^ (s.re - 1) * ‖Gamma (2 * s) * angularSmoothKernel ε μ s t θ n‖ := by
  have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [iteratedDeriv_whittakerAngularKernel_eq_cpow_mul ht hθ hn,
    mul_assoc ((Real.sin θ : ℂ) ^ (s - 1)), norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hu, sub_re, one_re]

/-- On a compact set of tuples (ε, μ, s, t) with t > 0 and 0 < σ ≤ Re s, one constant
bounds the kernel and its first two time derivatives on (0, π) by a multiple of sin(θ)^(σ − 1). -/
theorem exists_norm_iteratedDeriv_whittakerAngularKernel_le
    {K : Set (ℂ × ℂ × ℂ × ℝ)} (hK : IsCompact K) {σ : ℝ} (hσ : 0 < σ)
    (ht : ∀ p ∈ K, 0 < p.2.2.2) (hs : ∀ p ∈ K, σ ≤ p.2.2.1.re) :
    ∃ C > (0 : ℝ), ∀ p ∈ K, ∀ θ ∈ Ioo 0 Real.pi, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedDeriv n (fun v ↦ whittakerAngularKernel p.1 p.2.1 p.2.2.1 v θ)
        p.2.2.2‖ ≤ C * Real.sin θ ^ (σ - 1) := by
  have hΓ : ContinuousOn (fun p : AngularParameter ↦ Gamma (2 * p.2.2.1)) K := by
    intro p hp
    have hr : 0 < p.2.2.1.re := hσ.trans_le (hs p hp)
    have hre : 0 < (2 * p.2.2.1).re := by
      simpa [Complex.mul_re] using mul_pos (by norm_num : (0 : ℝ) < 2) hr
    have hc : Continuous (fun q : AngularParameter ↦ 2 * q.2.2.1) := by fun_prop
    have hΓp := (differentiableAt_Gamma _ (Complex.ne_neg_natCast_of_re_pos hre)).continuousAt
    have hcomp : ContinuousAt (Gamma ∘ fun q : AngularParameter ↦ 2 * q.2.2.1) p :=
      ContinuousAt.comp (f := fun q : AngularParameter ↦ 2 * q.2.2.1) (x := p)
        hΓp hc.continuousAt
    exact hcomp.continuousWithinAt
  obtain ⟨C, hC, hB⟩ := exists_bound_angularSmoothKernel hK ht hΓ
  refine ⟨C, hC, ?_⟩
  intro p hp θ hθ n hn
  have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [norm_iteratedDeriv_whittakerAngularKernel_eq (ht p hp) hθ hn]
  have hpows := Real.rpow_le_rpow_of_exponent_ge hu (Real.sin_le_one θ)
    (sub_le_sub_right (hs p hp) 1)
  calc
    _ ≤ Real.sin θ ^ (σ - 1) * C :=
      mul_le_mul hpows (hB p hp θ ⟨hθ.1.le, hθ.2.le⟩ n hn)
        (norm_nonneg _) (Real.rpow_nonneg hu.le _)
    _ = _ := mul_comm _ _

/-- For arbitrary fixed ε, μ and s and 0 < a, one bound by a constant times |sin θ|^(Re s − 1)
holds on [a, b] × (0, π) for the kernel and its first two time derivatives. -/
theorem exists_norm_iteratedDeriv_whittakerAngularKernel_le_on_Icc {ε μ s : ℂ} {a b : ℝ}
    (ha : 0 < a) :
    ∃ C > (0 : ℝ), ∀ t ∈ Icc a b, ∀ θ ∈ Ioo 0 Real.pi, ∀ n : ℕ, n ≤ 2 →
      ‖iteratedDeriv n (fun v ↦ whittakerAngularKernel ε μ s v θ) t‖ ≤
        C * |Real.sin θ| ^ (s.re - 1) := by
  let pack (v : ℝ) : ℂ × ℂ × ℂ × ℝ := (ε, μ, s, v)
  have hc : Continuous pack := by fun_prop
  have ht (p : ℂ × ℂ × ℂ × ℝ) (hp : p ∈ pack '' Icc a b) : 0 < p.2.2.2 := by
    obtain ⟨v, hv, rfl⟩ := hp
    exact ha.trans_le hv.1
  have hΓ : ContinuousOn (fun p : AngularParameter ↦ Gamma (2 * p.2.2.1))
      (pack '' Icc a b) := by
    have hconst : Continuous (fun _ : AngularParameter ↦ Gamma (2 * s)) := continuous_const
    refine hconst.continuousOn.congr ?_
    rintro _ ⟨v, _, rfl⟩
    rfl
  obtain ⟨C, hC, hB⟩ := exists_bound_angularSmoothKernel (isCompact_Icc.image hc) ht hΓ
  refine ⟨C, hC, ?_⟩
  intro t ht' θ hθ n hn
  have hu := Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
  rw [norm_iteratedDeriv_whittakerAngularKernel_eq (ha.trans_le ht'.1) hθ hn,
    abs_of_pos hu, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hB (pack t) ⟨t, ht', rfl⟩ θ ⟨hθ.1.le, hθ.2.le⟩ n hn)
    (Real.rpow_nonneg hu.le _)

end TauCeti
