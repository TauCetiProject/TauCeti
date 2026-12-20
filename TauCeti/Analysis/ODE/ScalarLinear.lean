/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import TauCeti.Analysis.Calculus.MeanValue

/-!
# Solutions of a scalar linear equation

An absolutely continuous solution of `f' = k • f` almost everywhere on a compact real interval
is the exponential solution with its prescribed initial value. No differentiability at every
point, nor an integrability assumption on a separately supplied velocity, is needed.
The product `exp (-k * t) • f t` has zero derivative almost everywhere, so the AC
fundamental theorem of calculus makes this product constant on the entire interval.

For imaginary `k`, this identifies plane curves whose velocity is a fixed rotation and scaling
of their position relative to a center. Such equations describe equality in the area–energy
inequality for closed plane curves.

For a continuous, time-dependent real coefficient `g`, a differentiable solution of `P' = g • P`
on an interval `J`, open or closed, is `P t = exp (∫ₛᵗ g) • P s` for all `s, t ∈ J`
(`TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul`), by the integrating factor
`exp (-∫ₛᵘ g)`. For a constant coefficient `c`, a function with `v' = c • v` within `[[s, t]]`
at every time between `s` and `t` is `v t = exp (c (t - s)) • v s`
(`TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul`); in particular, a function with `v' = c • v`
within `Iic a` at every time `τ ≤ a` is `v τ = exp (c (τ - a)) • v a` for `τ ≤ a`
(`TauCeti.eq_exp_smul_of_hasDerivWithinAt_smul_of_le`). For a continuous forcing `g`, the
function `c exp (K (t - a)) + ∫ s in a..t, exp (K (t - s)) g s` solves the forced equation
`B' = K B + g` with `B a = c` (`TauCeti.hasDerivAt_mul_exp_add_integral_exp_mul`).

For a complex coefficient `k` with a known primitive `A` on a preconnected set of times `s`, a
solution of `f' = k • f` within `s` is `f b = exp (A b - A a) • f a` for all `a, b ∈ s`
(`IsPreconnected.eq_exp_sub_smul_of_hasDerivWithinAt`). With `A t = t i`, this says that a
solution of `f' = i f` is rotated by the angle `b - a`.
-/

public section

open Filter MeasureTheory Set Complex
open scoped Topology

namespace AbsolutelyContinuousOnInterval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {f : ℝ → E} {a b : ℝ} {k : ℂ}

/-- An absolutely continuous solution of `f' = k • f` almost everywhere is the exponential
solution, at every point of its parameter interval. The interval may have either orientation. -/
theorem eq_exp_smul_of_ae_hasDerivAt_smul (hf : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (k • f t) t)
    {t : ℝ} (ht : t ∈ uIcc a b) :
    f t = exp (k * (t - a)) • f a := by
  let q : ℝ → E := fun u ↦ exp (-k * u) • f u
  have he : ContDiff ℝ 1 (fun u : ℝ ↦ exp (-k * u)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
  have hq : AbsolutelyContinuousOnInterval q a b := by
    exact (he.contDiffOn.absolutelyContinuousOnInterval.smul hf).congr
      (fun u _ ↦ by simp [q])
  have hz : ∀ᵐ u, u ∈ uIoc a b → HasDerivAt q 0 u := by
    filter_upwards [hd] with u hu hmem
    have he' := (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-k)).cexp)
    convert he'.fun_smul (hu hmem) using 1 <;> simp only [q, ofRealCLM_apply, ofReal_one]
    simp [smul_smul]
  have hz' : ∀ᵐ u, u ∈ uIcc a b → HasDerivAt q 0 u := by
    filter_upwards [hz, volume.ae_ne (min a b)] with u hu hne hmem
    exact hu ⟨lt_of_le_of_ne hmem.1 hne.symm, hmem.2⟩
  obtain ⟨C, hC⟩ := hq.const_of_ae_hasDerivAt_zero hz'
  have hqt : q t = q a := (hC t ht).trans (hC a left_mem_uIcc).symm
  have hcancel (u : ℝ) : exp (k * u) • q u = f u := by
    simp only [q, smul_smul, ← exp_add, neg_mul, add_neg_cancel, exp_zero, one_smul]
  calc
    f t = exp (k * t) • q a := by rw [← hcancel t, hqt]
    _ = exp (k * (t - a)) • f a := by
      dsimp only [q]
      rw [smul_smul, ← exp_add]
      congr 2
      ring

/-- An absolutely continuous curve has velocity `k • (f - c)` almost everywhere exactly
when it is an exponential curve about `c`, with arbitrary amplitude in the complex normed space. -/
theorem ae_hasDerivAt_smul_sub_iff (hf : AbsolutelyContinuousOnInterval f a b) (c : E) (k : ℂ) :
    (∀ᵐ t, t ∈ uIoc a b → HasDerivAt f (k • (f t - c)) t) ↔
      ∃ w : E, ∀ t ∈ uIcc a b, f t = c + exp (k * t) • w := by
  constructor
  · intro hd
    have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ ↦ c) a b :=
      (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval
    have hg := hf.fun_sub hc
    have hgd : ∀ᵐ t, t ∈ uIoc a b →
        HasDerivAt (fun u ↦ f u - c) (k • (f t - c)) t := by
      filter_upwards [hd] with t ht hmem
      exact (ht hmem).sub_const c
    refine ⟨exp (-k * a) • (f a - c), fun t ht ↦ ?_⟩
    have hsol := hg.eq_exp_smul_of_ae_hasDerivAt_smul hgd ht
    calc
      f t = c + exp (k * (t - a)) • (f a - c) := by
        exact (sub_eq_iff_eq_add.mp hsol).trans (add_comm _ _)
      _ = c + exp (k * t) • (exp (-k * a) • (f a - c)) := by
        rw [smul_smul, ← exp_add]
        congr 3
        ring
  · rintro ⟨w, hw⟩
    filter_upwards [volume.ae_ne (max a b)] with t hne ht
    have ht' : t ∈ Ioo (min a b) (max a b) := ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩
    have heq : f =ᶠ[𝓝 t] (fun u : ℝ ↦ c + exp (k * u) • w) :=
      Filter.mem_of_superset (Ioo_mem_nhds ht'.1 ht'.2) fun u hu ↦ hw u (Ioo_subset_Icc_self hu)
    have hd := (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul k).cexp.smul_const w).const_add c
    have hvalue := hw t (uIoc_subset_uIcc ht)
    convert hd.congr_of_eventuallyEq heq using 1
    simp only [ofRealCLM_apply, ofReal_one, mul_one, hvalue]
    simp [smul_smul, mul_comm]

end AbsolutelyContinuousOnInterval

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Integrating factor.** On an order-connected set `J`, a solution of the linear equation
`P' = g • P` within `J`, with real coefficient `g` continuous on `J`, satisfies
`P t = exp (∫ₛᵗ g) • P s` for all `s, t ∈ J`, in either order. -/
theorem eq_exp_integral_smul_of_hasDerivWithinAt_smul {J : Set ℝ} (hJc : J.OrdConnected)
    {g : ℝ → ℝ} (hg : ContinuousOn g J) {P : ℝ → V}
    (hP : ∀ u ∈ J, HasDerivWithinAt P (g u • P u) J u) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    P t = Real.exp (∫ u in s..t, g u) • P s := by
  -- Work on the interval `[[s, t]] ⊆ J`, and extend `g` continuously from it to all of `ℝ`, so
  -- that its primitive `G` is differentiable everywhere.
  have hsub : uIcc s t ⊆ J := hJc.uIcc_subset hs ht
  have hle : s ⊓ t ≤ s ⊔ t := inf_le_sup
  set g' : ℝ → ℝ := fun u ↦ g (projIcc (s ⊓ t) (s ⊔ t) hle u)
  have hg' : Continuous g' :=
    (hg.mono hsub).comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun u ↦ Subtype.mem _
  have hgg' (u : ℝ) (hu : u ∈ uIcc s t) : g' u = g u := by
    simp only [g', projIcc_of_mem hle hu]
  set G : ℝ → ℝ := fun u ↦ ∫ τ in s..u, g' τ
  -- `u ↦ e^{-G u} P u` has zero derivative within `[[s, t]]`, so it is constant there.
  have hderiv (u : ℝ) (hu : u ∈ uIcc s t) :
      HasDerivWithinAt (fun u ↦ Real.exp (-G u) • P u) 0 (uIcc s t) u := by
    have hG := (hg'.integral_hasStrictDerivAt s u).hasDerivAt.hasDerivWithinAt (s := uIcc s t)
    refine (hG.neg.exp.smul ((hP u (hsub hu)).mono hsub)).congr_deriv ?_
    rw [hgg' u hu]
    module
  have hconst : Real.exp (-G t) • P t = Real.exp (-G s) • P s := by
    have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv (fun _ _ ↦ norm_zero.le)
      (convex_uIcc s t) left_mem_uIcc right_mem_uIcc
    rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at h
  have hGs : G s = 0 := intervalIntegral.integral_same
  have hGt : G t = ∫ u in s..t, g u := intervalIntegral.integral_congr fun u hu ↦ hgg' u hu
  rw [hGs, neg_zero, Real.exp_zero, one_smul] at hconst
  rw [← hconst, smul_smul, ← Real.exp_add, ← hGt, add_neg_cancel, Real.exp_zero, one_smul]

/-- **Constant-coefficient solutions.** If `v' = c • v` within `[[s, t]]` at every time between
`s` and `t`, then `v t = exp (c (t - s)) • v s`. The times `s` and `t` may come in either order,
and only one-sided derivatives are needed at the endpoints. -/
theorem eq_exp_smul_of_hasDerivWithinAt_smul {v : ℝ → V} {c s t : ℝ}
    (hv : ∀ τ ∈ uIcc s t, HasDerivWithinAt v (c • v τ) (uIcc s t) τ) :
    v t = Real.exp (c * (t - s)) • v s := by
  have h := eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_uIcc continuousOn_const hv
    left_mem_uIcc right_mem_uIcc
  rwa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h

/-- A scalar solution of `μ f' + f = 0` at positive times, continuous at zero from the right,
equals its initial value multiplied by `exp (-t / μ)` for every positive time. If `μ = 0`,
the equation forces the whole nonnegative-time curve to vanish. -/
theorem eq_exp_mul_of_mul_deriv_add_eq_zero {f : ℝ → ℝ}
    (hc : ContinuousOn f (Ici 0)) (hd : ∀ s > 0, DifferentiableAt ℝ f s)
    {μ t : ℝ} (ht : 0 < t) (he : ∀ s > 0, μ * deriv f s + f s = 0) :
    f t = Real.exp (-(t * μ⁻¹)) * f 0 := by
  have hder (s : ℝ) (hs : 0 < s) : HasDerivAt f (-(μ⁻¹) * f s) s := by
    apply (hd s hs).hasDerivAt.congr_deriv
    by_cases hμ : μ = 0
    · have hev : f =ᶠ[𝓝 s] (fun _ ↦ 0) := by
        filter_upwards [Ioi_mem_nhds hs] with r hr
        simpa only [hμ, zero_mul, zero_add] using he r hr
      rw [hev.deriv_eq]
      simp [hμ]
    · apply (mul_left_cancel₀ hμ)
      rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hμ, neg_one_mul]
      exact eq_neg_of_add_eq_zero_left (he s hs)
  have hf (s : ℝ) (hs : 0 < s) : f t = Real.exp (-(μ⁻¹) * (t - s)) * f s := by
    simpa only [smul_eq_mul] using
      eq_exp_smul_of_hasDerivWithinAt_smul (c := -(μ⁻¹)) (s := s) (t := t)
        (fun r hr ↦ (hder r (lt_min hs ht |>.trans_le hr.1)).hasDerivWithinAt)
  have hce : ContinuousAt (fun s : ℝ ↦ Real.exp (-(μ⁻¹) * (t - s))) 0 := by fun_prop
  have hlim : Tendsto (fun s ↦ Real.exp (-(μ⁻¹) * (t - s)) * f s) (𝓝[>] 0)
      (𝓝 (Real.exp (-(μ⁻¹) * (t - 0)) * f 0)) :=
    hce.continuousWithinAt.tendsto.mul ((hc 0 (by simp)).mono Ioi_subset_Ici_self)
  have hconst : Tendsto (fun s ↦ Real.exp (-(μ⁻¹) * (t - s)) * f s) (𝓝[>] 0) (𝓝 (f t)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hf s hs
  simpa only [sub_zero, neg_mul, mul_comm μ⁻¹ t] using tendsto_nhds_unique hconst hlim

/-- **Constant-coefficient solutions on a closed left half-line.** If `v' = c • v` within `Iic a`
at every time `τ ≤ a`, then `v τ = exp (c (τ - a)) • v a` for every `τ ≤ a`. Only a left
derivative is needed at `a`, so `v` need not solve the equation, nor be differentiable, after
time `a`. -/
theorem eq_exp_smul_of_hasDerivWithinAt_smul_of_le {v : ℝ → V} {c a : ℝ}
    (hv : ∀ τ, τ ≤ a → HasDerivWithinAt v (c • v τ) (Iic a) τ) {τ : ℝ} (hτ : τ ≤ a) :
    v τ = Real.exp (c * (τ - a)) • v a := by
  have hsub : uIcc a τ ⊆ Iic a := fun ρ hρ ↦ (uIcc_of_ge hτ ▸ hρ).2
  exact eq_exp_smul_of_hasDerivWithinAt_smul fun σ hσ ↦ (hv σ (hsub hσ)).mono hsub

/-- **Variation of constants for a scalar forced equation.** For a continuous forcing `g`, the
function `r ↦ c exp (K (r - a)) + ∫ s in a..r, exp (K (r - s)) g s` solves the scalar linear
equation `B' = K B + g`, with `B a = c`. -/
theorem hasDerivAt_mul_exp_add_integral_exp_mul {g : ℝ → ℝ} (hg : Continuous g) (a c K t : ℝ) :
    HasDerivAt (fun r ↦ c * Real.exp (K * (r - a)) +
        ∫ s in a..r, Real.exp (K * (r - s)) * g s)
      (K * (c * Real.exp (K * (t - a)) + ∫ s in a..t, Real.exp (K * (t - s)) * g s) + g t) t := by
  -- factor `exp (K r)` out of the integral, leaving an integrand independent of `r`
  have hfactor (r : ℝ) : ∫ s in a..r, Real.exp (K * (r - s)) * g s =
      Real.exp (K * r) * ∫ s in a..r, Real.exp (-K * s) * g s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    simp only [← mul_assoc, ← Real.exp_add]
    ring_nf
  simp only [hfactor]
  have hc : Continuous fun s ↦ Real.exp (-K * s) * g s := by fun_prop
  have hF := (hc.integral_hasStrictDerivAt a t).hasDerivAt
  have h₁ := (((hasDerivAt_id t).sub_const a).const_mul K).exp.const_mul c
  have h₂ := ((hasDerivAt_id t).const_mul K).exp.mul hF
  refine (h₁.add h₂).congr_deriv ?_
  have hcancel : Real.exp (K * t) * Real.exp (-K * t) = 1 := by
    rw [← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]
  simp only [id_eq]
  linear_combination g t * hcancel

end TauCeti

namespace IsPreconnected

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

/-- **Integrating factor with a given primitive.** On a preconnected set of times `s`, let `A` be a
primitive of the complex coefficient `k` within `s`. A solution of `f' = k • f` within `s` then
satisfies `f b = exp (A b - A a) • f a` for all `a, b ∈ s`. -/
theorem eq_exp_sub_smul_of_hasDerivWithinAt {s : Set ℝ} (hs : IsPreconnected s) {A k : ℝ → ℂ}
    {f : ℝ → V} (hA : ∀ t ∈ s, HasDerivWithinAt A (k t) s t)
    (hf : ∀ t ∈ s, HasDerivWithinAt f (k t • f t) s t) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) :
    f b = exp (A b - A a) • f a := by
  -- `t ↦ exp (-A t) • f t` has zero derivative within `s`, so it is constant there.
  have h := hs.eq_of_hasDerivWithinAt_zero (f := fun t ↦ exp (-A t) • f t)
    (fun t ht ↦ ((hA t ht).neg.cexp.smul (hf t ht)).congr_deriv (by module)) hb ha
  rw [sub_eq_add_neg, exp_add, mul_smul, ← h, smul_smul, ← exp_add, add_neg_cancel, exp_zero,
    one_smul]

end IsPreconnected
