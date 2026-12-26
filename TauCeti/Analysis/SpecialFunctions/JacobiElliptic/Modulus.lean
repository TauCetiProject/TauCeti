/-
Copyright (c) 2026 witeg4. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: witeg4
-/
module

public import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Epsilon
public import TauCeti.NumberTheory.ModularForms.ModularLambda.Theta
import TauCeti.Analysis.ODE.Complex.OrdinaryPoint
import TauCeti.Analysis.SpecialFunctions.JacobiElliptic.Derivative
import TauCeti.Analysis.SpecialFunctions.JacobiTheta.Product
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Dependence of the Jacobian elliptic functions on the squared modulus

Two parameters in the upper half-plane with the same modular lambda value give the same
Glaisher quotients, including their values at vanishing denominators. They also give the same
Jacobi epsilon function away from its poles. These identities let the functions descend from
the upper half-plane parameter to the modulus.

The initial values and the second-order differential equation for `sn` give uniqueness near
the origin (Armitage and Eberlein, *Elliptic Functions*, §5.2). The quadratic relations fix
`cn` and `dn` there using their values at zero. The identity theorem extends the equality after
clearing the Neville theta denominators.
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

open TauCeti.ModularForm (modularLambda modularLambda_eq_thetaModulus_sq)

private theorem eventually_nevilleTheta_n_ne_zero {τ : ℂ} (hτ : 0 < τ.im) :
    ∀ᶠ u in 𝓝 (0 : ℂ), nevilleTheta .n τ u ≠ 0 :=
  (differentiable_nevilleTheta .n τ).continuous.continuousAt.eventually_ne
    (by simp [nevilleTheta_n_zero hτ])

private theorem eventuallyEq_jacobiSnTau {τ₁ τ₂ : ℂ} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im)
    (hm : thetaModulus τ₁ ^ 2 = thetaModulus τ₂ ^ 2) :
    jacobiSnTau τ₁ =ᶠ[𝓝 (0 : ℂ)] jacobiSnTau τ₂ := by
  obtain ⟨r, hr, hreg⟩ := Metric.eventually_nhds_iff_ball.mp
    ((eventually_nevilleTheta_n_ne_zero h₁).and (eventually_nevilleTheta_n_ne_zero h₂))
  have hzero := Metric.mem_ball_self (x := (0 : ℂ)) hr
  let g : ℂ → ℂ := fun u ↦ 1 + thetaModulus τ₁ ^ 2 - 2 * thetaModulus τ₁ ^ 2 *
    (jacobiSnTau τ₁ u ^ 2 + jacobiSnTau τ₁ u * jacobiSnTau τ₂ u + jacobiSnTau τ₂ u ^ 2)
  have han (τ : ℂ) (hu : nevilleTheta .n τ 0 ≠ 0) : AnalyticAt ℂ (jacobiSnTau τ) 0 := by
    exact (((differentiable_nevilleTheta .s τ).analyticAt 0).div
      ((differentiable_nevilleTheta .n τ).analyticAt 0) hu).congr
      (.of_forall fun u ↦ (jacobiGlaisherTau_def .s .n τ u).symm)
  have ha₁ := han τ₁ (hreg 0 hzero).1
  have ha₂ := han τ₂ (hreg 0 hzero).2
  have hg : AnalyticAt ℂ g 0 := by
    dsimp only [g]
    fun_prop
  have hfirst (τ : ℂ) (hτ : 0 < τ.im) : deriv (jacobiSnTau τ) 0 = 1 := by
    rw [(hasDerivAt_jacobiSnTau (by simp [nevilleTheta_n_zero hτ])).deriv,
      jacobiCnTau_zero hτ, jacobiDnTau_zero hτ, mul_one]
  refine Filter.eventually_of_mem (Metric.ball_mem_nhds _ hr) ?_
  refine eqOn_of_deriv_deriv_add_mul_deriv_add_mul_eq (f := fun _ ↦ 0) (g := g)
    Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected hzero analyticAt_const hg
    (fun u hu ↦ (hasDerivAt_jacobiSnTau (hreg u hu).1).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ (hasDerivAt_jacobiSnTau (hreg u hu).2).differentiableAt.differentiableWithinAt)
    (.of_forall fun u ↦ ?_) (by simp) ((hfirst τ₁ h₁).trans (hfirst τ₂ h₂).symm)
  simp only [deriv_deriv_jacobiSnTau, g, ← hm, zero_mul, add_zero]
  ring

private theorem eventuallyEq_jacobiGlaisherTau_n {τ₁ τ₂ : ℂ} (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im)
    (hm : thetaModulus τ₁ ^ 2 = thetaModulus τ₂ ^ 2) :
    ∀ᶠ u in 𝓝 (0 : ℂ), ∀ p : JacobiLetter, jacobiGlaisherTau p .n τ₁ u =
      jacobiGlaisherTau p .n τ₂ u := by
  have hc : ContinuousAt (fun u ↦ jacobiCnTau τ₁ u + jacobiCnTau τ₂ u) 0 :=
    (hasDerivAt_jacobiCnTau (by simp [nevilleTheta_n_zero h₁])).continuousAt.add
      (hasDerivAt_jacobiCnTau (by simp [nevilleTheta_n_zero h₂])).continuousAt
  have hd : ContinuousAt (fun u ↦ jacobiDnTau τ₁ u + jacobiDnTau τ₂ u) 0 :=
    (hasDerivAt_jacobiDnTau (by simp [nevilleTheta_n_zero h₁])).continuousAt.add
      (hasDerivAt_jacobiDnTau (by simp [nevilleTheta_n_zero h₂])).continuousAt
  filter_upwards [eventuallyEq_jacobiSnTau h₁ h₂ hm, eventually_nevilleTheta_n_ne_zero h₁,
    eventually_nevilleTheta_n_ne_zero h₂,
    hc.eventually_ne (y := 0) (by norm_num [jacobiCnTau_zero h₁, jacobiCnTau_zero h₂]),
    hd.eventually_ne (y := 0) (by norm_num [jacobiDnTau_zero h₁, jacobiDnTau_zero h₂])]
    with u hs hn₁ hn₂ hc' hd' p
  cases p with
  | s => exact hs
  | c =>
    apply (mul_left_cancel₀ hc' (b := jacobiCnTau τ₁ u) (c := jacobiCnTau τ₂ u))
    have hsq₁ := jacobiSnTau_sq_add_jacobiCnTau_sq hn₁
    rw [hs] at hsq₁
    linear_combination hsq₁ - jacobiSnTau_sq_add_jacobiCnTau_sq hn₂
  | d =>
    apply (mul_left_cancel₀ hd' (b := jacobiDnTau τ₁ u) (c := jacobiDnTau τ₂ u))
    have hsq₁ := jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hn₁
    rw [hm, hs] at hsq₁
    linear_combination hsq₁ - jacobiDnTau_sq_add_thetaModulus_sq_mul_jacobiSnTau_sq hn₂
  | n => rw [jacobiGlaisherTau_self .n τ₁ u hn₁, jacobiGlaisherTau_self .n τ₂ u hn₂]

private theorem nevilleTheta_mul_eq_of_modularLambda_eq {τ₁ τ₂ : ℂ}
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) (hlambda : modularLambda τ₁ = modularLambda τ₂)
    (p q : JacobiLetter) (u : ℂ) :
    nevilleTheta p τ₁ u * nevilleTheta q τ₂ u =
      nevilleTheta p τ₂ u * nevilleTheta q τ₁ u := by
  have hm : thetaModulus τ₁ ^ 2 = thetaModulus τ₂ ^ 2 := by
    simpa only [modularLambda_eq_thetaModulus_sq h₁, modularLambda_eq_thetaModulus_sq h₂]
      using hlambda
  have han (p q : JacobiLetter) (a b : ℂ) :
      AnalyticOnNhd ℂ (fun z ↦ nevilleTheta p a z * nevilleTheta q b z) univ :=
    fun z _ ↦ ((differentiable_nevilleTheta p a).analyticAt z).mul
      ((differentiable_nevilleTheta q b).analyticAt z)
  refine congrFun ((han p q τ₁ τ₂).eq_of_eventuallyEq (han p q τ₂ τ₁) (z₀ := 0) ?_) u
  filter_upwards [eventuallyEq_jacobiGlaisherTau_n h₁ h₂ hm, eventually_nevilleTheta_n_ne_zero h₁,
    eventually_nevilleTheta_n_ne_zero h₂] with z h hn₁ hn₂
  have hp := congrArg₂ (· * ·) (h p) (h q).symm
  simp only [jacobiGlaisherTau_def, div_mul_div_comm] at hp
  rw [mul_comm (nevilleTheta .n τ₂ z)] at hp
  exact (div_left_inj₀ (mul_ne_zero hn₁ hn₂)).mp hp

/-- At equal modular lambda values, each Neville theta vanishes at the same arguments. -/
theorem nevilleTheta_eq_zero_iff_of_modularLambda_eq {τ₁ τ₂ : ℂ}
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) (hlambda : modularLambda τ₁ = modularLambda τ₂)
    (p : JacobiLetter) (u : ℂ) :
    nevilleTheta p τ₁ u = 0 ↔ nevilleTheta p τ₂ u = 0 := by
  have forward {a b : ℂ} (ha : 0 < a.im) (hb : 0 < b.im) (hab : modularLambda a = modularLambda b)
      (hp : nevilleTheta p a u = 0) : nevilleTheta p b u = 0 := by
    obtain ⟨q, hpq⟩ : ∃ q : JacobiLetter, p ≠ q := by
      cases p
      · exact ⟨.n, by decide⟩
      all_goals exact ⟨.s, by decide⟩
    have hq := nevilleTheta_ne_zero_of_eq_zero ha hpq hp
    have hc := nevilleTheta_mul_eq_of_modularLambda_eq ha hb hab p q u
    rw [hp, zero_mul, eq_comm, mul_eq_zero] at hc
    exact hc.resolve_right hq
  exact ⟨forward h₁ h₂ hlambda, forward h₂ h₁ hlambda.symm⟩

/-- All Glaisher quotients depend on the upper half-plane parameter only through modular lambda.
The equality holds at zeros of the denominator as well. -/
theorem jacobiGlaisherTau_eq_of_modularLambda_eq {τ₁ τ₂ : ℂ}
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) (hlambda : modularLambda τ₁ = modularLambda τ₂)
    (p q : JacobiLetter) : jacobiGlaisherTau p q τ₁ = jacobiGlaisherTau p q τ₂ := by
  funext u
  have hq := nevilleTheta_eq_zero_iff_of_modularLambda_eq h₁ h₂ hlambda q u
  simp only [jacobiGlaisherTau_def]
  by_cases hn : nevilleTheta q τ₁ u = 0
  · rw [hn, hq.mp hn, div_zero, div_zero]
  · exact (div_eq_div_iff hn (mt hq.mpr hn)).mpr
      (nevilleTheta_mul_eq_of_modularLambda_eq h₁ h₂ hlambda p q u)

/-- At equal modular lambda values, Jacobi's epsilon functions agree away from their poles. -/
theorem jacobiEpsilonTau_eq_of_modularLambda_eq {τ₁ τ₂ u : ℂ}
    (h₁ : 0 < τ₁.im) (h₂ : 0 < τ₂.im) (hlambda : modularLambda τ₁ = modularLambda τ₂)
    (hu : nevilleTheta .n τ₁ u ≠ 0) : jacobiEpsilonTau τ₁ u = jacobiEpsilonTau τ₂ u := by
  let poles : Set ℂ := {z | nevilleTheta .n τ₁ z = 0}
  have hcount : poles.Countable := by
    refine (countable_range (fun mn : ℤ × ℤ ↦
      ((mn.1 : ℝ) + (((mn.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * τ₁) * Real.pi *
        jacobiThetaThree 0 τ₁ ^ 2)).mono ?_
    intro z hz
    obtain ⟨m, n, hmn⟩ := (nevilleTheta_eq_zero_iff_zeroOffset h₁ .n z).mp hz
    refine ⟨(m, n), ?_⟩
    have h₃ : jacobiThetaThree 0 τ₁ ^ 2 ≠ 0 :=
      pow_ne_zero _ (jacobiThetaThree_zero_ne_zero h₁)
    simpa only [JacobiLetter.zeroOffset_n, add_zero] using ((div_eq_iff h₃).mp hmn).symm
  have hopen : IsOpen polesᶜ := isOpen_ne_fun
    (differentiable_nevilleTheta .n τ₁).continuous continuous_const
  have hconn := (hcount.isConnected_compl_of_one_lt_rank
    (by simp [Complex.rank_real_complex])).isPreconnected
  have hd₁ (z : ℂ) (hz : z ∈ polesᶜ) := (hasDerivAt_jacobiEpsilonTau hz).1
  have hd₂ (z : ℂ) (hz : z ∈ polesᶜ) :=
    (hasDerivAt_jacobiEpsilonTau
      (mt (nevilleTheta_eq_zero_iff_of_modularLambda_eq h₁ h₂ hlambda .n z).mpr hz)).1
  refine hopen.eqOn_of_deriv_eq hconn
    (fun z hz ↦ (hd₁ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hd₂ z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ ?_) (x := 0) (by simp [poles, nevilleTheta_n_zero h₁])
    (by simp [jacobiEpsilonTau_zero]) hu
  rw [(hd₁ z hz).deriv, (hd₂ z hz).deriv]
  exact congrArg (· ^ 2)
    (congrFun (jacobiGlaisherTau_eq_of_modularLambda_eq h₁ h₂ hlambda .d .n) z)

end TauCeti
