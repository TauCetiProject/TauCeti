/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.ODE.LyapunovStability.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.ODE.APrioriBound
import TauCeti.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Monotone
import TauCeti.Topology.Order.Interval.Basic
import TauCeti.Topology.Order.Sublevel

/-!
# Lyapunov's direct method: stability and exponential stability

Let `f` be a continuously differentiable vector field on a finite-dimensional real normed space
`E`, and `V : E → ℝ` a function, differentiable on a ball about `x₀`, that vanishes at `x₀`, is
positive at the other points of the ball, and does not increase along `f` there: its derivative
`fderiv ℝ V x (f x)` along `f` is nonpositive on the ball. Such a `V` is a *Lyapunov function*,
and `TauCeti.isLyapunovStable_of_lyapunov` shows that it makes `x₀` Lyapunov stable, with no
knowledge of the solutions of `x′ = f x` beyond the sign of that derivative.

Given `ε > 0`, pick a radius `ρ < ε` inside the ball. Since `x₀` is a strict local minimum of `V`,
every point `y` close enough to `x₀` has the following property: a preconnected set through `y`
on which `V` stays at most `V y` lies in the ball of radius `ρ`
(`TauCeti.eventually_forall_isPreconnected_subset_of_strictLocalMin`). A solution starting at such
a `y` cannot leave that ball: up to its first exit time (`IsOpen.exists_first_exit`) it stays in
the closed ball of radius `ρ`, along which `V` does not increase, so its path up to that time lies
in the open ball. Hence every solution on a bounded interval `[0, T)` stays in the closed ball of
radius `ρ`, and the a priori bound `ContDiff.exists_isIntegralCurveOn_Ici_of_isCompact` provides
the forward solution that Lyapunov stability requires.

If moreover `V` is squeezed between two multiples `a * dist x x₀ ^ 2` and `b * dist x x₀ ^ 2` of
the squared distance to `x₀`, with `a > 0`, and its derivative along `f` is at most `-κ` times
`V` for some `κ > 0`, then `TauCeti.isExponentiallyStable_of_lyapunov` shows that `x₀` is
exponentially stable. Along a solution `γ` staying in the ball, the exponential decay estimate
`TauCeti.le_mul_exp_of_hasDerivWithinAt_le_neg_mul` gives `V (γ t) ≤ V (γ 0) * exp (-(κ * t))`, and
the two quadratic bounds turn this into
`dist (γ t) x₀ ≤ √(b / a) * exp (-(κ / 2 * t)) * dist (γ 0) x₀`.
This is the form in which Lyapunov's indirect method yields exponential stability.

When the derivative of `V` along `f` vanishes on the ball, `V` is a first integral: it is constant
along every solution that stays in the ball. If moreover `V` takes values other than `V x₀`
arbitrarily close to `x₀`, then `x₀` is not asymptotically stable
(`TauCeti.not_isAsymptoticallyStable_of_fderiv_apply_eq_zero`): if `x₀` were Lyapunov stable,
forward solutions from points close to `x₀` would stay in the ball, so `V` would be constant along
them, and none from a point where `V` differs from `V x₀` could tend to `x₀`. So the hypotheses of
Lyapunov's stability theorem alone do not imply asymptotic stability; the strict and
Krasovskii–LaSalle criteria for it are in
`TauCeti.Analysis.ODE.LyapunovStability.AsymptoticStability`.

## References

* G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society, 2012, Theorem 6.13 with Lemmas 6.11 and 6.12,
  and (6.40).
* H. K. Khalil, *Nonlinear Systems*, 3rd ed., Prentice Hall, 2002, Theorem 4.10.
-/

public section

open Filter Metric Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → E} {V : E → ℝ}
  {x₀ : E} {r ρ : ℝ}

/-- A solution of `x′ = f x` on `[0, t]` is still in the ball of radius `ρ < r` about `x₀` at time
`t`, provided `V` is differentiable with nonpositive derivative along `f` on the ball of radius
`r`, and every preconnected set through `γ 0` on which `V` stays at most `V (γ 0)` lies in the
ball of radius `ρ`. -/
private theorem mem_ball_of_isIntegralCurveOn_Icc (hρr : ρ < r)
    (hV : DifferentiableOn ℝ V (ball x₀ r)) (hdec : ∀ x ∈ ball x₀ r, fderiv ℝ V x (f x) ≤ 0)
    {γ : ℝ → E} (htrap : ∀ S : Set E, IsPreconnected S → γ 0 ∈ S → (∀ z ∈ S, V z ≤ V (γ 0)) →
      S ⊆ ball x₀ ρ)
    {t : ℝ} (ht : 0 ≤ t) (hγ : IsIntegralCurveOn γ (fun _ ↦ f) (Icc 0 t)) :
    γ t ∈ ball x₀ ρ := by
  by_contra hout
  -- `τ` is the first time in `[0, t]` at which `γ` leaves the open ball of radius `ρ`.
  obtain ⟨τ, hτI, hτ0, hnot, hcl, hbefore⟩ := isOpen_ball.exists_first_exit hγ.continuousOn
    (htrap {γ 0} isPreconnected_singleton rfl (by simp) rfl) ⟨t, right_mem_Icc.2 ht, hout⟩
  have hτt : Icc 0 τ ⊆ Icc 0 t := Icc_subset_Icc_right hτI.2
  -- On `[0, τ]` the curve stays in the ball of radius `r`, where `V` does not increase along it.
  have hmaps : MapsTo γ (Icc 0 τ) (ball x₀ r) := fun u hu ↦ by
    rcases hu.2.lt_or_eq with hlt | rfl
    · exact ball_subset_ball hρr.le (hbefore u ⟨hu.1, hlt⟩)
    · exact closedBall_subset_ball hρr (closure_ball_subset_closedBall hcl)
  have hanti : AntitoneOn (V ∘ γ) (Icc 0 τ) :=
    (hγ.mono hτt).antitoneOn_comp_of_fderiv_apply_nonpos (convex_Icc 0 τ)
      (fun u hu ↦ hV.differentiableAt (isOpen_ball.mem_nhds (hmaps hu)))
      fun u hu ↦ hdec _ (hmaps (interior_subset hu))
  -- So the path up to time `τ` lies in the open ball, and `γ τ` cannot be outside it.
  have h₀ : (0 : ℝ) ∈ Icc 0 τ := left_mem_Icc.2 hτ0.le
  refine hnot (htrap (γ '' Icc 0 τ) (isPreconnected_Icc.image γ (hγ.continuousOn.mono hτt))
    (mem_image_of_mem γ h₀) ?_ (mem_image_of_mem γ (right_mem_Icc.2 hτ0.le)))
  rintro _ ⟨u, hu, rfl⟩
  exact hanti h₀ hu hu.1

/-- **Lyapunov's stability theorem.** Let `f` be a continuously differentiable vector field on a
finite-dimensional real normed space, and let `V` be differentiable on the ball of radius `r > 0`
about `x₀`, vanish at `x₀`, be positive at the other points of the ball, and have nonpositive
derivative `fderiv ℝ V x (f x)` along `f` at every point `x` of the ball. Then `x₀` is Lyapunov
stable. In particular `f x₀ = 0` (`TauCeti.IsLyapunovStable.eq_zero`).

See Teschl, *Ordinary Differential Equations and Dynamical Systems*, Theorem 6.13 and (6.40). -/
theorem isLyapunovStable_of_lyapunov [FiniteDimensional ℝ E] (hf : ContDiff ℝ 1 f) (hr : 0 < r)
    (hV : DifferentiableOn ℝ V (ball x₀ r)) (hV₀ : V x₀ = 0)
    (hpos : ∀ x ∈ ball x₀ r, x ≠ x₀ → 0 < V x) (hdec : ∀ x ∈ ball x₀ r, fderiv ℝ V x (f x) ≤ 0) :
    IsLyapunovStable f x₀ := by
  refine isLyapunovStable_iff.mpr fun ε hε ↦ ?_
  set ρ := min (ε / 2) (r / 2)
  have hρ : 0 < ρ := lt_min (half_pos hε) (half_pos hr)
  have hρr : ρ < r := (min_le_right _ _).trans_lt (half_lt_self hr)
  have hρε : ρ < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  -- `x₀` is a strict local minimum of `V`, so preconnected sets through points `x` near `x₀`
  -- along which `V` stays at most `V x` lie in the ball of radius `ρ`.
  have hmin : ∀ᶠ y in 𝓝[≠] x₀, V x₀ < V y :=
    eventually_nhdsWithin_iff.2 (eventually_of_mem (ball_mem_nhds x₀ hr) fun y hy hne ↦
      hV₀ ▸ hpos y hy hne)
  obtain ⟨δ, hδ, hδtrap⟩ := Metric.eventually_nhds_iff.1
    (eventually_forall_isPreconnected_subset_of_strictLocalMin (ball_mem_nhds x₀ hr)
      hV.continuousOn hmin (ball_mem_nhds x₀ hρ))
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  -- Every solution from `x`, on any interval of times `I` containing `[0, t]`, is in the ball of
  -- radius `ρ` at time `t`.
  have htrap : ∀ {I : Set ℝ} {γ : ℝ → E}, γ 0 = x → IsIntegralCurveOn γ (fun _ ↦ f) I →
      ∀ t, 0 ≤ t → Icc 0 t ⊆ I → γ t ∈ ball x₀ ρ := fun h₀ hγ t ht hI ↦
    mem_ball_of_isIntegralCurveOn_Icc hρr hV hdec (h₀ ▸ hδtrap hx) ht (hγ.mono hI)
  refine ⟨?_, fun γ hγ t ht ↦ ?_⟩
  · obtain ⟨γ, h₀, hγ⟩ := hf.exists_isIntegralCurveOn_Ici_of_isCompact
      (isCompact_closedBall x₀ ρ) fun T _ γ hγ h₀ t ht ↦
        ball_subset_closedBall (htrap h₀ hγ t ht.1 (Icc_subset_Ico_right ht.2))
    exact ⟨γ, mem_forwardSolutions_iff.mpr ⟨h₀, hγ⟩⟩
  · obtain ⟨h₀, hγ⟩ := mem_forwardSolutions_iff.mp hγ
    exact (htrap h₀ hγ t ht Icc_subset_Ici_self).trans hρε

/-- **Lyapunov's exponential stability theorem.** Let `f` be a continuously differentiable vector
field on a finite-dimensional real normed space, and let `V` be differentiable on the ball of
radius `r > 0` about `x₀`, with `a * dist x x₀ ^ 2 ≤ V x ≤ b * dist x x₀ ^ 2` for some `a > 0` and
`fderiv ℝ V x (f x) ≤ -(κ * V x)` for some `κ > 0` at every point `x` of the ball. Then `x₀` is
exponentially stable.

See Khalil, *Nonlinear Systems*, Theorem 4.10, which bounds the derivative of `V` along `f` by
a negative multiple of `dist x x₀ ^ 2` instead; given the quadratic bounds on `V`, each of the
two conditions implies the other with a different constant. -/
theorem isExponentiallyStable_of_lyapunov [FiniteDimensional ℝ E] (hf : ContDiff ℝ 1 f)
    (hr : 0 < r) (hV : DifferentiableOn ℝ V (ball x₀ r)) {a b κ : ℝ} (ha : 0 < a) (hκ : 0 < κ)
    (hlow : ∀ x ∈ ball x₀ r, a * dist x x₀ ^ 2 ≤ V x)
    (hup : ∀ x ∈ ball x₀ r, V x ≤ b * dist x x₀ ^ 2)
    (hdec : ∀ x ∈ ball x₀ r, fderiv ℝ V x (f x) ≤ -(κ * V x)) :
    IsExponentiallyStable f x₀ := by
  have hV₀ : V x₀ = 0 := le_antisymm (by simpa using hup x₀ (mem_ball_self hr))
    (by simpa using hlow x₀ (mem_ball_self hr))
  have hVnonneg : ∀ x ∈ ball x₀ r, 0 ≤ V x := fun x hx ↦
    (mul_nonneg ha.le (sq_nonneg _)).trans (hlow x hx)
  -- Lyapunov stability gives forward solutions from a ball about `x₀` that stay in `ball x₀ r`.
  have hstable : IsLyapunovStable f x₀ := isLyapunovStable_of_lyapunov hf hr hV hV₀
    (fun x hx hne ↦ (mul_pos ha (pow_pos (dist_pos.2 hne) 2)).trans_le (hlow x hx))
    fun x hx ↦ (hdec x hx).trans (neg_nonpos.2 (mul_nonneg hκ.le (hVnonneg x hx)))
  obtain ⟨δ, hδ, hsol⟩ := isLyapunovStable_iff.mp hstable r hr
  refine isExponentiallyStable_iff.mpr ⟨δ, hδ, √(b / a), κ / 2, half_pos hκ, fun x hx ↦
    ⟨(hsol x hx).1, fun γ hγ t ht ↦ ?_⟩⟩
  obtain ⟨h₀, hγc⟩ := mem_forwardSolutions_iff.mp hγ
  have hball : ∀ s, 0 ≤ s → γ s ∈ ball x₀ r := fun s hs ↦ (hsol x hx).2 γ hγ s hs
  -- Along `γ`, the derivative of `V ∘ γ` is at most `-κ` times its value, so `V ∘ γ` decays at
  -- rate `κ`.
  have hdecay : V (γ t) ≤ V x * Real.exp (-(κ * t)) := by
    have h := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (g := V ∘ γ)
      (g' := fun s ↦ fderiv ℝ V (γ s) (f (γ s))) (T := 0) (lam := κ)
      (hV.continuousOn.comp hγc.continuousOn hball)
      (fun s hs ↦ (hV.differentiableAt (isOpen_ball.mem_nhds (hball s hs))).hasFDerivAt
        |>.comp_hasDerivWithinAt s ((hγc s hs).mono (Ici_subset_Ici.2 hs)))
      (fun s hs ↦ (hdec _ (hball s hs)).trans_eq (neg_mul _ _).symm) ht
    simpa only [Function.comp_apply, h₀, sub_zero] using h
  -- Comparing `V` with the squared distance at both ends gives the exponential bound.
  set e := Real.exp (-(κ / 2 * t)) * dist x x₀
  have he : 0 ≤ e := by positivity
  have he2 : e ^ 2 = Real.exp (-(κ * t)) * dist x x₀ ^ 2 := by
    rw [mul_pow, ← Real.exp_natCast_mul]
    ring_nf
  have hsq : dist (γ t) x₀ ^ 2 ≤ b / a * e ^ 2 := by
    rw [he2, div_mul_eq_mul_div, le_div_iff₀ ha]
    have h1 := hlow _ (hball t ht)
    have h2 := hup x (h₀ ▸ hball 0 le_rfl)
    nlinarith [Real.exp_pos (-(κ * t))]
  calc dist (γ t) x₀ = √(dist (γ t) x₀ ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(b / a * e ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √(b / a) * Real.exp (-(κ / 2 * t)) * dist x x₀ := by
      rw [Real.sqrt_mul' _ (sq_nonneg e), Real.sqrt_sq he, mul_assoc]

/-- **A first integral rules out asymptotic stability.** Let `V` be differentiable on the ball of
radius `r > 0` about `x₀`, with zero derivative `fderiv ℝ V x (f x)` along `f` at every point `x`
of the ball, and let `V` take values other than `V x₀` at points arbitrarily close to `x₀`. Then
`x₀` is not asymptotically stable: if `x₀` were Lyapunov stable, forward solutions from points
close to `x₀` would stay in the ball, so `V` would be constant along them, and by continuity of `V`
at `x₀` none from a point where `V` differs from `V x₀` could tend to `x₀`. This holds in every real
normed space. -/
theorem not_isAsymptoticallyStable_of_fderiv_apply_eq_zero (hr : 0 < r)
    (hV : DifferentiableOn ℝ V (ball x₀ r)) (hconst : ∀ x ∈ ball x₀ r, fderiv ℝ V x (f x) = 0)
    (hne : ∃ᶠ x in 𝓝 x₀, V x ≠ V x₀) : ¬ IsAsymptoticallyStable f x₀ := by
  intro h
  obtain ⟨hst, δ, hδ, hconv⟩ := isAsymptoticallyStable_iff.1 h
  obtain ⟨η, hη, hstay⟩ := isLyapunovStable_iff.1 hst r hr
  obtain ⟨x, hVx, hx⟩ := (hne.and_eventually (ball_mem_nhds x₀ (lt_min hη hδ))).exists
  rw [lt_min_iff] at hx
  obtain ⟨γ, hγ⟩ := (hconv x hx.2).1
  obtain ⟨hγ0, hγc⟩ := mem_forwardSolutions_iff.1 hγ
  have hmaps : ∀ t ∈ Ici (0 : ℝ), γ t ∈ ball x₀ r := fun t ht ↦ (hstay x hx.1).2 γ hγ t ht
  -- `V` is constant along `γ`, since its derivative along `f` vanishes on the ball.
  have heq : ∀ t ∈ Ici (0 : ℝ), V (γ t) = V x := fun t ht ↦ hγ0 ▸
    isPreconnected_Ici.eq_of_hasDerivWithinAt_zero (f := V ∘ γ) (fun u hu ↦
      ((hV.differentiableAt (isOpen_ball.mem_nhds (hmaps u hu))).hasFDerivAt.comp_hasDerivWithinAt
        u (hγc u hu)).congr_deriv (hconst _ (hmaps u hu))) ht self_mem_Ici
  -- But `V` along `γ` would tend to `V x₀`.
  have hlim := (hV.continuousOn.continuousAt (ball_mem_nhds x₀ hr)).tendsto.comp
    ((hconv x hx.2).2 γ hγ)
  exact hVx (tendsto_nhds_unique (tendsto_const_nhds.congr'
    ((eventually_ge_atTop 0).mono fun t ht ↦ (heq t ht).symm)) hlim)

end TauCeti
