/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.Topology.Order.IntermediateValue

/-!
# Hamilton–Ivey pinching for the curvature reaction ODE in dimension three

Under a Ricci flow `∂ₜg = -2 Ric` the curvature operator evolves by `∂ₜR = ΔR + Q(R)`, whose
reaction term is `Q(R) = 2 (R² + R#)`
(`TauCeti.FourTensor.IsBivectorSymmetric.curvatureEndomorphism_reactionTensor`). In dimension
three, `R#` of an operator diagonal in an orthonormal basis of `⋀² V` with eigenvalues
`(λ, μ, ν)` is diagonal with eigenvalues `(μν, λν, λμ)`, so on such operators the reaction ODE
`R' = Q(R)` is the system

`λ' = 2 (λ² + μν)`, `μ' = 2 (μ² + λν)`, `ν' = 2 (ν² + λμ)`.

With the normalization in which constant sectional curvature `k` gives the operator `k I`, the
scalar curvature is `2 (λ + μ + ν)`. This file proves the ODE half of the Hamilton–Ivey estimate
for this system: along a solution, as long as the third eigenvalue starts below the other two,
negative curvature is dominated by positive scalar curvature,

`λ + μ + ν ≥ (-ν) (log (-ν) + log (K⁻¹ + 2 (t - a)) - 3)` whenever `ν < 0`,

for solutions on `[a, b]` with `ν(a) ≥ -K`. For `a = 0` and `K = 1` this gives the classical
form `R ≥ 2 (-ν) (log (-ν) + log (1 + t) - 3)`. Hamilton's argument shows that
`(λ + μ + ν) / (-ν) - log (-ν)` grows at rate at least `-2ν` wherever `ν < 0`, which beats the
growth `2 / (K⁻¹ + 2 (t - a))` of the logarithmic term once the estimate becomes nontrivial.

The second consequence is the one used for blowup limits: at points of large scalar curvature
the negative part of the curvature is a small fraction of the scalar curvature, so after
rescaling by the curvature scale the smallest eigenvalue becomes nonnegative in the limit.

## Main definitions

* `TauCeti.IsReactionEigenvalueSolution`: three real functions solving the eigenvalue form of the
  three-dimensional curvature reaction ODE on a set of times.

## Main statements

* `TauCeti.isReactionEigenvalueSolution_round`: the round solutions,
  with three equal eigenvalues.
* `TauCeti.IsReactionEigenvalueSolution.three_le_one` and
  `TauCeti.IsReactionEigenvalueSolution.three_le_two`: if `κ₃` is at most `κ₁` (or `κ₂`) at
  one time, it stays so at all times.
* `TauCeti.IsReactionEigenvalueSolution.three_nonneg`: a nonnegative smallest eigenvalue stays
  nonnegative.
* `TauCeti.IsReactionEigenvalueSolution.neg_mul_log_add_log_sub_three_le`: the Hamilton–Ivey
  estimate along a solution, from any initial time and any initial lower bound `-K`.
* `TauCeti.IsReactionEigenvalueSolution.neg_mul_log_add_log_one_add_sub_three_le`: the
  classical form for normalized initial data `ν(0) ≥ -1`.
* `TauCeti.le_mul_of_mul_log_add_sub_three_le` and
  `TauCeti.IsReactionEigenvalueSolution.neg_le_mul_add_add`: at large scalar curvature the
  negative part of the curvature is at most an `ε`-fraction of the scalar curvature.
* `TauCeti.eventually_forall_neg_le_mul_of_log_pinching`: along scales tending to infinity,
  the negative curvature is eventually at most an `ε`-fraction of the scale, uniformly over
  families with common scalar and logarithmic bounds.
* `TauCeti.le_max_exp_four_of_hamiltonIvey`: at nonnegative time the negative part is bounded
  by the maximum of the scalar curvature and `exp 4`.

## References

* R. S. Hamilton, *The formation of singularities in the Ricci flow*, Surveys in Differential
  Geometry II (1995), 7–136, Section 24.
* T. Ivey, *Ricci solitons on compact three-manifolds*, Differential Geom. Appl. 3 (1993),
  301–307.
* J. W. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Clay Mathematics
  Monographs 3 (2007), Theorem 4.26.
-/

public section

namespace TauCeti

open Filter Set

/-- Three real functions `κ₁, κ₂, κ₃` solve the eigenvalue form of the three-dimensional curvature
reaction ODE on the set of times `J`:

`κ₁' = 2 (κ₁² + κ₂ κ₃)`, `κ₂' = 2 (κ₂² + κ₁ κ₃)`, `κ₃' = 2 (κ₃² + κ₁ κ₂)`,

with derivatives taken within `J`. These are the equations satisfied by the eigenvalues of a
diagonal solution of the reaction ODE `R' = 2 (R² + R#)` of the curvature operator of a
three-dimensional Ricci flow. -/
structure IsReactionEigenvalueSolution (κ₁ κ₂ κ₃ : ℝ → ℝ) (J : Set ℝ) : Prop where
  /-- The equation `κ₁' = 2 (κ₁² + κ₂ κ₃)`. -/
  hasDerivWithinAt_one : ∀ t ∈ J, HasDerivWithinAt κ₁ (2 * (κ₁ t ^ 2 + κ₂ t * κ₃ t)) J t
  /-- The equation `κ₂' = 2 (κ₂² + κ₁ κ₃)`. -/
  hasDerivWithinAt_two : ∀ t ∈ J, HasDerivWithinAt κ₂ (2 * (κ₂ t ^ 2 + κ₁ t * κ₃ t)) J t
  /-- The equation `κ₃' = 2 (κ₃² + κ₁ κ₂)`. -/
  hasDerivWithinAt_three : ∀ t ∈ J, HasDerivWithinAt κ₃ (2 * (κ₃ t ^ 2 + κ₁ t * κ₂ t)) J t

/-- **The round solutions.** Three equal eigenvalues `κ₀ / (1 - 4 κ₀ t)` solve the reaction ODE
for as long as `4 κ₀ t < 1`: this is the curvature of the round sphere of curvature `κ₀` for
`κ₀ > 0`, of flat space for `κ₀ = 0`, and of hyperbolic space of curvature `κ₀` for `κ₀ < 0`. -/
theorem isReactionEigenvalueSolution_round (κ₀ : ℝ) :
    IsReactionEigenvalueSolution (fun t ↦ κ₀ / (1 - 4 * κ₀ * t)) (fun t ↦ κ₀ / (1 - 4 * κ₀ * t))
      (fun t ↦ κ₀ / (1 - 4 * κ₀ * t)) {t | 4 * κ₀ * t < 1} := by
  have h (t : ℝ) (ht : t ∈ {t : ℝ | 4 * κ₀ * t < 1}) :
      HasDerivWithinAt (fun t ↦ κ₀ / (1 - 4 * κ₀ * t))
        (2 * ((κ₀ / (1 - 4 * κ₀ * t)) ^ 2 + κ₀ / (1 - 4 * κ₀ * t) * (κ₀ / (1 - 4 * κ₀ * t))))
        {t | 4 * κ₀ * t < 1} t := by
    have hne : 1 - 4 * κ₀ * t ≠ 0 := (sub_pos.2 ht).ne'
    have hd : HasDerivAt (fun t ↦ 1 - 4 * κ₀ * t) (-(4 * κ₀)) t := by
      simpa using ((hasDerivAt_id t).const_mul (4 * κ₀)).const_sub 1
    refine ((hasDerivAt_const t κ₀).div hd hne).hasDerivWithinAt.congr_deriv ?_
    field_simp
    ring
  exact ⟨h, h, h⟩

/-- The logarithmic Hamilton–Ivey inequality at nonnegative time bounds the negative part
`X` of the least curvature eigenvalue by `max R (exp 4)`. -/
theorem le_max_exp_four_of_hamiltonIvey {X R t : ℝ} (ht : 0 ≤ t)
    (hpinch : 0 < X → 2 * X * (Real.log X + Real.log (1 + t) - 3) ≤ R) :
    X ≤ max R (Real.exp 4) := by
  by_cases hX : X ≤ Real.exp 4
  · exact hX.trans (le_max_right _ _)
  have hpos : 0 < X := (Real.exp_pos 4).trans (lt_of_not_ge hX)
  have hlog : 4 ≤ Real.log X := by
    simpa only [Real.log_exp] using
      (Real.log_le_log_iff (Real.exp_pos 4) hpos).2 (le_of_not_ge hX)
  have htlog := Real.log_nonneg (show 1 ≤ 1 + t by linarith)
  have hXle : X ≤ R := by
    nlinarith [hpinch hpos,
      mul_nonneg hpos.le (show 0 ≤ Real.log X + Real.log (1 + t) - 4 by linarith)]
  exact hXle.trans (le_max_left _ _)

namespace IsReactionEigenvalueSolution

variable {κ₁ κ₂ κ₃ : ℝ → ℝ} {J J' : Set ℝ}

/-- A solution restricts to every smaller set of times. -/
theorem mono (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J) (hJ : J' ⊆ J) :
    IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J' where
  hasDerivWithinAt_one t ht := (h.hasDerivWithinAt_one t (hJ ht)).mono hJ
  hasDerivWithinAt_two t ht := (h.hasDerivWithinAt_two t (hJ ht)).mono hJ
  hasDerivWithinAt_three t ht := (h.hasDerivWithinAt_three t (hJ ht)).mono hJ

/-- The reaction ODE is symmetric in the eigenvalues: exchanging the first two gives a solution. -/
theorem swap (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J) :
    IsReactionEigenvalueSolution κ₂ κ₁ κ₃ J where
  hasDerivWithinAt_one := h.hasDerivWithinAt_two
  hasDerivWithinAt_two := h.hasDerivWithinAt_one
  hasDerivWithinAt_three t ht := by
    simpa only [mul_comm (κ₁ t)] using h.hasDerivWithinAt_three t ht

/-- The eigenvalue `κ₁` of a solution is continuous on its set of times. -/
theorem continuousOn_one (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J) : ContinuousOn κ₁ J :=
  fun t ht ↦ (h.hasDerivWithinAt_one t ht).continuousWithinAt

/-- The eigenvalue `κ₂` of a solution is continuous on its set of times. -/
theorem continuousOn_two (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J) : ContinuousOn κ₂ J :=
  fun t ht ↦ (h.hasDerivWithinAt_two t ht).continuousWithinAt

/-- The eigenvalue `κ₃` of a solution is continuous on its set of times. -/
theorem continuousOn_three (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J) : ContinuousOn κ₃ J :=
  fun t ht ↦ (h.hasDerivWithinAt_three t ht).continuousWithinAt

/-- **The third eigenvalue stays at most the first.** The gap `κ₁ - κ₃` solves the linear
equation `(κ₁ - κ₃)' = 2 (κ₁ + κ₃ - κ₂) (κ₁ - κ₃)`, so it keeps its sign on an order-connected
set of times: if `κ₃ ≤ κ₁` at one time of `J`, then `κ₃ ≤ κ₁` at every time of `J`, earlier or
later. -/
theorem three_le_one (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J) (hJ : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : κ₃ s ≤ κ₁ s) : κ₃ t ≤ κ₁ t := by
  have hcont : ContinuousOn (fun u ↦ 2 * (κ₁ u + κ₃ u - κ₂ u)) J :=
    continuousOn_const.mul ((h.continuousOn_one.add h.continuousOn_three).sub h.continuousOn_two)
  have hgap := eq_exp_integral_smul_of_hasDerivWithinAt_smul hJ hcont
    (P := fun u ↦ κ₁ u - κ₃ u)
    (fun u hu ↦ ((h.hasDerivWithinAt_one u hu).sub (h.hasDerivWithinAt_three u hu)).congr_deriv
      (by rw [smul_eq_mul]; ring)) hs ht
  have : 0 ≤ κ₁ t - κ₃ t := by
    rw [hgap, smul_eq_mul]
    exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 hst)
  linarith

/-- If `κ₃ ≤ κ₂` at one time of an order-connected set of times `J`, then `κ₃ ≤ κ₂` at every
time of `J`. -/
theorem three_le_two (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J) (hJ : J.OrdConnected)
    {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) (hst : κ₃ s ≤ κ₂ s) : κ₃ t ≤ κ₂ t :=
  h.swap.three_le_one hJ hs ht hst

end IsReactionEigenvalueSolution

/-- The algebraic inequality behind Hamilton–Ivey pinching: if `r ≤ 0` lies below `p` and `q`,
then `(-r) (p² + p q + q²) + p q (p + q) ≥ 0`. -/
private lemma neg_mul_add_mul_add_nonneg {p q r : ℝ} (hr : r ≤ 0) (hp : r ≤ p) (hq : r ≤ q) :
    0 ≤ -r * (p ^ 2 + p * q + q ^ 2) + p * q * (p + q) := by
  rcases le_total 0 p with hp0 | hp0 <;> rcases le_total 0 q with hq0 | hq0
  · exact add_nonneg (mul_nonneg (neg_nonneg.2 hr) (by positivity)) (by positivity)
  · nlinarith [mul_nonneg hp0 (sub_nonneg.2 hq), mul_nonneg (mul_nonneg hp0 hp0) (sub_nonneg.2 hq),
      sq_nonneg (2 * p + q), mul_nonneg (neg_nonneg.2 hr) (sq_nonneg (2 * p + q))]
  · nlinarith [mul_nonneg hq0 (sub_nonneg.2 hp), mul_nonneg (mul_nonneg hq0 hq0) (sub_nonneg.2 hp),
      sq_nonneg (2 * q + p), mul_nonneg (neg_nonneg.2 hr) (sq_nonneg (2 * q + p))]
  · nlinarith [mul_nonneg (mul_nonneg (neg_nonneg.2 hp0) (neg_nonneg.2 hp0)) (sub_nonneg.2 hq),
      mul_nonneg (mul_nonneg (neg_nonneg.2 hq0) (neg_nonneg.2 hq0)) (sub_nonneg.2 hp),
      mul_nonneg (neg_nonneg.2 hp0) (neg_nonneg.2 hq0), mul_nonneg (neg_nonneg.2 hr)
        (mul_nonneg (neg_nonneg.2 hp0) (neg_nonneg.2 hq0))]

/-- The pinching quantity `(p + q + r) / (-r) - log (-r ρ)` is nondecreasing along the reaction
ODE where `-r ρ ≥ 1` and `ρ' = 2`: with `p' = 2 (p² + q r)`, `q' = 2 (q² + p r)` and
`r' = 2 (r² + p q)`, its derivative simplifies to
`2 (-r) + 2 ((-r) (p² + p q + q²) + p q (p + q)) / (-r)² - 2 / ρ`, which is nonnegative. -/
private lemma pinching_deriv_nonneg {p q r ρ : ℝ} (hr : r < 0) (hp : r ≤ p) (hq : r ≤ q)
    (hρ : 0 < ρ) (h1 : 1 ≤ -r * ρ) :
    0 ≤ 2 * (-r) + 2 * ((-r * (p ^ 2 + p * q + q ^ 2) + p * q * (p + q)) / (-r) ^ 2) - 2 / ρ := by
  have hE : 0 ≤ (-r * (p ^ 2 + p * q + q ^ 2) + p * q * (p + q)) / (-r) ^ 2 :=
    div_nonneg (neg_mul_add_mul_add_nonneg hr.le hp hq) (sq_nonneg _)
  have hρ' : 2 / ρ ≤ 2 * -r := by
    rw [div_le_iff₀ hρ]
    linarith
  linarith

/-- The time scale `K⁻¹ + 2 (s - a)` of the Hamilton–Ivey estimate is positive from time `a`
on. -/
private lemma inv_add_two_mul_sub_pos {K a s : ℝ} (hK : 0 < K) (hs : a ≤ s) :
    0 < K⁻¹ + 2 * (s - a) := by
  linarith [inv_pos.2 hK]

namespace IsReactionEigenvalueSolution

variable {κ₁ κ₂ κ₃ : ℝ → ℝ} {a b : ℝ}

/-- If `κ₃(a)` is at most `κ₁(a)` and `κ₂(a)`, then `κ₃` stays at most `κ₁` and `κ₂` on
`[a, b]`. -/
private lemma three_le_of_mem_Icc (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ (Icc a b))
    (h₁ : κ₃ a ≤ κ₁ a) (h₂ : κ₃ a ≤ κ₂ a) {t : ℝ} (ht : t ∈ Icc a b) :
    κ₃ t ≤ κ₁ t ∧ κ₃ t ≤ κ₂ t :=
  have ha : a ∈ Icc a b := left_mem_Icc.2 (ht.1.trans ht.2)
  ⟨h.three_le_one ordConnected_Icc ha ht h₁, h.three_le_two ordConnected_Icc ha ht h₂⟩

/-- The product `-κ₃(s) (K⁻¹ + 2 (s - a))` of the Hamilton–Ivey estimate is continuous on the set
of times of a solution. -/
private lemma continuousOn_neg_three_mul {J : Set ℝ} (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ J)
    (K : ℝ) : ContinuousOn (fun s ↦ -κ₃ s * (K⁻¹ + 2 * (s - a))) J := by
  have := h.continuousOn_three
  fun_prop

/-- Where `-κ₃ ρ ≥ 1` for the time scale `ρ(s) = K⁻¹ + 2 (s - a)`, the pinching quantity
`(κ₁ + κ₂ + κ₃) / (-κ₃) - log (-κ₃ ρ)` is nondecreasing along a solution. -/
private lemma monotoneOn_pinching (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ (Icc a b))
    {K : ℝ} (hK : 0 < K) (h₁ : κ₃ a ≤ κ₁ a) (h₂ : κ₃ a ≤ κ₂ a) {t₀ t : ℝ} (ha : a ≤ t₀)
    (hb : t ≤ b) (hf : ∀ s ∈ Icc t₀ t, 1 ≤ -κ₃ s * (K⁻¹ + 2 * (s - a))) :
    MonotoneOn (fun s ↦ (κ₁ s + κ₂ s + κ₃ s) / -κ₃ s -
      Real.log (-κ₃ s * (K⁻¹ + 2 * (s - a)))) (Icc t₀ t) := by
  have hsub : Icc t₀ t ⊆ Icc a b := Icc_subset_Icc ha hb
  have hρpos (s : ℝ) (hs : s ∈ Icc t₀ t) : 0 < K⁻¹ + 2 * (s - a) :=
    inv_add_two_mul_sub_pos hK (ha.trans hs.1)
  have hfpos (s : ℝ) (hs : s ∈ Icc t₀ t) : 0 < -κ₃ s * (K⁻¹ + 2 * (s - a)) :=
    zero_lt_one.trans_le (hf s hs)
  have hxpos (s : ℝ) (hs : s ∈ Icc t₀ t) : 0 < -κ₃ s :=
    pos_of_mul_pos_left (hfpos s hs) (hρpos s hs).le
  have hcont : ContinuousOn (fun s ↦ (κ₁ s + κ₂ s + κ₃ s) / -κ₃ s -
      Real.log (-κ₃ s * (K⁻¹ + 2 * (s - a)))) (Icc t₀ t) :=
    (((h.continuousOn_one.add h.continuousOn_two).add h.continuousOn_three).mono hsub).div
      (h.continuousOn_three.neg.mono hsub) (fun s hs ↦ (hxpos s hs).ne') |>.sub
      ((h.continuousOn_neg_three_mul K).mono hsub |>.log fun s hs ↦ (hfpos s hs).ne')
  -- The derivative on `(t₀, t)` is nonnegative by `pinching_deriv_nonneg`.
  have hderiv (s : ℝ) (hs : s ∈ Ioo t₀ t) : ∃ g', HasDerivAt (fun s ↦ (κ₁ s + κ₂ s + κ₃ s) /
      -κ₃ s - Real.log (-κ₃ s * (K⁻¹ + 2 * (s - a)))) g' s ∧ 0 ≤ g' := by
    have hsI : s ∈ Icc a b := hsub (Ioo_subset_Icc_self hs)
    have hsJ : s ∈ Icc t₀ t := Ioo_subset_Icc_self hs
    have hnhds : Icc a b ∈ nhds s := Icc_mem_nhds (ha.trans_lt hs.1) (hs.2.trans_le hb)
    have h1 := (h.hasDerivWithinAt_one s hsI).hasDerivAt hnhds
    have h2 := (h.hasDerivWithinAt_two s hsI).hasDerivAt hnhds
    have h3 := (h.hasDerivWithinAt_three s hsI).hasDerivAt hnhds
    have hρ : HasDerivAt (fun s ↦ K⁻¹ + 2 * (s - a)) 2 s :=
      ((((hasDerivAt_id' s).sub_const a).const_mul 2).const_add K⁻¹).congr_deriv (mul_one 2)
    have hle := h.three_le_of_mem_Icc h₁ h₂ hsI
    have hr0 : κ₃ s ≠ 0 := neg_ne_zero.1 (hxpos s hsJ).ne'
    have hρ0 : K⁻¹ + 2 * (s - a) ≠ 0 := (hρpos s hsJ).ne'
    exact ⟨_, ((((h1.add h2).add h3).div h3.neg (hxpos s hsJ).ne').sub
      ((h3.neg.mul hρ).log (hfpos s hsJ).ne')).congr_deriv (by
        simp only [Pi.neg_apply, Pi.add_apply, Pi.mul_apply]
        generalize K⁻¹ + 2 * (s - a) = ρ at hρ0 ⊢
        field_simp; ring),
      pinching_deriv_nonneg (neg_pos.1 (hxpos s hsJ)) hle.1 hle.2 (hρpos s hsJ) (hf s hsJ)⟩
  choose! g' hg' hg'0 using hderiv
  refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g') (convex_Icc t₀ t) hcont
    (fun s hs ↦ ?_) (fun s hs ↦ ?_) <;> rw [interior_Icc] at hs
  · exact (hg' s hs).hasDerivWithinAt
  · exact hg'0 s hs

/-- Where `-r ρ ≤ 1`, the pinching quantity `(p + q + r) / (-r) - log (-r ρ)` is at least `-3`,
since `p + q + r ≥ 3 r` when `r` lies below `p` and `q`. -/
private lemma neg_three_le_div_sub_log {p q r ρ : ℝ} (hr : r < 0) (hp : r ≤ p) (hq : r ≤ q)
    (hρ : 0 < ρ) (h1 : -r * ρ ≤ 1) : -3 ≤ (p + q + r) / -r - Real.log (-r * ρ) := by
  have hdiv : -3 ≤ (p + q + r) / -r := by
    rw [le_div_iff₀ (neg_pos.2 hr)]
    linarith
  linarith [Real.log_nonpos (mul_pos (neg_pos.2 hr) hρ).le h1]

/-- The pinching quantity `(p + q + r) / (-r) - log (-r ρ)` is at least `-3` exactly when
`p + q + r ≥ (-r) (log (-r) + log ρ - 3)`; this is the direction used here. -/
private lemma neg_mul_log_add_log_sub_three_le_of_neg_three_le {p q r ρ : ℝ} (hr : r < 0)
    (hρ : 0 < ρ) (hg : -3 ≤ (p + q + r) / -r - Real.log (-r * ρ)) :
    -r * (Real.log (-r) + Real.log ρ - 3) ≤ p + q + r := by
  have hx : 0 < -r := neg_pos.2 hr
  rw [Real.log_mul hx.ne' hρ.ne'] at hg
  rw [← mul_div_cancel₀ (p + q + r) hx.ne']
  exact mul_le_mul_of_nonneg_left (by linarith) hx.le

/-- The Hamilton–Ivey estimate for a positive initial lower bound `-K`. -/
private lemma neg_mul_log_add_log_sub_three_le_of_pos
    (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ (Icc a b)) {K : ℝ} (hK : 0 < K)
    (h₁ : κ₃ a ≤ κ₁ a) (h₂ : κ₃ a ≤ κ₂ a) (hK₃ : -K ≤ κ₃ a) {t : ℝ} (ht : t ∈ Icc a b)
    (hneg : κ₃ t < 0) :
    -κ₃ t * (Real.log (-κ₃ t) + Real.log (K⁻¹ + 2 * (t - a)) - 3) ≤ κ₁ t + κ₂ t + κ₃ t := by
  -- `f = -κ₃ ρ` measures where the estimate is nontrivial, and `g ≥ -3` is the estimate.
  set f : ℝ → ℝ := fun s ↦ -κ₃ s * (K⁻¹ + 2 * (s - a)) with hf_def
  set g : ℝ → ℝ := fun s ↦ (κ₁ s + κ₂ s + κ₃ s) / -κ₃ s - Real.log (f s)
  have hρpos (s : ℝ) (hs : a ≤ s) : 0 < K⁻¹ + 2 * (s - a) := inv_add_two_mul_sub_pos hK hs
  -- Where `f ≤ 1` the estimate holds since `κ₃` is the smallest eigenvalue.
  have hg_ge (s : ℝ) (hs : s ∈ Icc a b) (hxs : κ₃ s < 0) (hfs : f s ≤ 1) : -3 ≤ g s :=
    neg_three_le_div_sub_log hxs (h.three_le_of_mem_Icc h₁ h₂ hs).1
      (h.three_le_of_mem_Icc h₁ h₂ hs).2 (hρpos s hs.1) hfs
  refine neg_mul_log_add_log_sub_three_le_of_neg_three_le hneg (hρpos t ht.1) ?_
  rcases le_or_gt (f t) 1 with hft1 | hft1
  · exact hg_ge t ht hneg hft1
  -- Otherwise go back to the last time `t₀` at which `f = 1`; after it `g` is nondecreasing.
  have hfcont : ContinuousOn f (Icc a t) :=
    (h.continuousOn_neg_three_mul K).mono (Icc_subset_Icc_right ht.2)
  have hfa : f a ≤ 1 := by
    simp only [hf_def, sub_self, mul_zero, add_zero]
    rw [← div_eq_mul_inv, div_le_one hK]
    linarith
  have hP : IsClosed (Icc a t ∩ f ⁻¹' Iic 1) :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hN : IsClosed (Icc a t ∩ f ⁻¹' Ici 1) :=
    hfcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hat : a < t := ht.1.lt_of_ne (by rintro rfl; exact hft1.not_ge hfa)
  obtain ⟨t₀, ht₀, ⟨hP₀, hN₀⟩, hafter⟩ := exists_mem_closure_inter_closure_Ioc_subset
    (P := Icc a t ∩ f ⁻¹' Iic 1) (N := Icc a t ∩ f ⁻¹' Ici 1) hat
    (subset_closure ⟨left_mem_Icc.2 hat.le, hfa⟩)
    (by rw [hP.closure_eq]; exact fun h ↦ hft1.not_ge h.2)
    (fun s hs ↦ (le_total (f s) 1).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ ⟨hs, h⟩))
  rw [hP.closure_eq] at hP₀
  rw [hN.closure_eq] at hN₀
  have hf_ge (s : ℝ) (hs : s ∈ Icc t₀ t) : 1 ≤ f s := by
    rcases hs.1.eq_or_lt with rfl | hlt
    · exact hN₀.2
    · exact (hafter ⟨hlt, hs.2⟩).2
  have hx₀ : κ₃ t₀ < 0 :=
    neg_pos.1 (pos_of_mul_pos_left (zero_lt_one.trans_le hN₀.2) (hρpos t₀ ht₀.1).le)
  calc -3 ≤ g t₀ := hg_ge t₀ ⟨ht₀.1, ht₀.2.le.trans ht.2⟩ hx₀ hP₀.2
    _ ≤ g t := monotoneOn_pinching h hK h₁ h₂ ht₀.1 ht.2 hf_ge ⟨le_rfl, ht₀.2.le⟩
      ⟨ht₀.2.le, le_rfl⟩ ht₀.2.le

/-- **Nonnegative curvature is preserved.** If `κ₃(a)` is nonnegative and at most `κ₁(a)` and
`κ₂(a)`, then `κ₃` stays nonnegative on `[a, b]`. -/
theorem three_nonneg (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ (Icc a b)) (h₁ : κ₃ a ≤ κ₁ a)
    (h₂ : κ₃ a ≤ κ₂ a) (h₀ : 0 ≤ κ₃ a) {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ κ₃ t := by
  by_contra! hneg
  have hx : 0 < -κ₃ t := neg_pos.2 hneg
  -- The estimate holds for every `K > 0`; it fails for `K = exp (-M)` with `M` large.
  set M := (κ₁ t + κ₂ t + κ₃ t) / -κ₃ t - Real.log (-κ₃ t) + 4
  have hmain := neg_mul_log_add_log_sub_three_le_of_pos h (Real.exp_pos (-M)) h₁ h₂
    (by linarith [Real.exp_pos (-M)]) ht hneg
  have hM : M ≤ Real.log ((Real.exp (-M))⁻¹ + 2 * (t - a)) := by
    rw [Real.exp_neg, inv_inv]
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ _ := Real.log_le_log (Real.exp_pos M) (by linarith [ht.1])
  have heq : -κ₃ t * (Real.log (-κ₃ t) + M - 3) = κ₁ t + κ₂ t + κ₃ t + -κ₃ t := by
    have hne : κ₃ t ≠ 0 := hneg.ne
    simp only [M]
    field_simp
    ring
  nlinarith [mul_le_mul_of_nonneg_left hM hx.le]

/-- **Hamilton–Ivey pinching for the reaction ODE.** Let `κ₁, κ₂, κ₃` solve the reaction ODE on
`[a, b]`, with `κ₃(a) ≤ κ₁(a)`, `κ₃(a) ≤ κ₂(a)` and `κ₃(a) ≥ -K`. Then at every time
`t ∈ [a, b]` with `κ₃(t) < 0`,

`κ₁ + κ₂ + κ₃ ≥ (-κ₃) (log (-κ₃) + log (K⁻¹ + 2 (t - a)) - 3)`.

So wherever the smallest eigenvalue is very negative, the scalar curvature `2 (κ₁ + κ₂ + κ₃)` is
larger still by a logarithmic factor. For `K ≤ 0` there is no such time, by `three_nonneg`. -/
theorem neg_mul_log_add_log_sub_three_le (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ (Icc a b))
    {K : ℝ} (h₁ : κ₃ a ≤ κ₁ a) (h₂ : κ₃ a ≤ κ₂ a) (hK₃ : -K ≤ κ₃ a) {t : ℝ} (ht : t ∈ Icc a b)
    (hneg : κ₃ t < 0) :
    -κ₃ t * (Real.log (-κ₃ t) + Real.log (K⁻¹ + 2 * (t - a)) - 3) ≤ κ₁ t + κ₂ t + κ₃ t := by
  rcases le_or_gt K 0 with hK | hK
  · exact absurd (h.three_nonneg h₁ h₂ (by linarith) ht) hneg.not_ge
  · exact neg_mul_log_add_log_sub_three_le_of_pos h hK h₁ h₂ hK₃ ht hneg

/-- **Hamilton–Ivey pinching for normalized initial data.** Let `κ₁, κ₂, κ₃` solve the reaction
ODE on `[0, b]`, with `κ₃(0) ≤ κ₁(0)`, `κ₃(0) ≤ κ₂(0)` and `κ₃(0) ≥ -1`. Then at every time
`t ∈ [0, b]` with `κ₃(t) < 0`,

`κ₁ + κ₂ + κ₃ ≥ (-κ₃) (log (-κ₃) + log (1 + t) - 3)`,

that is `R ≥ 2 (-ν) (log (-ν) + log (1 + t) - 3)` for the scalar curvature
`R = 2 (κ₁ + κ₂ + κ₃)` and the smallest eigenvalue `ν = κ₃`. -/
theorem neg_mul_log_add_log_one_add_sub_three_le
    (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ (Icc 0 b)) (h₁ : κ₃ 0 ≤ κ₁ 0) (h₂ : κ₃ 0 ≤ κ₂ 0)
    (h₃ : -1 ≤ κ₃ 0) {t : ℝ} (ht : t ∈ Icc 0 b) (hneg : κ₃ t < 0) :
    -κ₃ t * (Real.log (-κ₃ t) + Real.log (1 + t) - 3) ≤ κ₁ t + κ₂ t + κ₃ t := by
  have hmain := h.neg_mul_log_add_log_sub_three_le (K := 1) h₁ h₂ h₃ ht hneg
  rw [inv_one, sub_zero] at hmain
  have hlog : Real.log (1 + t) ≤ Real.log (1 + 2 * t) :=
    Real.log_le_log (by linarith [ht.1]) (by linarith [ht.1])
  refine le_trans ?_ hmain
  exact mul_le_mul_of_nonneg_left (by linarith) (neg_pos.2 hneg).le

end IsReactionEigenvalueSolution

/-- **Pinching at large scalar curvature.** If `s ≥ x (log x + c - 3)`, then `x ≤ ε s` as
soon as `s ≥ ε⁻¹ exp (3 - c + ε⁻¹)`. For `x = -ν` the negative part of the smallest
curvature eigenvalue and `s` half the scalar curvature, this says that under a Hamilton–Ivey
estimate the negative part of the curvature is at most an `ε`-fraction of the scalar curvature
wherever the scalar curvature is large. -/
theorem le_mul_of_mul_log_add_sub_three_le {x s c ε : ℝ} (hε : 0 < ε)
    (hpinch : x * (Real.log x + c - 3) ≤ s) (hs : ε⁻¹ * Real.exp (3 - c + ε⁻¹) ≤ s) :
    x ≤ ε * s := by
  rcases le_or_gt x 0 with hx | hx
  · exact hx.trans (mul_nonneg hε.le (le_trans (by positivity) hs))
  rcases le_or_gt ε⁻¹ (Real.log x + c - 3) with hlog | hlog
  · -- Here `x / ε ≤ x (log x + c - 3) ≤ s`.
    have : x * ε⁻¹ ≤ s := (mul_le_mul_of_nonneg_left hlog hx.le).trans hpinch
    calc x = ε * (x * ε⁻¹) := by field_simp
      _ ≤ ε * s := mul_le_mul_of_nonneg_left this hε.le
  · -- Here `x < exp (3 - c + ε⁻¹) ≤ ε s`.
    have hxlt : x < Real.exp (3 - c + ε⁻¹) := by
      rw [← Real.log_lt_iff_lt_exp hx]
      linarith
    calc x ≤ Real.exp (3 - c + ε⁻¹) := hxlt.le
      _ = ε * (ε⁻¹ * Real.exp (3 - c + ε⁻¹)) := by field_simp
      _ ≤ ε * s := mul_le_mul_of_nonneg_left hs hε.le

/-- Logarithmic pinching bounds the negative part of the lowest curvature eigenvalue
by any positive fraction of the blowup scale, uniformly on sets with a common
upper bound for the rescaled half scalar curvature. Here `ν` is the lower curvature
bound, and `c` is a common lower bound on the additive logarithmic term. -/
theorem eventually_forall_neg_le_mul_of_log_pinching {ι : Type*} {l : Filter ι}
    {X : ι → Type*} {Q : ι → ℝ} {s ν : ∀ i, X i → ℝ} {B c ε : ℝ}
    (hQ : Tendsto Q l atTop) (hε : 0 < ε)
    (hs : ∀ᶠ i in l, ∀ x, s i x ≤ B * Q i)
    (hpinch : ∀ᶠ i in l, ∀ x, ν i x < 0 →
      -ν i x * (Real.log (-ν i x) + c - 3) ≤ s i x) :
    ∀ᶠ i in l, ∀ x, -ν i x ≤ ε * Q i := by
  let D := max B 1
  have hD : 0 < D := zero_lt_one.trans_le (le_max_right _ _)
  let δ := ε / D
  have hδ : 0 < δ := div_pos hε hD
  have hthreshold := hQ.eventually
    (eventually_ge_atTop (δ⁻¹ * Real.exp (3 - c + δ⁻¹) / D))
  filter_upwards [hthreshold, hQ.eventually (eventually_gt_atTop 0), hs, hpinch]
    with i hi hQi hsi hpi x
  rcases le_or_gt 0 (ν i x) with hν | hν
  · exact (neg_nonpos.mpr hν).trans (mul_nonneg hε.le hQi.le)
  have hBD : B ≤ D := le_max_left B 1
  have hx := (hpi x hν).trans ((hsi x).trans
    (mul_le_mul_of_nonneg_right hBD hQi.le))
  have hi' := (div_le_iff₀ hD).mp hi
  rw [mul_comm (Q i) D] at hi'
  calc
    -ν i x ≤ δ * (D * Q i) := le_mul_of_mul_log_add_sub_three_le hδ hx hi'
    _ = ε * Q i := by rw [← mul_assoc, div_mul_cancel₀ _ hD.ne']

namespace IsReactionEigenvalueSolution

/-- **The smallest eigenvalue at large scalar curvature.** Let `κ₁, κ₂, κ₃` solve the reaction
ODE on `[a, b]`, with `κ₃(a) ≤ κ₁(a)`, `κ₃(a) ≤ κ₂(a)` and `κ₃(a) ≥ -K`. For every `ε > 0`,
at every time `t ∈ [a, b]` with `κ₁ + κ₂ + κ₃ ≥ K ε⁻¹ exp (3 + ε⁻¹)`,

`-κ₃ ≤ ε (κ₁ + κ₂ + κ₃)`.

So after rescaling by the scalar curvature, the smallest eigenvalue at points of ever larger
scalar curvature has nonnegative limit inferior. -/
theorem neg_le_mul_add_add (h : IsReactionEigenvalueSolution κ₁ κ₂ κ₃ (Icc a b)) {K : ℝ}
    (h₁ : κ₃ a ≤ κ₁ a) (h₂ : κ₃ a ≤ κ₂ a) (hK₃ : -K ≤ κ₃ a) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : t ∈ Icc a b) (hs : K * ε⁻¹ * Real.exp (3 + ε⁻¹) ≤ κ₁ t + κ₂ t + κ₃ t) :
    -κ₃ t ≤ ε * (κ₁ t + κ₂ t + κ₃ t) := by
  rcases le_or_gt 0 (κ₃ t) with h0 | hneg
  · -- Then `κ₁ + κ₂ + κ₃ ≥ 3 κ₃ ≥ 0`.
    nlinarith [h.three_le_of_mem_Icc h₁ h₂ ht]
  have hK : 0 < K := by
    by_contra! hK
    exact (h.three_nonneg h₁ h₂ (by linarith) ht).not_gt hneg
  refine le_mul_of_mul_log_add_sub_three_le hε
    (h.neg_mul_log_add_log_sub_three_le h₁ h₂ hK₃ ht hneg) (le_trans ?_ hs)
  -- The logarithmic term is at least `log K⁻¹ = -log K`.
  have hc : -Real.log K ≤ Real.log (K⁻¹ + 2 * (t - a)) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.2 hK) (by linarith [ht.1])
  calc ε⁻¹ * Real.exp (3 - Real.log (K⁻¹ + 2 * (t - a)) + ε⁻¹)
      ≤ ε⁻¹ * Real.exp (Real.log K + (3 + ε⁻¹)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (inv_nonneg.2 hε.le)
    _ = K * ε⁻¹ * Real.exp (3 + ε⁻¹) := by rw [Real.exp_add, Real.exp_log hK]; ring

end IsReactionEigenvalueSolution

end TauCeti
