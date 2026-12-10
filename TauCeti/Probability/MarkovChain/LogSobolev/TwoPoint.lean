/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.MarkovChain.LogSobolev.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Probability.Moments.Variance

/-!
# The logarithmic Sobolev constant on two points

The two-point constant `c(p)` is `(1 - 2p) / log ((1 - p) / p)` for `p ≠ 1/2`, and `1/2`, its
limit, at `p = 1/2`. It is the logarithmic Sobolev constant of the chain on two points that
redraws from the law with masses `p` and `1 - p` at every step, whose Dirichlet form is the
variance. Since every Dirichlet form on two points is a multiple of the variance, it determines
the logarithmic Sobolev constant of every kernel on `Bool`.

## Main declarations

* `Real.twoPointConstant`: the two-point constant `c(p)`, with `c(1 - p) = c(p)`,
  `c(0) = c(1) = 0` and `0 < c(p) ≤ 1/2` for `0 < p < 1`; it is continuous on `(0, 1)` and
  monotone on `(0, 1/2]`.
* `MeasureTheory.Measure.twoPointConstant_mul_entropy_sq_le_variance`: for a probability
  measure `π` on `Bool`, `c(π {false}) Ent_π(f²) ≤ Var_π(f)`.
* `ProbabilityTheory.Kernel.dirichletForm_bool`: the Dirichlet form of a kernel on `Bool`.
* `ProbabilityTheory.Kernel.logSobolevConstant_bool`: the logarithmic Sobolev constant of every
  kernel on `Bool` is `(π₀ κ(false, true) + π₁ κ(true, false)) / (2 π₀ π₁) · c(π₀)`, where
  `π₀ = π {false}` and `π₁ = π {true}`.

## Implementation notes

The inequality `c(p) Ent_π(f²) ≤ Var_π(f)` is proved through the variational form of the
entropy. With `C = 1 / c(p)`, `q = 1 - p` and `h = log (f² / ‖f‖₂²)`, the entropy of `f²` is
`p f(false)² h(false) + q f(true)² h(true)`, and `p e^{h(false)} + q e^{h(true)} = 1`. Writing
`A = C q - h(false)` and `B = C p - h(true)`, the inequality reduces to `A, B > 0` and
`A B ≥ C² p q`, on the curve `e^{-A} + e^{-B} = e^{-C q} + e^{-C p}`. The pair `(C q, C p)`
satisfies `C q - C p = log (C q) - log (C p)`, and the least value of `e^{-A} + e^{-B}` on the
hyperbola `A B = C² p q` is attained there; this is a one-variable statement about
`y ↦ exp (-s e^y) + exp (-s e^{-y})`, whose derivative has the sign of `s sinh y - y`.

## References

* D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on Graphs*, Chapter 8,
  Example 28 (the chain that redraws from its law) and Example 29 (a two-state chain with its
  stationary law). The form for an arbitrary kernel and law is proved here.
* P. Diaconis and L. Saloff-Coste, *Logarithmic Sobolev inequalities for finite Markov chains*,
  Ann. Appl. Probab. 6 (1996), 695–750, to whom the value of the two-point constant is due.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Real

/-- The two-point constant `c(p) = (1 - 2p) / log ((1 - p) / p)`, with the value `1/2`, its
limit, at `p = 1/2`. For `0 < p < 1` it is the logarithmic Sobolev constant of the chain on two
points that redraws from the law with masses `p` and `1 - p`. -/
noncomputable def twoPointConstant (p : ℝ) : ℝ :=
  if p = 1 / 2 then 1 / 2 else (1 - 2 * p) / log ((1 - p) / p)

/-- The two-point constant at `1/2` is `1/2`. -/
theorem twoPointConstant_half : twoPointConstant (1 / 2) = 1 / 2 := by
  simp [twoPointConstant]

/-- The defining formula of the two-point constant away from `1/2`. -/
theorem twoPointConstant_of_ne {p : ℝ} (hp : p ≠ 1 / 2) :
    twoPointConstant p = (1 - 2 * p) / log ((1 - p) / p) := by
  rw [twoPointConstant, ite_eq_right hp]

/-- The two-point constant at `0` is `0`, by the junk values of division and of the logarithm. -/
@[simp]
theorem twoPointConstant_zero : twoPointConstant 0 = 0 := by
  simp [twoPointConstant]

/-- The two-point constant at `1` is `0`, by the junk values of division and of the logarithm. -/
@[simp]
theorem twoPointConstant_one : twoPointConstant 1 = 0 := by
  simp [twoPointConstant]

/-- The two-point constant is symmetric under `p ↦ 1 - p`. -/
@[simp]
theorem twoPointConstant_one_sub (p : ℝ) : twoPointConstant (1 - p) = twoPointConstant p := by
  by_cases hp : p = 1 / 2
  · subst hp
    norm_num
  have hp' : 1 - p ≠ 1 / 2 := fun h => hp (by linarith)
  rw [twoPointConstant_of_ne hp', twoPointConstant_of_ne hp, sub_sub_cancel, ← inv_div (1 - p),
    log_inv]
  ring

/-- `log (1 + x) - log (1 - x)` at `x = 1 - 2p` is `log ((1 - p) / p)`. -/
private theorem log_one_add_sub_log_one_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    log (1 + (1 - 2 * p)) - log (1 - (1 - 2 * p)) = log ((1 - p) / p) := by
  rw [← log_div (by linarith) (by linarith)]
  congr 1
  field_simp
  ring

/-- `log ((1 - p) / p) ≥ 2 (1 - 2p)` for `0 < p ≤ 1/2`, the first term of the series of
`log (1 + x) - log (1 - x)` at `x = 1 - 2p`. -/
private theorem two_mul_le_log_div {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) :
    2 * (1 - 2 * p) ≤ log ((1 - p) / p) := by
  have hx : |1 - 2 * p| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hle := le_hasSum (hasSum_log_sub_log_of_abs_lt_one hx) 0 fun j _ => by
    have : 0 ≤ 1 - 2 * p := by linarith
    positivity
  rw [log_one_add_sub_log_one_sub hp0 (by linarith)] at hle
  simpa using hle

/-- For `0 < p < 1/2`, `log ((1 - p) / p) / (1 - 2p)` is the sum of `2 x^{2k} / (2k + 1)` at
`x = 1 - 2p`. -/
private theorem hasSum_log_div_div {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) :
    HasSum (fun k : ℕ => 2 * (1 / (2 * k + 1)) * (1 - 2 * p) ^ (2 * k))
      (log ((1 - p) / p) / (1 - 2 * p)) := by
  have hx : |1 - 2 * p| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have h := (hasSum_log_sub_log_of_abs_lt_one hx).div_const (1 - 2 * p)
  rw [log_one_add_sub_log_one_sub hp0 (by linarith)] at h
  convert h using 1
  funext k
  have : 1 - 2 * p ≠ 0 := by linarith
  rw [pow_succ]
  field_simp

/-- On `(0, 1)` the two-point constant is positive. -/
theorem twoPointConstant_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < twoPointConstant p := by
  wlog hp : p ≤ 1 / 2 generalizing p
  · rw [← twoPointConstant_one_sub]
    exact this (by linarith) (by linarith) (by linarith)
  rcases hp.lt_or_eq with hp | rfl
  · rw [twoPointConstant_of_ne hp.ne]
    exact div_pos (by linarith)
      ((two_mul_le_log_div hp0 hp.le).trans_lt' (by linarith))
  · rw [twoPointConstant_half]
    norm_num

/-- On `[0, 1]` the two-point constant is at most `1/2`. -/
theorem twoPointConstant_le_half {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    twoPointConstant p ≤ 1 / 2 := by
  wlog hp : p ≤ 1 / 2 generalizing p
  · rw [← twoPointConstant_one_sub]
    exact this (by linarith) (by linarith) (by linarith)
  rcases hp0.lt_or_eq with hp0 | rfl
  · rcases hp.lt_or_eq with hp | rfl
    · have hlog := two_mul_le_log_div hp0 hp.le
      rw [twoPointConstant_of_ne hp.ne, div_le_iff₀ (by linarith)]
      linarith
    · exact twoPointConstant_half.le
  · norm_num

/-- The two-point constant is monotone on `(0, 1/2]`: `c(p) = 1 / Σ 2 x^{2k} / (2k + 1)` with
`x = 1 - 2p`. -/
theorem monotoneOn_twoPointConstant : MonotoneOn twoPointConstant (Ioc 0 (1 / 2)) := by
  intro p hp p' hp' hpp'
  rcases hp'.2.lt_or_eq with hp'2 | rfl
  · have hp2 : p < 1 / 2 := hpp'.trans_lt hp'2
    rw [twoPointConstant_of_ne hp2.ne, twoPointConstant_of_ne hp'2.ne,
      ← inv_div (log ((1 - p) / p)), ← inv_div (log ((1 - p') / p'))]
    have hle : log ((1 - p') / p') / (1 - 2 * p') ≤ log ((1 - p) / p) / (1 - 2 * p) :=
      hasSum_le (fun k => by gcongr; linarith) (hasSum_log_div_div (hp.1.trans_le hpp') hp'2)
        (hasSum_log_div_div hp.1 hp2)
    have hpos : 0 < log ((1 - p') / p') / (1 - 2 * p') := by
      have := two_mul_le_log_div (hp.1.trans_le hpp') hp'2.le
      exact div_pos (by linarith) (by linarith)
    exact inv_anti₀ hpos hle
  · exact (twoPointConstant_le_half hp.1.le (by linarith [hp.2])).trans_eq
      twoPointConstant_half.symm

/-- The two-point constant is continuous on `(0, 1)`. At `1/2`, `log ((1 - p) / p)` has
derivative `-4`, so `(1 - 2p) / log ((1 - p) / p)` tends to `1/2`. -/
theorem continuousOn_twoPointConstant : ContinuousOn twoPointConstant (Ioo 0 1) := by
  intro p hp
  refine ContinuousAt.continuousWithinAt ?_
  rcases eq_or_ne p (1 / 2) with rfl | hp2
  · have hderiv : HasDerivAt (fun x : ℝ => log ((1 - x) / x)) (-4) (1 / 2) := by
      have h := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).div (hasDerivAt_id (1 / 2 : ℝ))
        (by norm_num)).log (by norm_num)
      refine h.congr_deriv ?_
      simp only [id, Pi.div_apply]
      norm_num
    have hlim := (tendsto_const_nhds (x := (-2 : ℝ))).div hderiv.tendsto_slope
      (by norm_num : (-4 : ℝ) ≠ 0)
    rw [show (-2 : ℝ) / -4 = 1 / 2 by norm_num] at hlim
    rw [← continuousWithinAt_compl_self, ContinuousWithinAt, twoPointConstant_half]
    refine hlim.congr' (eventually_nhdsWithin_of_forall fun x hx => ?_)
    rw [twoPointConstant_of_ne (mem_compl_singleton_iff.mp hx), Pi.div_apply, slope_def_field,
      div_div_eq_mul_div]
    norm_num
    ring
  · have hne : (1 - p) / p ≠ 0 := div_ne_zero (by linarith [hp.2]) hp.1.ne'
    have hlog : log ((1 - p) / p) ≠ 0 := log_ne_zero_of_pos_of_ne_one
      (div_pos (by linarith [hp.2]) hp.1) fun h => hp2 (by
        rw [div_eq_one_iff_eq hp.1.ne'] at h
        linarith)
    have hcont : ContinuousAt (fun x : ℝ => (1 - 2 * x) / log ((1 - x) / x)) p :=
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).div
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id hp.1.ne' |>.log hne) hlog
    exact hcont.congr ((eventually_ne_nhds hp2).mono fun x hx =>
      (twoPointConstant_of_ne hx).symm)

/-! ### A one-variable minimization -/

/-- The derivative of `y ↦ exp (-(s e^y)) + exp (-(s e^{-y}))`. -/
private theorem hasDerivAt_exp_neg_mul_exp_add (s y : ℝ) :
    HasDerivAt (fun y => exp (-(s * exp y)) + exp (-(s * exp (-y))))
      (s * exp (-y) * exp (-(s * exp (-y))) - s * exp y * exp (-(s * exp y))) y := by
  have h1 := ((hasDerivAt_exp y).const_mul s).neg.exp
  have h2 := (((hasDerivAt_neg y).exp).const_mul s).neg.exp
  convert h1.add h2 using 1
  simp only [Pi.neg_apply]
  ring

/-- The derivative of `y ↦ exp (-(s e^y)) + exp (-(s e^{-y}))` has the sign of `s sinh y - y`. -/
private theorem deriv_sign_iff {s : ℝ} (hs : 0 < s) (y : ℝ) :
    s * exp y * exp (-(s * exp y)) ≤ s * exp (-y) * exp (-(s * exp (-y))) ↔ y ≤ s * sinh y := by
  rw [mul_assoc, mul_assoc, mul_le_mul_iff_of_pos_left hs, ← exp_add, ← exp_add, exp_le_exp,
    sinh_eq]
  constructor <;> intro h <;> linarith

/-- If `s sinh y₀ = y₀` with `y₀ ≥ 0` and `s cosh y₀ ≥ 1`, then `s sinh y ≤ y` on `[0, y₀]`
and `y ≤ s sinh y` on `[y₀, ∞)`. -/
private theorem mul_sinh_sign {s y₀ : ℝ} (hy₀ : 0 ≤ y₀) (hfix : s * sinh y₀ = y₀)
    (hcosh : 1 ≤ s * cosh y₀) :
    (∀ y ∈ Icc 0 y₀, s * sinh y ≤ y) ∧ ∀ y ∈ Ici y₀, y ≤ s * sinh y := by
  have hs : 0 < s := by
    by_contra hs
    nlinarith [cosh_pos y₀]
  set g : ℝ → ℝ := fun y => s * sinh y - y
  have hg (y : ℝ) : HasDerivAt g (s * cosh y - 1) y :=
    ((hasDerivAt_sinh y).const_mul s).sub (hasDerivAt_id y)
  have hgc : Continuous g := by fun_prop
  have hdiff : Differentiable ℝ g := fun y => (hg y).differentiableAt
  constructor
  · -- `g` is convex on `[0, ∞)`, and vanishes at `0` and at `y₀`.
    have hconv : ConvexOn ℝ (Ici 0) g := by
      refine MonotoneOn.convexOn_of_deriv (convex_Ici 0) hgc.continuousOn hdiff.differentiableOn
        ?_
      rw [interior_Ici]
      intro a ha b hb hab
      rw [(hg a).deriv, (hg b).deriv]
      have : cosh a ≤ cosh b := cosh_le_cosh.mpr (by
        rw [abs_of_pos ha, abs_of_pos hb]
        exact hab)
      nlinarith
    intro y hy
    have := hconv.le_on_segment (x := 0) (y := y₀) (mem_Ici.2 le_rfl) hy₀
      (by rw [segment_eq_Icc hy₀]; exact hy)
    simp only [g, sinh_zero, mul_zero, sub_zero, hfix, sub_self, max_self] at this
    linarith
  · -- `g` is monotone on `[y₀, ∞)`, where `s cosh y ≥ s cosh y₀ ≥ 1`.
    have hmono : MonotoneOn g (Ici y₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici y₀) hgc.continuousOn
        hdiff.differentiableOn ?_
      rw [interior_Ici]
      intro y hy
      rw [(hg y).deriv]
      have : cosh y₀ ≤ cosh y := cosh_le_cosh.mpr (by
        rw [abs_of_nonneg hy₀, abs_of_nonneg (hy₀.trans (le_of_lt hy))]
        exact le_of_lt hy)
      nlinarith
    intro y hy
    have := hmono (mem_Ici.2 le_rfl) hy hy
    simp only [g, hfix, sub_self] at this
    linarith

/-- If `s sinh y₀ = y₀` with `y₀ ≥ 0` and `s cosh y₀ ≥ 1`, then
`y ↦ exp (-(s e^y)) + exp (-(s e^{-y}))` attains its least value at `y₀`: it decreases on
`[0, y₀]`, increases on `[y₀, ∞)`, and is even. -/
private theorem exp_neg_mul_exp_add_le {s y₀ : ℝ} (hs : 0 < s) (hy₀ : 0 ≤ y₀)
    (hfix : s * sinh y₀ = y₀) (hcosh : 1 ≤ s * cosh y₀) (y : ℝ) :
    exp (-(s * exp y₀)) + exp (-(s * exp (-y₀))) ≤ exp (-(s * exp y)) + exp (-(s * exp (-y))) := by
  set F : ℝ → ℝ := fun y => exp (-(s * exp y)) + exp (-(s * exp (-y)))
  obtain ⟨hlow, hhigh⟩ := mul_sinh_sign hy₀ hfix hcosh
  have hF (y : ℝ) := hasDerivAt_exp_neg_mul_exp_add s y
  have hFc : Continuous F := by fun_prop
  have hFd : Differentiable ℝ F := fun y => (hF y).differentiableAt
  have hanti : AntitoneOn F (Icc 0 y₀) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 y₀) hFc.continuousOn hFd.differentiableOn ?_
    rw [interior_Icc]
    intro y hy
    have hsign := deriv_sign_iff hs (-y)
    rw [neg_neg, sinh_neg, mul_neg, neg_le_neg_iff] at hsign
    rw [(hF y).deriv, sub_nonpos, hsign]
    exact hlow y (Ioo_subset_Icc_self hy)
  have hmono : MonotoneOn F (Ici y₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici y₀) hFc.continuousOn hFd.differentiableOn ?_
    rw [interior_Ici]
    intro y hy
    rw [(hF y).deriv, sub_nonneg, deriv_sign_iff hs]
    exact hhigh y (le_of_lt hy)
  have hmin (y : ℝ) (hy : 0 ≤ y) : F y₀ ≤ F y := by
    rcases le_total y y₀ with h | h
    · exact hanti ⟨hy, h⟩ ⟨hy₀, le_rfl⟩ h
    · exact hmono le_rfl h h
  change F y₀ ≤ F y
  rcases le_total 0 y with h | h
  · exact hmin y h
  · have heven : F (-y) = F y := by simp only [F, neg_neg, add_comm]
    rw [← heven]
    exact hmin (-y) (by linarith)

/-- Let `α, β > 0` with `α - β = log α - log β` and `α + β ≥ 2`. On the hyperbola
`A B = α β`, the least value of `e^{-A} + e^{-B}` is `e^{-α} + e^{-β}`. -/
private theorem exp_neg_add_exp_neg_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlog : α - β = log α - log β) (h2 : 2 ≤ α + β) {A : ℝ} (hA : 0 < A) :
    exp (-α) + exp (-β) ≤ exp (-A) + exp (-(α * β / A)) := by
  wlog hle : β ≤ α generalizing α β
  · have := this hβ hα (by linarith) (by linarith) (le_of_not_ge hle)
    rwa [add_comm (exp (-β)), mul_comm β] at this
  -- Parametrize the hyperbola by `A = s e^y`, `α β / A = s e^{-y}` with `s = √(α β)`; the
  -- point `(α, β)` is `y₀ = (log α - log β) / 2`.
  set s := exp ((log α + log β) / 2)
  set y₀ := (log α - log β) / 2
  set y := log A - (log α + log β) / 2
  have hy₀ : 0 ≤ y₀ := by
    have := log_le_log hβ hle
    simp only [y₀]
    linarith
  have hsα : s * exp y₀ = α := by
    rw [← exp_add, show (log α + log β) / 2 + y₀ = log α by simp only [y₀]; ring, exp_log hα]
  have hsβ : s * exp (-y₀) = β := by
    rw [← exp_add, show (log α + log β) / 2 + -y₀ = log β by simp only [y₀]; ring, exp_log hβ]
  have hsA : s * exp y = A := by
    rw [← exp_add, show (log α + log β) / 2 + y = log A by simp only [y]; ring, exp_log hA]
  have hsA' : s * exp (-y) = α * β / A := by
    rw [← exp_add, show (log α + log β) / 2 + -y = log α + log β - log A by simp only [y]; ring,
      exp_sub, exp_add, exp_log hα, exp_log hβ, exp_log hA]
  have hfix : s * sinh y₀ = y₀ := by
    rw [sinh_eq, mul_div_assoc', mul_sub, hsα, hsβ, hlog]
  have hcosh : 1 ≤ s * cosh y₀ := by
    rw [cosh_eq, mul_div_assoc', mul_add, hsα, hsβ]
    linarith
  have key := exp_neg_mul_exp_add_le (exp_pos _) hy₀ hfix hcosh y
  rwa [hsα, hsβ, hsA, hsA'] at key

/-- Under the hypotheses of `exp_neg_add_exp_neg_le`, `e^{-α} + e^{-β} ≤ 1`, the limit of
`e^{-A} + e^{-α β / A}` as `A → ∞`. -/
private theorem exp_neg_add_exp_neg_le_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlog : α - β = log α - log β) (h2 : 2 ≤ α + β) :
    exp (-α) + exp (-β) ≤ 1 := by
  have hlim : Tendsto (fun A => exp (-A) + exp (-(α * β / A))) atTop (𝓝 (0 + exp (-0))) :=
    tendsto_exp_neg_atTop_nhds_zero.add (tendsto_const_nhds.div_atTop tendsto_id).neg.rexp
  rw [neg_zero, exp_zero, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun A hA =>
    exp_neg_add_exp_neg_le hα hβ hlog h2 hA)

/-- Under the hypotheses of `exp_neg_add_exp_neg_le`, every point of the curve
`e^{-A} + e^{-B} = e^{-α} + e^{-β}` has `A, B > 0` and `α β ≤ A B`. -/
private theorem mul_le_mul_of_exp_neg_add_exp_neg_eq {α β A B : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlog : α - β = log α - log β) (h2 : 2 ≤ α + β)
    (h : exp (-A) + exp (-B) = exp (-α) + exp (-β)) :
    0 < A ∧ 0 < B ∧ α * β ≤ A * B := by
  have hone := exp_neg_add_exp_neg_le_one hα hβ hlog h2
  have hA : 0 < A := by
    by_contra hA
    linarith [one_le_exp (by linarith : 0 ≤ -A), exp_pos (-B)]
  have hB : 0 < B := by
    by_contra hB
    linarith [one_le_exp (by linarith : 0 ≤ -B), exp_pos (-A)]
  refine ⟨hA, hB, le_of_not_gt fun hlt => ?_⟩
  have hBlt : B < α * β / A := by rwa [lt_div_iff₀ hA, mul_comm]
  have hmin := exp_neg_add_exp_neg_le hα hβ hlog h2 hA
  have : exp (-(α * β / A)) < exp (-B) := exp_lt_exp.mpr (by linarith)
  linarith

/-! ### The two-point inequality -/

/-- For `0 < p < 1`, `q = 1 - p` and `C = 1 / c(p)`, the pair `(C q, C p)` satisfies the
hypotheses of `exp_neg_add_exp_neg_le`, and `q e^{-C q} = p e^{-C p}`. -/
private theorem inv_twoPointConstant_pair {p C : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hC : C = (twoPointConstant p)⁻¹) :
    0 < C * (1 - p) ∧ 0 < C * p ∧ C * (1 - p) - C * p = log (C * (1 - p)) - log (C * p) ∧
      2 ≤ C * (1 - p) + C * p ∧ (1 - p) * exp (-(C * (1 - p))) = p * exp (-(C * p)) := by
  have hq0 : 0 < 1 - p := by linarith
  have hc := twoPointConstant_pos hp0 hp1
  have hC0 : 0 < C := hC ▸ inv_pos.2 hc
  have hC2 : 2 ≤ C := by
    rw [hC, show (2 : ℝ) = (1 / 2)⁻¹ by norm_num]
    exact inv_anti₀ hc (twoPointConstant_le_half hp0.le hp1.le)
  have hCdiff : C * (1 - p - p) = log (1 - p) - log p := by
    by_cases hp : p = 1 / 2
    · subst hp
      norm_num
    · have hne : 1 - 2 * p ≠ 0 := fun h => hp (by linarith)
      rw [hC, twoPointConstant_of_ne hp, inv_div, ← log_div hq0.ne' hp0.ne',
        show 1 - p - p = 1 - 2 * p by ring, div_mul_cancel₀ _ hne]
  refine ⟨mul_pos hC0 hq0, mul_pos hC0 hp0, ?_, by linarith, ?_⟩
  · rw [log_mul hC0.ne' hq0.ne', log_mul hC0.ne' hp0.ne']
    linear_combination hCdiff
  · have e1 : (1 - p) * exp (-(C * (1 - p))) = exp (log (1 - p) + -(C * (1 - p))) := by
      rw [exp_add, exp_log hq0]
    have e2 : p * exp (-(C * p)) = exp (log p + -(C * p)) := by rw [exp_add, exp_log hp0]
    rw [e1, e2]
    congr 1
    linarith

/-- The two-point entropy inequality when both values are nonzero, for a pair `(α, β)` as in
`exp_neg_add_exp_neg_le` with `p α = q β`. With `m = p a² + q b²`, `h₀ = log (a² / m)` and
`h₁ = log (b² / m)`, the entropy is `p a² h₀ + q b² h₁`, and `A = α - h₀`, `B = β - h₁` lie on
the curve `e^{-A} + e^{-B} = e^{-α} + e^{-β}`, so that `A > 0` and `A B ≥ α β`. -/
private theorem entropy_le_of_ne_zero {p q α β a b : ℝ} (hp0 : 0 < p) (hq0 : 0 < q)
    (hα : 0 < α) (hβ : 0 < β) (hlog : α - β = log α - log β) (h2 : 2 ≤ α + β)
    (hpq : p * α = q * β) (hαk : exp (-α) = p * (exp (-α) + exp (-β)))
    (hβk : exp (-β) = q * (exp (-α) + exp (-β))) (ha : a ≠ 0) (hb : b ≠ 0) :
    p * (a ^ 2 * log (a ^ 2)) + q * (b ^ 2 * log (b ^ 2)) -
      (p * a ^ 2 + q * b ^ 2) * log (p * a ^ 2 + q * b ^ 2) ≤ p * α * (a - b) ^ 2 := by
  have ha2 : 0 < a ^ 2 := by positivity
  have hb2 : 0 < b ^ 2 := by positivity
  set m := p * a ^ 2 + q * b ^ 2 with hm
  have hm0 : 0 < m := by positivity
  set A := α - log (a ^ 2 / m)
  set B := β - log (b ^ 2 / m)
  have hcurve : exp (-A) + exp (-B) = exp (-α) + exp (-β) := by
    have hA : exp (-A) = exp (-α) * (a ^ 2 / m) := by
      rw [show -A = -α + log (a ^ 2 / m) by simp only [A]; ring, exp_add,
        exp_log (div_pos ha2 hm0)]
    have hB : exp (-B) = exp (-β) * (b ^ 2 / m) := by
      rw [show -B = -β + log (b ^ 2 / m) by simp only [B]; ring, exp_add,
        exp_log (div_pos hb2 hm0)]
    rw [hA, hB]
    nth_rewrite 1 [hαk]
    nth_rewrite 2 [hβk]
    field_simp
    ring
  obtain ⟨hA, -, hAB⟩ := mul_le_mul_of_exp_neg_add_exp_neg_eq hα hβ hlog h2 hcurve
  have hent : p * (a ^ 2 * log (a ^ 2)) + q * (b ^ 2 * log (b ^ 2)) - m * log m =
      p * a ^ 2 * (α - A) + q * b ^ 2 * (β - B) := by
    simp only [A, B, sub_sub_cancel]
    rw [log_div ha2.ne' hm0.ne', log_div hb2.ne' hm0.ne']
    linear_combination (-log m) * hm
  rw [hent]
  -- `A · (p α (a - b)² - entropy) = p (A a - α b)² + q b² (A B - α β) ≥ 0`.
  have hprod : 0 ≤ A * (p * α * (a - b) ^ 2 - (p * a ^ 2 * (α - A) + q * b ^ 2 * (β - B))) := by
    have hid : A * (p * α * (a - b) ^ 2 - (p * a ^ 2 * (α - A) + q * b ^ 2 * (β - B))) =
        p * (A * a - α * b) ^ 2 + q * b ^ 2 * (A * B - α * β) := by
      linear_combination (A * b ^ 2 - α * b ^ 2) * hpq
    rw [hid]
    have : 0 ≤ A * B - α * β := by linarith
    positivity
  linarith [(mul_nonneg_iff_of_pos_left hA).mp hprod]

/-- The two-point entropy inequality: for `0 < p < 1`, `q = 1 - p` and real `a, b`,
`c(p) (p a² log a² + q b² log b² - m log m) ≤ p q (a - b)²`, where `m = p a² + q b²`. -/
private theorem twoPointConstant_mul_entropy_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a b : ℝ) :
    twoPointConstant p * (p * (a ^ 2 * log (a ^ 2)) + (1 - p) * (b ^ 2 * log (b ^ 2)) -
      (p * a ^ 2 + (1 - p) * b ^ 2) * log (p * a ^ 2 + (1 - p) * b ^ 2)) ≤
      p * (1 - p) * (a - b) ^ 2 := by
  set q := 1 - p with hq
  have hq0 : 0 < q := by linarith
  have hc := twoPointConstant_pos hp0 hp1
  set C := (twoPointConstant p)⁻¹ with hCdef
  obtain ⟨hα, hβ, hlog, h2, hrel⟩ := inv_twoPointConstant_pair hp0 hp1 hCdef
  -- With `k = e^{-C q} + e^{-C p} ≤ 1`, `e^{-C q} = p k ≤ p` and `e^{-C p} = q k ≤ q`.
  have hk1 := exp_neg_add_exp_neg_le_one hα hβ hlog h2
  have hαk : exp (-(C * q)) = p * (exp (-(C * q)) + exp (-(C * p))) := by
    linear_combination hrel - exp (-(C * q)) * hq
  have hβk : exp (-(C * p)) = q * (exp (-(C * q)) + exp (-(C * p))) := by
    linear_combination -hrel - exp (-(C * p)) * hq
  suffices key : p * (a ^ 2 * log (a ^ 2)) + q * (b ^ 2 * log (b ^ 2)) -
      (p * a ^ 2 + q * b ^ 2) * log (p * a ^ 2 + q * b ^ 2) ≤ C * (p * q * (a - b) ^ 2) by
    calc _ ≤ twoPointConstant p * (C * (p * q * (a - b) ^ 2)) :=
          mul_le_mul_of_nonneg_left key hc.le
      _ = p * q * (a - b) ^ 2 := by rw [hCdef, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rcases eq_or_ne a 0 with rfl | ha
  · -- `a = 0`: the entropy is `-q b² log q`, and `-log q ≤ C p` since `e^{-C p} ≤ q`.
    have hlq : -(C * p) ≤ log q := by
      rw [le_log_iff_exp_le hq0]
      nlinarith [exp_pos (-(C * q)), exp_pos (-(C * p))]
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, log_zero, mul_zero,
      zero_add, zero_sub]
    rw [log_mul hq0.ne' (pow_ne_zero 2 hb), neg_sq]
    nlinarith [mul_le_mul_of_nonneg_left hlq (by positivity : (0 : ℝ) ≤ q * b ^ 2)]
  rcases eq_or_ne b 0 with rfl | hb
  · -- `b = 0`: the entropy is `-p a² log p`, and `-log p ≤ C q` since `e^{-C q} ≤ p`.
    have hlp : -(C * q) ≤ log p := by
      rw [le_log_iff_exp_le hp0]
      nlinarith [exp_pos (-(C * q)), exp_pos (-(C * p))]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, log_zero, mul_zero,
      add_zero, sub_zero]
    rw [log_mul hp0.ne' (pow_ne_zero 2 ha)]
    nlinarith [mul_le_mul_of_nonneg_left hlp (by positivity : (0 : ℝ) ≤ p * a ^ 2)]
  have := entropy_le_of_ne_zero hp0 hq0 hα hβ hlog h2 (by ring) hαk hβk ha hb
  linarith

end Real

namespace MeasureTheory.Measure

variable (π : Measure Bool)

/-- The masses of the two points of `Bool` add up to one under a probability measure. -/
private theorem measureReal_true_eq_one_sub [IsProbabilityMeasure π] :
    π.real {true} = 1 - π.real {false} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_singleton false), Bool.compl_singleton,
    Bool.not_false]

/-- The entropy of a function on `Bool`. -/
private theorem entropy_bool [IsFiniteMeasure π] (g : Bool → ℝ) :
    π.entropy g = π.real {false} * (g false * Real.log (g false)) +
      π.real {true} * (g true * Real.log (g true)) -
      (π.real {false} * g false + π.real {true} * g true) *
        Real.log (π.real {false} * g false + π.real {true} * g true) := by
  rw [entropy_def, integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul]
  rw [add_comm (π.real {true} * g true), add_comm (π.real {true} * (g true * _))]

/-- The variance of a function on `Bool` under a probability measure. -/
private theorem variance_bool [IsProbabilityMeasure π] (f : Bool → ℝ) :
    Var[f; π] = π.real {false} * π.real {true} * (f false - f true) ^ 2 := by
  rw [TauCeti.variance_fintype, integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool, smul_eq_mul]
  rw [measureReal_true_eq_one_sub]
  ring

/-- The logarithmic Sobolev inequality of the chain on two points that redraws from `π`: for a
probability measure `π` on `Bool`, `c(π {false}) Ent_π(f²) ≤ Var_π(f)`, where `c` is the
two-point constant. -/
theorem twoPointConstant_mul_entropy_sq_le_variance [IsProbabilityMeasure π] (f : Bool → ℝ) :
    Real.twoPointConstant (π.real {false}) * π.entropy (fun x => f x ^ 2) ≤ Var[f; π] := by
  have hp0 : 0 ≤ π.real {false} := measureReal_nonneg
  have hp1 : π.real {false} ≤ 1 := by
    linarith [π.measureReal_true_eq_one_sub, (measureReal_nonneg : 0 ≤ π.real {true})]
  rcases hp0.lt_or_eq with hp0 | hp0
  · rcases hp1.lt_or_eq with hp1 | hp1
    · rw [entropy_bool, variance_bool, measureReal_true_eq_one_sub]
      exact Real.twoPointConstant_mul_entropy_le hp0 hp1 (f false) (f true)
    · rw [hp1, Real.twoPointConstant_one, zero_mul]
      exact variance_nonneg f π
  · rw [← hp0, Real.twoPointConstant_zero, zero_mul]
    exact variance_nonneg f π

end MeasureTheory.Measure

namespace ProbabilityTheory.Kernel

/-- The Dirichlet form of a kernel on `Bool` is
`(π₀ κ(false, true) + π₁ κ(true, false)) (f(false) - f(true))² / 2`, where `π₀ = π {false}` and
`π₁ = π {true}`. -/
theorem dirichletForm_bool (κ : Kernel Bool Bool) (π : Measure Bool) (f : Bool → ℝ) :
    κ.dirichletForm π f =
      (π.real {false} * (κ false).real {true} + π.real {true} * (κ true).real {false}) *
        (f false - f true) ^ 2 / 2 := by
  rw [dirichletForm_def]
  simp only [Fintype.sum_bool, sub_self]
  ring

section Bool

variable {κ : Kernel Bool Bool} {π : Measure Bool} [IsProbabilityMeasure π] {r : ℝ}

/-- Lower bound of `logSobolevConstant_bool`, for a Dirichlet form `r (f(false) - f(true))² / 2`
and a law that is not a point mass: the two-point inequality scaled by `r / (2 π₀ π₁)`. -/
private theorem le_logSobolevConstant_of_dirichletForm_bool (hr : 0 ≤ r)
    (hE : ∀ f, κ.dirichletForm π f = r * (f false - f true) ^ 2 / 2)
    (hp : 0 < π.real {false}) (hq : 0 < π.real {true}) :
    r / (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) ≤
      κ.logSobolevConstant π := by
  refine κ.le_logSobolevConstant_of_mul_entropy_sq_le_dirichletForm π
    (π.exists_entropy_sq_ne_zero_of_forall_measureReal_singleton_lt_one
      (Bool.forall_bool.2 ⟨by linarith [π.measureReal_true_eq_one_sub], by
        linarith [π.measureReal_true_eq_one_sub]⟩)) fun f => ?_
  have h := π.twoPointConstant_mul_entropy_sq_le_variance f
  rw [Measure.variance_bool] at h
  rw [hE, mul_assoc]
  calc r / (2 * π.real {false} * π.real {true}) *
        (Real.twoPointConstant (π.real {false}) * π.entropy fun x => f x ^ 2)
      ≤ r / (2 * π.real {false} * π.real {true}) *
        (π.real {false} * π.real {true} * (f false - f true) ^ 2) :=
        mul_le_mul_of_nonneg_left h (by positivity)
    _ = r * (f false - f true) ^ 2 / 2 := by
        field_simp

/-- Upper bound of `logSobolevConstant_bool` at `π₀ = 1/2`: linearizing the inequality at the
constant function one bounds `2 α Var_π(f)` by `E(f)`. -/
private theorem logSobolevConstant_le_of_dirichletForm_bool_of_eq_half
    (hE : ∀ f, κ.dirichletForm π f = r * (f false - f true) ^ 2 / 2)
    (hhalf : π.real {false} = 1 / 2) :
    κ.logSobolevConstant π ≤
      r / (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) := by
  have h := κ.two_mul_mul_variance_le_dirichletForm_of_entropy_sq_le π
    (fun g _ => κ.logSobolevConstant_mul_entropy_sq_le_dirichletForm π g)
    (fun x => if x then 0 else 1)
  rw [Measure.variance_bool, hE] at h
  simp only [Bool.false_eq_true, ↓reduceIte, sub_zero, one_pow, mul_one] at h
  have hq2 : π.real {true} = 1 / 2 := by rw [π.measureReal_true_eq_one_sub, hhalf]; norm_num
  rw [hhalf, hq2] at h ⊢
  rw [Real.twoPointConstant_half]
  norm_num at h ⊢
  linarith

/-- Upper bound of `logSobolevConstant_bool` away from `π₀ = 1/2`: the test function
`f = (π₁, π₀)` has `Ent_π(f²) = π₀ π₁ (π₁ - π₀) (log π₁ - log π₀)` and attains the ratio. -/
private theorem logSobolevConstant_le_of_dirichletForm_bool_of_ne_half
    (hE : ∀ f, κ.dirichletForm π f = r * (f false - f true) ^ 2 / 2)
    (hp : 0 < π.real {false}) (hq : 0 < π.real {true}) (hhalf : π.real {false} ≠ 1 / 2) :
    κ.logSobolevConstant π ≤
      r / (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) := by
  set p := π.real {false} with hpdef
  set q := π.real {true} with hqdef
  have hpq : q = 1 - p := π.measureReal_true_eq_one_sub
  have hqp : q - p ≠ 0 := fun h => hhalf (by linarith)
  have hlog : Real.log q - Real.log p ≠ 0 := fun h =>
    hqp (sub_eq_zero.2 (Real.log_injOn_pos hq hp (sub_eq_zero.1 h)))
  have hent : π.entropy (fun x => (if x then p else q) ^ 2) =
      p * q * ((q - p) * (Real.log q - Real.log p)) := by
    rw [Measure.entropy_bool, ← hpdef, ← hqdef]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [show p * q ^ 2 + q * p ^ 2 = p * q by rw [hpq]; ring, Real.log_pow, Real.log_pow,
      Real.log_mul hp.ne' hq.ne', hpq]
    ring
  have hle := κ.logSobolevConstant_le_dirichletForm_div_entropy_sq π
    (f := fun x => if x then p else q) (by rw [hent]; positivity)
  rw [hE, hent] at hle
  simp only [Bool.false_eq_true, ↓reduceIte] at hle
  refine hle.trans (le_of_eq ?_)
  rw [Real.twoPointConstant_of_ne hhalf, ← hpq, Real.log_div hq.ne' hp.ne',
    show 1 - 2 * p = q - p by rw [hpq]; ring]
  field_simp

end Bool

/-- The logarithmic Sobolev constant of a kernel `κ` on `Bool` for a probability measure `π` is
`(π₀ κ(false, true) + π₁ κ(true, false)) / (2 π₀ π₁) · c(π₀)`, where `π₀ = π {false}`,
`π₁ = π {true}` and `c` is the two-point constant. When `π` is a point mass both sides are `0`. -/
theorem logSobolevConstant_bool (κ : Kernel Bool Bool) (π : Measure Bool)
    [IsProbabilityMeasure π] :
    κ.logSobolevConstant π =
      (π.real {false} * (κ false).real {true} + π.real {true} * (κ true).real {false}) /
        (2 * π.real {false} * π.real {true}) * Real.twoPointConstant (π.real {false}) := by
  have hE := dirichletForm_bool κ π
  have hq := π.measureReal_true_eq_one_sub
  have hp0 : 0 ≤ π.real {false} := measureReal_nonneg
  have hq0 : 0 ≤ π.real {true} := measureReal_nonneg
  by_cases hdeg : π.real {false} = 0 ∨ π.real {true} = 0
  · -- A point mass: every squared function has zero entropy, and the right side divides by `0`.
    have hpq : 2 * π.real {false} * π.real {true} = 0 := by
      rcases hdeg with h | h <;> simp [h]
    rw [hpq, div_zero, zero_mul]
    refine κ.logSobolevConstant_eq_zero_of_forall_entropy_sq_eq_zero π fun f => ?_
    rw [Measure.entropy_bool, hq]
    rcases hdeg with h | h
    · simp [h]
    · simp [show π.real {false} = 1 by linarith]
  push Not at hdeg
  have hp := hp0.lt_of_ne' hdeg.1
  have hq' := hq0.lt_of_ne' hdeg.2
  refine le_antisymm ?_ (le_logSobolevConstant_of_dirichletForm_bool (by positivity) hE hp hq')
  by_cases hhalf : π.real {false} = 1 / 2
  · exact logSobolevConstant_le_of_dirichletForm_bool_of_eq_half hE hhalf
  · exact logSobolevConstant_le_of_dirichletForm_bool_of_ne_half hE hp hq' hhalf

end ProbabilityTheory.Kernel
