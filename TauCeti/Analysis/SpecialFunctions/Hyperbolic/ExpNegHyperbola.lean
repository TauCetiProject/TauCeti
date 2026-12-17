/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Analysis.SpecialFunctions.Trigonometric.SineRatio

/-!
# The least value of `e^{-A} + e^{-B}` on a hyperbola

On the hyperbola `A B = α β` in the positive quadrant, the sum `e^{-A} + e^{-B}` attains its
least value at `(α, β)` as soon as `α - β = log α - log β` and `α + β ≥ 2`. Parametrizing the
hyperbola by `A = s e^y` and `B = s e^{-y}` with `s = √(α β)` turns this into a statement about the
even function `y ↦ exp (-(s e^y)) + exp (-(s e^{-y}))`, whose derivative has the sign of
`s sinh y - y`; the convexity of `sinh` on `[0, ∞)` locates the sign changes of `s sinh y - y`.

As consequences, `e^{-α} + e^{-β} ≤ 1`, the limit of `e^{-A} + e^{-α β / A}` as `A → ∞`, and every
point of the curve `e^{-A} + e^{-B} = e^{-α} + e^{-β}` lies in the positive quadrant above the
hyperbola, `α β ≤ A B`. This is the analytic core of the logarithmic Sobolev inequality on two
points.

## Main statements

* `Real.mul_sinh_sign`: if `s sinh y₀ = y₀` with `y₀ ≥ 0` and `s cosh y₀ ≥ 1`, then `s > 0`, and
  `s sinh y - y` is nonpositive on `[0, y₀]` and nonnegative on `[y₀, ∞)`.
* `Real.exp_neg_mul_exp_add_le`: under the same hypotheses,
  `y ↦ exp (-(s e^y)) + exp (-(s e^{-y}))` attains its least value at `y₀`.
* `Real.exp_neg_add_exp_neg_le`: the least value of `e^{-A} + e^{-B}` on the hyperbola
  `A B = α β` is `e^{-α} + e^{-β}`.
* `Real.exp_neg_add_exp_neg_le_one`: `e^{-α} + e^{-β} ≤ 1`.
* `Real.mul_le_mul_of_exp_neg_add_exp_neg_eq`: the curve `e^{-A} + e^{-B} = e^{-α} + e^{-β}` lies
  in the region `A, B > 0`, `α β ≤ A B`.
-/

public section

open Filter Set
open scoped Topology

namespace Real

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

/-- If `s sinh y₀ = y₀` with `y₀ ≥ 0` and `s cosh y₀ ≥ 1`, then `s > 0`, `s sinh y ≤ y` on
`[0, y₀]` and `y ≤ s sinh y` on `[y₀, ∞)`. -/
theorem mul_sinh_sign {s y₀ : ℝ} (hy₀ : 0 ≤ y₀) (hfix : s * sinh y₀ = y₀)
    (hcosh : 1 ≤ s * cosh y₀) :
    0 < s ∧ (∀ y ∈ Icc 0 y₀, s * sinh y ≤ y) ∧ ∀ y ∈ Ici y₀, y ≤ s * sinh y := by
  have hs : 0 < s := by
    by_contra hs
    nlinarith [cosh_pos y₀]
  refine ⟨hs, ?_, ?_⟩
  · -- `s sinh y - y` is convex on `[0, ∞)`, and vanishes at `0` and at `y₀`.
    have hconv : ConvexOn ℝ (Ici 0) fun y => s • sinh y - id y :=
      (strictConvexOn_sinh_Ici.convexOn.smul hs.le).sub (concaveOn_id (convex_Ici 0))
    intro y hy
    have := hconv.le_on_segment (x := 0) (y := y₀) (mem_Ici.2 le_rfl) hy₀
      (by rw [segment_eq_Icc hy₀]; exact hy)
    simp only [smul_eq_mul, id, sinh_zero, mul_zero, hfix, sub_self, max_self] at this
    linarith
  · -- `s sinh y - y` is monotone on `[y₀, ∞)`, where `s cosh y ≥ s cosh y₀ ≥ 1`.
    have hg (y : ℝ) : HasDerivAt (fun y => s * sinh y - y) (s * cosh y - 1) y :=
      ((hasDerivAt_sinh y).const_mul s).sub (hasDerivAt_id y)
    have hmono : MonotoneOn (fun y => s * sinh y - y) (Ici y₀) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici y₀) (by fun_prop)
        (fun y _ => (hg y).differentiableAt.differentiableWithinAt) ?_
      rw [interior_Ici]
      intro y hy
      rw [(hg y).deriv]
      have : cosh y₀ ≤ cosh y := cosh_le_cosh.mpr (by
        rw [abs_of_nonneg hy₀, abs_of_nonneg (hy₀.trans (le_of_lt hy))]
        exact le_of_lt hy)
      nlinarith
    intro y hy
    have := hmono (mem_Ici.2 le_rfl) hy hy
    simp only [hfix, sub_self] at this
    linarith

/-- If `s sinh y₀ = y₀` with `y₀ ≥ 0` and `s cosh y₀ ≥ 1`, then
`y ↦ exp (-(s e^y)) + exp (-(s e^{-y}))` attains its least value at `y₀`: it decreases on
`[0, y₀]`, increases on `[y₀, ∞)`, and is even. -/
theorem exp_neg_mul_exp_add_le {s y₀ : ℝ} (hy₀ : 0 ≤ y₀)
    (hfix : s * sinh y₀ = y₀) (hcosh : 1 ≤ s * cosh y₀) (y : ℝ) :
    exp (-(s * exp y₀)) + exp (-(s * exp (-y₀))) ≤ exp (-(s * exp y)) + exp (-(s * exp (-y))) := by
  set F : ℝ → ℝ := fun y => exp (-(s * exp y)) + exp (-(s * exp (-y)))
  obtain ⟨hs, hlow, hhigh⟩ := mul_sinh_sign hy₀ hfix hcosh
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
  have heven : F (-y) = F y := by simp only [F, neg_neg, add_comm]
  have key : F y₀ ≤ F y := by
    rcases le_total 0 y with h | h
    · exact hmin y h
    · rw [← heven]
      exact hmin (-y) (by linarith)
  simpa only [F] using key

/-- Let `α, β > 0` with `α - β = log α - log β` and `α + β ≥ 2`. On the hyperbola
`A B = α β`, the least value of `e^{-A} + e^{-B}` is `e^{-α} + e^{-β}`. -/
theorem exp_neg_add_exp_neg_le {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlog : α - β = log α - log β) (h2 : 2 ≤ α + β) {A : ℝ} (hA : 0 < A) :
    exp (-α) + exp (-β) ≤ exp (-A) + exp (-(α * β / A)) := by
  wlog hle : β ≤ α generalizing α β
  · have := this hβ hα (by linarith) (by linarith) (le_of_not_ge hle)
    rwa [add_comm (exp (-β)), mul_comm β] at this
  -- Parametrize the hyperbola by `A = s e^y`, `α β / A = s e^{-y}` with `s = √(α β)`; the
  -- point `(α, β)` is `y₀ = (log α - log β) / 2`.
  set s := exp ((log α + log β) / 2)
  set y₀ := (log α - log β) / 2 with hy₀def
  set y := log A - (log α + log β) / 2 with hydef
  have hy₀ : 0 ≤ y₀ := by
    have := log_le_log hβ hle
    linarith
  have hsα : s * exp y₀ = α := by
    rw [← exp_add]
    convert exp_log hα using 2
    linarith
  have hsβ : s * exp (-y₀) = β := by
    rw [← exp_add]
    convert exp_log hβ using 2
    linarith
  have hsA : s * exp y = A := by
    rw [← exp_add]
    convert exp_log hA using 2
    linarith
  have hsA' : s * exp (-y) = α * β / A := by
    have hαβ : 0 < α * β := mul_pos hα hβ
    rw [← exp_add]
    convert exp_log (div_pos hαβ hA) using 2
    rw [log_div hαβ.ne' hA.ne', log_mul hα.ne' hβ.ne']
    linarith
  have hfix : s * sinh y₀ = y₀ := by
    rw [sinh_eq, mul_div_assoc', mul_sub, hsα, hsβ, hlog]
  have hcosh : 1 ≤ s * cosh y₀ := by
    rw [cosh_eq, mul_div_assoc', mul_add, hsα, hsβ]
    linarith
  have key := exp_neg_mul_exp_add_le hy₀ hfix hcosh y
  rwa [hsα, hsβ, hsA, hsA'] at key

/-- Under the hypotheses of `Real.exp_neg_add_exp_neg_le`, `e^{-α} + e^{-β} ≤ 1`, the limit of
`e^{-A} + e^{-α β / A}` as `A → ∞`. -/
theorem exp_neg_add_exp_neg_le_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hlog : α - β = log α - log β) (h2 : 2 ≤ α + β) :
    exp (-α) + exp (-β) ≤ 1 := by
  have hlim : Tendsto (fun A => exp (-A) + exp (-(α * β / A))) atTop (𝓝 (0 + exp (-0))) :=
    tendsto_exp_neg_atTop_nhds_zero.add (tendsto_const_nhds.div_atTop tendsto_id).neg.rexp
  rw [neg_zero, exp_zero, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun A hA =>
    exp_neg_add_exp_neg_le hα hβ hlog h2 hA)

/-- Under the hypotheses of `Real.exp_neg_add_exp_neg_le`, every point of the curve
`e^{-A} + e^{-B} = e^{-α} + e^{-β}` has `A, B > 0` and `α β ≤ A B`. -/
theorem mul_le_mul_of_exp_neg_add_exp_neg_eq {α β A B : ℝ} (hα : 0 < α) (hβ : 0 < β)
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

end Real
