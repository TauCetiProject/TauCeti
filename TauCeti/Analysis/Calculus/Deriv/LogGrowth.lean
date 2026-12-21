/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Compactness.Compact
-- Private: the derivative of `log`, the monotonicity criterion and the boundedness of continuous
-- functions on compact intervals are used only inside the proofs below.
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.Compact

/-!
# Subexponential growth from a vanishing logarithmic derivative

A positive differentiable function `ρ` of one real variable whose logarithmic derivative
`ρ' / ρ` tends to `0` at infinity grows *subexponentially*: for every rate `β > 0` there is a
constant `C` with

`ρ t ≤ C exp (β |t - s|) ρ s` for all `t` and `s`

(`TauCeti.exists_forall_le_mul_exp_mul_abs_sub_mul`). A bound `|ρ'| ≤ K ρ` alone gives this with
`β = K` and `C = 1` (Grönwall); the point is that any rate `β > 0` can be reached at the cost of
the constant. Polynomial weights, such as `(1 + s²)^{k/2}` or the weights of a degenerate end of
a gradient flow, are of this kind.

Such a weight is harmless for convolution with an exponentially decaying kernel
`exp (-α |t - s|)` as soon as `β < α`: multiplying the kernel by `ρ t / ρ s` costs at most the
factor `C exp (β |t - s|)`. This is how weighted `Lᵖ` bounds for the Green integral of an
exponential dichotomy are obtained in `TauCeti.Analysis.ODE.GreenIntegral.Weighted`.

The statement for `ρ` is the exponential of one for `log ρ`: a differentiable function `f` with
`|f'| ≤ β` outside a compact interval `[-R, R]` satisfies `|f t - f s| ≤ β |t - s| + B` for some
constant `B` (`TauCeti.exists_forall_abs_sub_le_mul_abs_sub_add`). Outside `[-R, R]` the mean
value inequality applies, and on `[-R, R]` the function `f` is bounded.

## Main results

* `TauCeti.exists_forall_abs_sub_le_mul_abs_sub_add`: a function whose derivative is bounded by
  `β` outside a compact interval is `β`-Lipschitz up to an additive constant.
* `TauCeti.exists_forall_le_mul_exp_mul_abs_sub_mul`: subexponential growth of a positive weight
  whose logarithmic derivative tends to `0` at infinity.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- If `|f'| ≤ β` on `|x| ≥ R` and `|f| ≤ B` on `[-R, R]`, then
`σ (f t - f s) ≤ β (t - s) + 2 B` for `s ≤ t` and a sign `σ = ±1`. The pieces of `[s, t]` outside
`[-R, R]` cost at most `β` times their lengths, and the piece inside at most `2 B`. -/
private theorem mul_sub_le_mul_sub_add {f : ℝ → ℝ} (hf : Differentiable ℝ f) {β R B : ℝ}
    (hβ0 : 0 ≤ β) (hR0 : 0 ≤ R) (hβ : ∀ x, R ≤ |x| → |deriv f x| ≤ β)
    (hB : ∀ x ∈ Icc (-R) R, |f x| ≤ B) {σ : ℝ} (hσ : |σ| = 1) {s t : ℝ} (hst : s ≤ t) :
    σ * (f t - f s) ≤ β * (t - s) + 2 * B := by
  -- `σ f - β x` is antitone on both outer half-lines
  have hanti {D : Set ℝ} (hD : Convex ℝ D) (hDR : ∀ x ∈ interior D, R ≤ |x|) :
      AntitoneOn (fun x ↦ σ * f x - β * x) D := by
    have hd (x : ℝ) : HasDerivAt (fun x ↦ σ * f x - β * x) (σ * deriv f x - β * 1) x :=
      ((hf x).hasDerivAt.const_mul σ).sub ((hasDerivAt_id x).const_mul β)
    refine antitoneOn_of_deriv_nonpos hD
      ((continuous_const.mul hf.continuous).sub (continuous_const.mul continuous_id)).continuousOn
      (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
    rw [(hd x).deriv, mul_one]
    have h₁ : σ * deriv f x ≤ |deriv f x| :=
      (le_abs_self _).trans (by rw [abs_mul, hσ, one_mul])
    linarith [hβ x (hDR x hx)]
  have hL := hanti (convex_Iic (-R)) fun x hx ↦ by
    rw [interior_Iic, mem_Iio] at hx
    exact le_abs.2 (Or.inr (by linarith))
  have hR := hanti (convex_Ici R) fun x hx ↦ by
    rw [interior_Ici, mem_Ioi] at hx
    exact hx.le.trans (le_abs_self x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨by linarith, hR0⟩)
  by_cases h₁ : t ≤ -R
  · have := hL (show s ∈ Iic (-R) from hst.trans h₁) (show t ∈ Iic (-R) from h₁) hst
    simp only at this
    linarith
  by_cases h₂ : R ≤ s
  · have := hR (show s ∈ Ici R from h₂) (show t ∈ Ici R from h₂.trans hst) hst
    simp only at this
    linarith
  push Not at h₁ h₂
  -- cut `[s, t]` at `s' = max s (-R)` and `t' = min t R`
  set s' := max s (-R)
  set t' := min t R
  have hs' : s' ∈ Icc (-R) R := ⟨le_max_right _ _, max_le h₂.le (by linarith)⟩
  have ht' : t' ∈ Icc (-R) R := ⟨le_min h₁.le (by linarith), min_le_right _ _⟩
  have hst' : s' ≤ t' := max_le (le_min hst h₂.le) (le_min h₁.le (by linarith))
  have e₁ : σ * (f t - f t') ≤ β * (t - t') := by
    rcases le_total R t with h | h
    · have := hR (show t' ∈ Ici R from le_min h le_rfl) (show t ∈ Ici R from h) (min_le_left _ _)
      simp only at this
      linarith
    · simp [t', min_eq_left h]
  have e₂ : σ * (f s' - f s) ≤ β * (s' - s) := by
    rcases le_total s (-R) with h | h
    · have := hL (show s ∈ Iic (-R) from h) (show s' ∈ Iic (-R) from max_le h le_rfl)
        (le_max_left _ _)
      simp only at this
      linarith
    · simp [s', max_eq_left h]
  have ht'' := abs_le.1 (hB t' ht')
  have hs'' := abs_le.1 (hB s' hs')
  have e₃ : σ * (f t' - f s') ≤ 2 * B :=
    calc σ * (f t' - f s') ≤ |σ * (f t' - f s')| := le_abs_self _
      _ = |f t' - f s'| := by rw [abs_mul, hσ, one_mul]
      _ ≤ 2 * B := abs_le.2 ⟨by linarith, by linarith⟩
  have e₄ : 0 ≤ β * (t' - s') := mul_nonneg hβ0 (sub_nonneg.2 hst')
  linarith

/-- **Lipschitz up to a constant.** If `f` is differentiable and `|f'| ≤ β` wherever `|x| ≥ R`,
then `|f t - f s| ≤ β |t - s| + B` for some constant `B` and all `t`, `s`. -/
theorem exists_forall_abs_sub_le_mul_abs_sub_add {f : ℝ → ℝ} (hf : Differentiable ℝ f) {β R : ℝ}
    (hβ : ∀ x, R ≤ |x| → |deriv f x| ≤ β) : ∃ B, ∀ t s, |f t - f s| ≤ β * |t - s| + B := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hβ' (x : ℝ) (hx : R' ≤ |x|) : |deriv f x| ≤ β := hβ x ((le_max_left R 0).trans hx)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ' R' (abs_of_nonneg hR').ge)
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  refine ⟨2 * B, fun t s ↦ ?_⟩
  wlog hst : s ≤ t generalizing t s
  · rw [abs_sub_comm, abs_sub_comm t s]
    exact this s t (le_of_not_ge hst)
  have hB' (x : ℝ) (hx : x ∈ Icc (-R') R') : |f x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB x hx
  have h₁ := mul_sub_le_mul_sub_add hf hβ0 hR' hβ' hB' abs_one hst
  have h₂ := mul_sub_le_mul_sub_add hf hβ0 hR' hβ' hB' (σ := -1) (by simp) hst
  rw [abs_of_nonneg (sub_nonneg.2 hst), abs_le]
  constructor <;> linarith

/-- **Subexponential growth.** A positive differentiable weight `ρ` whose logarithmic derivative
`ρ' / ρ` tends to `0` at infinity satisfies, for every `β > 0`,
`ρ t ≤ C exp (β |t - s|) ρ s` for some constant `C` and all `t`, `s`. -/
theorem exists_forall_le_mul_exp_mul_abs_sub_mul {ρ : ℝ → ℝ} (hρ : Differentiable ℝ ρ)
    (hpos : ∀ x, 0 < ρ x) (hlim : Tendsto (fun x ↦ deriv ρ x / ρ x) (cocompact ℝ) (𝓝 0))
    {β : ℝ} (hβ : 0 < β) :
    ∃ C, ∀ t s, ρ t ≤ C * Real.exp (β * |t - s|) * ρ s := by
  -- outside a compact set, hence outside some `[-R, R]`, the logarithmic derivative is at most `β`
  obtain ⟨L, hL, hLβ⟩ := (hasBasis_cocompact.eventually_iff).1
    (hlim.eventually (Metric.closedBall_mem_nhds (0 : ℝ) hβ))
  obtain ⟨R, hR⟩ := hL.isBounded.subset_closedBall 0
  have hlog (x : ℝ) : HasDerivAt (fun x ↦ Real.log (ρ x)) (deriv ρ x / ρ x) x :=
    (hρ x).hasDerivAt.log (hpos x).ne'
  have hbound (x : ℝ) (hx : R + 1 ≤ |x|) : |deriv (fun x ↦ Real.log (ρ x)) x| ≤ β := by
    have hxL : x ∉ L := fun h ↦ by
      have := hR h
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
      linarith
    have := hLβ hxL
    rwa [Real.dist_eq, sub_zero, ← (hlog x).deriv] at this
  obtain ⟨B, hB⟩ := exists_forall_abs_sub_le_mul_abs_sub_add
    (fun x ↦ (hlog x).differentiableAt) hbound
  refine ⟨Real.exp B, fun t s ↦ ?_⟩
  have h := (abs_sub_le_iff.1 (hB t s)).1
  calc ρ t = Real.exp (Real.log (ρ t)) := (Real.exp_log (hpos t)).symm
    _ ≤ Real.exp (B + β * |t - s| + Real.log (ρ s)) := Real.exp_le_exp.2 (by linarith)
    _ = Real.exp B * Real.exp (β * |t - s|) * ρ s := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log (hpos s)]

end TauCeti
