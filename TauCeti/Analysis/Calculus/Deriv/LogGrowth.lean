/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Compactness.Compact
-- Private: the derivative of `log`, the mean value inequality and the boundedness of continuous
-- functions on compact intervals are used only inside the proofs below.
import Mathlib.Analysis.Calculus.MeanValue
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

/-- **Lipschitz up to a constant.** If `f` is differentiable and `|f'| ≤ β` wherever `|x| ≥ R`,
then `|f t - f s| ≤ β |t - s| + B` for some constant `B` and all `t`, `s`. -/
theorem exists_forall_abs_sub_le_mul_abs_sub_add {f : ℝ → ℝ} (hf : Differentiable ℝ f) {β R : ℝ}
    (hβ : ∀ x, R ≤ |x| → |deriv f x| ≤ β) : ∃ B, ∀ t s, |f t - f s| ≤ β * |t - s| + B := by
  set R' := max R 0
  have hR' : 0 ≤ R' := le_max_right R 0
  have hβ' (x : ℝ) (hx : R' ≤ |x|) : |deriv f x| ≤ β := hβ x ((le_max_left R 0).trans hx)
  have hβ0 : 0 ≤ β := (abs_nonneg _).trans (hβ' R' (abs_of_nonneg hR').ge)
  -- the mean value inequality on the two outer half-lines
  have hmvt {D : Set ℝ} (hD : Convex ℝ D) (hDR : ∀ x ∈ D, R' ≤ |x|) {x y : ℝ} (hx : x ∈ D)
      (hy : y ∈ D) (hxy : x ≤ y) : |f y - f x| ≤ β * (y - x) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hxy)] using
      hD.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hf z) (fun z hz ↦ hβ' z (hDR z hz)) hx hy
  have hL {x y : ℝ} (hx : x ≤ -R') (hy : y ≤ -R') : x ≤ y → |f y - f x| ≤ β * (y - x) :=
    hmvt (convex_Iic (-R')) (fun z hz ↦ le_abs.2 (Or.inr (by linarith [mem_Iic.1 hz]))) hx hy
  have hR {x y : ℝ} (hx : R' ≤ x) (hy : R' ≤ y) : x ≤ y → |f y - f x| ≤ β * (y - x) :=
    hmvt (convex_Ici R') (fun z hz ↦ (mem_Ici.1 hz).trans (le_abs_self z)) hx hy
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := -R') (b := R')).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hB' (x : ℝ) (hx : x ∈ Icc (-R') R') : |f x| ≤ B := by
    simpa only [Real.norm_eq_abs] using hB x hx
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB' 0 ⟨by linarith, hR'⟩)
  refine ⟨2 * B, fun t s ↦ ?_⟩
  wlog hst : s ≤ t generalizing t s
  · rw [abs_sub_comm, abs_sub_comm t s]
    exact this s t (le_of_not_ge hst)
  rw [abs_of_nonneg (sub_nonneg.2 hst)]
  by_cases h₁ : t ≤ -R'
  · linarith [hL (hst.trans h₁) h₁ hst]
  by_cases h₂ : R' ≤ s
  · linarith [hR h₂ (h₂.trans hst) hst]
  push Not at h₁ h₂
  -- cut `[s, t]` at `s' = max s (-R')` and `t' = min t R'`; the middle piece costs at most `2 B`
  set s' := max s (-R')
  set t' := min t R'
  have e₁ : |f t - f t'| ≤ β * (t - t') := by
    rcases le_total R' t with h | h
    · exact hR (le_min h le_rfl) h (min_le_left _ _)
    · simp [t', min_eq_left h]
  have e₂ : |f s' - f s| ≤ β * (s' - s) := by
    rcases le_total s (-R') with h | h
    · exact hL h (max_le h le_rfl) (le_max_left _ _)
    · simp [s', max_eq_left h]
  have ht' := abs_le.1 (hB' t' ⟨le_min h₁.le (by linarith), min_le_right _ _⟩)
  have hs' := abs_le.1 (hB' s' ⟨le_max_right _ _, max_le h₂.le (by linarith)⟩)
  have e₃ : 0 ≤ β * (t' - s') :=
    mul_nonneg hβ0 (sub_nonneg.2 (max_le (le_min hst h₂.le) (le_min h₁.le (by linarith))))
  have e₄ := abs_sub_le (f t) (f t') (f s)
  have e₅ := abs_sub_le (f t') (f s') (f s)
  have e₆ : |f t' - f s'| ≤ 2 * B := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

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
