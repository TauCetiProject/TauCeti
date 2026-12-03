/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Smooth dependence of fixed points on a parameter

Let `Φ : E × X → X` be a family of self-maps of a Banach space `X`, parametrized by a Banach space
`E`, and let `x₀` be a fixed point of `Φ (e₀, ·)`. If `Φ` is `C^n`, `n ≠ 0`, at `(e₀, x₀)` and its
partial derivative in `x` there has operator norm less than `1`, then the fixed point persists and
depends `C^n` on the parameter: the equation `x - Φ (e, x) = 0` has invertible partial derivative
`1 - ∂ₓΦ` in `x`, so the implicit function theorem (`ContDiffAt.implicitFunction`) solves it near
`(e₀, x₀)`. Any map `S` that picks out the fixed points of `Φ (e, ·)` near `(e₀, x₀)` therefore
agrees near `e₀` with the implicit function, and is `C^n` at `e₀`
(`ContDiffAt.contDiffAt_of_isFixedPt_of_norm_lt_one`).

The derivative bound holds in particular when `Φ (e₀, ·)` contracts the points near `x₀` towards
`x₀` with a constant `K < 1` (`ContDiffAt.contDiffAt_of_isFixedPt_of_norm_sub_le`). This is the
situation of a fixed point found by the contraction principle, where `S e` is the unique fixed
point of `Φ (e, ·)` in a ball: once the fixed point at `e₀` lies inside the ball and `Φ` is `C^n`,
the fixed point is a `C^n` function of the parameter.
-/

public section

open Filter Function
open scoped ContDiff Topology

namespace ContDiffAt

variable {𝕜 E X : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X] {Φ : E × X → X} {e₀ : E} {x₀ : X}
  {n : ℕ∞ω} {S : E → X}

/-- **Smooth dependence of a fixed point on a parameter.** Let `Φ : E × X → X` be `C^n`,
`n ≠ 0`, at `(e₀, x₀)`, where `x₀` is a fixed point of `Φ (e₀, ·)` at which the partial
derivative of `Φ` in `x` has norm less than `1`. If `S e` is the only fixed point of `Φ (e, ·)`
near `x₀`, for `e` near `e₀`, then `S` is `C^n` at `e₀`. -/
theorem contDiffAt_of_isFixedPt_of_norm_lt_one (hΦ : ContDiffAt 𝕜 n Φ (e₀, x₀)) (hn : n ≠ 0)
    (hx₀ : IsFixedPt (fun x ↦ Φ (e₀, x)) x₀)
    (hlt : ‖fderiv 𝕜 Φ (e₀, x₀) ∘L ContinuousLinearMap.inr 𝕜 E X‖ < 1)
    (hS : ∀ᶠ p in 𝓝 (e₀, x₀), IsFixedPt (fun x ↦ Φ (p.1, x)) p.2 → S p.1 = p.2) :
    ContDiffAt 𝕜 n S e₀ := by
  -- Solve `x - Φ (e, x) = 0`, whose partial derivative in `x` is `1 - ∂ₓΦ`.
  set F : E × X → X := fun p ↦ p.2 - Φ p
  have hF : ContDiffAt 𝕜 n F (e₀, x₀) := contDiffAt_snd.sub hΦ
  have hd : HasFDerivAt Φ (fderiv 𝕜 Φ (e₀, x₀)) (e₀, x₀) :=
    (hΦ.differentiableAt hn).hasFDerivAt
  have hF' : HasFDerivAt F (ContinuousLinearMap.snd 𝕜 E X - fderiv 𝕜 Φ (e₀, x₀)) (e₀, x₀) :=
    hasFDerivAt_snd.sub hd
  have hinv : (fderiv 𝕜 F (e₀, x₀) ∘L ContinuousLinearMap.inr 𝕜 E X).IsInvertible := by
    have hpartial : fderiv 𝕜 F (e₀, x₀) ∘L ContinuousLinearMap.inr 𝕜 E X =
        1 - fderiv 𝕜 Φ (e₀, x₀) ∘L ContinuousLinearMap.inr 𝕜 E X := by
      rw [hF'.fderiv]
      ext x
      simp
    rw [hpartial]
    exact ⟨ContinuousLinearEquiv.ofUnit (isUnit_one_sub_of_norm_lt_one hlt).unit, rfl⟩
  set g := hF.implicitFunction hn hinv
  have hg₀ : g e₀ = x₀ := hF.implicitFunction_apply_self hn hinv
  have hgc : ContDiffAt 𝕜 n g e₀ := hF.contDiffAt_implicitFunction hn hinv
  -- Near `e₀` the implicit function takes values near `x₀`, where `S` picks the fixed point.
  have hgt : Tendsto (fun e ↦ (e, g e)) (𝓝 e₀) (𝓝 (e₀, x₀)) := by
    simpa [hg₀] using (continuousAt_id.prodMk (hgc.continuousAt (n := n))).tendsto
  refine hgc.congr_of_eventuallyEq ?_
  filter_upwards [hF.eventually_apply_implicitFunction hn hinv, hgt.eventually hS] with e he hSe
  refine hSe ?_
  have h0 : F (e₀, x₀) = 0 := sub_eq_zero.2 hx₀.symm
  exact (sub_eq_zero.1 (he.trans h0)).symm

/-- **Smooth dependence of the fixed point of a contraction on a parameter.** Let `Φ : E × X → X`
be `C^n`, `n ≠ 0`, at `(e₀, x₀)`, where `x₀` is a fixed point of `Φ (e₀, ·)` and
`‖Φ (e₀, x) - x₀‖ ≤ K ‖x - x₀‖` for `x` near `x₀`, with `K < 1`. If `S e` is the only fixed point
of `Φ (e, ·)` near `x₀`, for `e` near `e₀`, then `S` is `C^n` at `e₀`. -/
theorem contDiffAt_of_isFixedPt_of_norm_sub_le (hΦ : ContDiffAt 𝕜 n Φ (e₀, x₀)) (hn : n ≠ 0)
    (hx₀ : IsFixedPt (fun x ↦ Φ (e₀, x)) x₀) {K : ℝ} (hK : K < 1)
    (hK' : ∀ᶠ x in 𝓝 x₀, ‖Φ (e₀, x) - Φ (e₀, x₀)‖ ≤ K * ‖x - x₀‖)
    (hS : ∀ᶠ p in 𝓝 (e₀, x₀), IsFixedPt (fun x ↦ Φ (p.1, x)) p.2 → S p.1 = p.2) :
    ContDiffAt 𝕜 n S e₀ := by
  -- The partial derivative of a map contracting towards `x₀` has norm at most `K`.
  have hd : HasFDerivAt (fun x ↦ Φ (e₀, x))
      (fderiv 𝕜 Φ (e₀, x₀) ∘L ContinuousLinearMap.inr 𝕜 E X) x₀ :=
    (hΦ.differentiableAt hn).hasFDerivAt.comp x₀ (hasFDerivAt_prodMk_right e₀ x₀)
  have hK'' : ∀ᶠ x in 𝓝 x₀, ‖Φ (e₀, x) - Φ (e₀, x₀)‖ ≤ max K 0 * ‖x - x₀‖ :=
    hK'.mono fun x hx ↦ hx.trans (by gcongr; exact le_max_left K 0)
  exact hΦ.contDiffAt_of_isFixedPt_of_norm_lt_one hn hx₀
    ((hd.le_of_lip' (le_max_right K 0) hK'').trans_lt (max_lt hK one_pos)) hS

end ContDiffAt
