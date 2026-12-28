/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Dynamics.FixedPoints.Basic
import Mathlib.Analysis.Normed.Ring.Units

/-!
# Smooth dependence of fixed points on a parameter

Let `Φ : E₁ × E₂ → E₂` be a family of self-maps `Φ (x, ·)` of a Banach space `E₂`, parametrized
by a Banach space `E₁` and of class `C^n` at a point `u = (x₀, y₀)` with `Φ u = y₀`. If the fixed
point `y₀` of `Φ (x₀, ·)` is nondegenerate, in the sense that `1 - ∂₂Φ(u)` is invertible, then the
fixed points of `Φ (x, ·)` near `y₀` form, for `x` near `x₀`, the graph of a map `ψ` of class `C^n`
at `x₀` (`ContDiffAt.exists_contDiffAt_and_eventually_apply_eq_iff`). This is the implicit function
theorem `ContDiffAt.implicitFunction` for the equation `y - Φ (x, y) = 0`. On a
finite-dimensional manifold, where nondegeneracy is a condition on eigenvalues, the same
continuation is `TauCeti.IsNondegenerateFixedPt.exists_contMDiffAt_fixedPt_continuation`; here the
spaces may be infinite dimensional, as for fixed-point formulations of nonlinear elliptic equations.

The hypothesis holds when `‖∂₂Φ(u)‖ < 1`, since then `1 - ∂₂Φ(u)` is inverted by its Neumann series
(`ContDiffAt.exists_contDiffAt_and_eventually_apply_eq_iff_of_norm_lt_one`). This is the case of a
family of contractions with constant `c < 1`, whose fixed points are therefore not only unique
but depend on the parameter as smoothly as the family does. Any map `S` that picks out the fixed
points of `Φ (x, ·)` near `u` therefore agrees near `x₀` with `ψ`, and is `C^n` at `x₀`
(`ContDiffAt.contDiffAt_of_isFixedPt_of_norm_lt_one`). The derivative bound holds in particular
when `Φ (x₀, ·)` contracts the points near `y₀` towards `y₀` with a constant `K < 1`
(`ContDiffAt.contDiffAt_of_isFixedPt_of_norm_sub_le`), the situation of a fixed point found by the
contraction principle, where `S x` is the unique fixed point of `Φ (x, ·)` in a ball.

## Main results

* `ContDiffAt.exists_contDiffAt_and_eventually_apply_eq_iff`: a nondegenerate fixed point of a
  `C^n` family continues to a `C^n` family of fixed points, which are all the fixed points nearby.
* `ContDiffAt.exists_contDiffAt_and_eventually_apply_eq_iff_of_norm_lt_one`: the same when the
  partial derivative in the fixed-point variable has norm less than one.
* `ContDiffAt.contDiffAt_of_isFixedPt_of_norm_lt_one`,
  `ContDiffAt.contDiffAt_of_isFixedPt_of_norm_sub_le`: a map selecting the fixed points near such
  a fixed point is `C^n`.
* `ContDiffAt.eventually_eq_of_apply_eq_of_continuousAt`: near a nondegenerate fixed point, a
  continuous branch of fixed points is the only fixed point.
-/

public section

open scoped ContDiff Topology

variable {𝕜 : Type*} [RCLike 𝕜]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace 𝕜 E₁] [CompleteSpace E₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂] [CompleteSpace E₂]
  {Φ : E₁ × E₂ → E₂} {u : E₁ × E₂} {n : ℕ∞ω}

namespace ContDiffAt

/-- **Smooth continuation of a nondegenerate fixed point.** Let `Φ : E₁ × E₂ → E₂` be `C^n` at
`u`, `n ≠ 0`, with `Φ u = u.2`, and let `1 - ∂₂Φ(u)` be invertible. Then there is a map `ψ`, of
class `C^n` at `u.1`, with `ψ u.1 = u.2`, such that near `u` the fixed points of the maps
`Φ (x, ·)` are exactly the points `(x, ψ x)`. -/
theorem exists_contDiffAt_and_eventually_apply_eq_iff (hΦ : ContDiffAt 𝕜 n Φ u) (hn : n ≠ 0)
    (hu : Φ u = u.2)
    (hinv : (ContinuousLinearMap.id 𝕜 E₂ - fderiv 𝕜 Φ u ∘L .inr 𝕜 E₁ E₂).IsInvertible) :
    ∃ ψ : E₁ → E₂, ψ u.1 = u.2 ∧ ContDiffAt 𝕜 n ψ u.1 ∧
      ∀ᶠ v in 𝓝 u, Φ v = v.2 ↔ ψ v.1 = v.2 := by
  -- The fixed points are the zeros of `f (x, y) = y - Φ (x, y)`.
  set f : E₁ × E₂ → E₂ := fun v ↦ v.2 - Φ v with hf_def
  have hf : ContDiffAt 𝕜 n f u := contDiffAt_snd.sub hΦ
  have hd : fderiv 𝕜 f u ∘L .inr 𝕜 E₁ E₂ =
      ContinuousLinearMap.id 𝕜 E₂ - fderiv 𝕜 Φ u ∘L .inr 𝕜 E₁ E₂ := by
    have hdiff : DifferentiableAt 𝕜 Φ u := hΦ.differentiableAt hn
    rw [hf_def, fderiv_fun_sub differentiableAt_snd hdiff, fderiv_snd,
      ContinuousLinearMap.sub_comp, ContinuousLinearMap.snd_comp_inr]
  rw [← hd] at hinv
  refine ⟨hf.implicitFunction hn hinv, hf.implicitFunction_apply_self hn hinv,
    hf.contDiffAt_implicitFunction hn hinv, ?_⟩
  filter_upwards [hf.eventually_apply_eq_iff_implicitFunction hn hinv] with v hv
  rw [← hv]
  simp only [hf_def, hu, sub_self, sub_eq_zero, eq_comm]

/-- **Smooth continuation of the fixed point of a contraction.** Let `Φ : E₁ × E₂ → E₂` be `C^n`
at `u`, `n ≠ 0`, with `Φ u = u.2`, and let the partial derivative `∂₂Φ(u)` have norm less than
one. Then there is a map `ψ`, of class `C^n` at `u.1`, with `ψ u.1 = u.2`, such that near `u` the
fixed points of the maps `Φ (x, ·)` are exactly the points `(x, ψ x)`. -/
theorem exists_contDiffAt_and_eventually_apply_eq_iff_of_norm_lt_one (hΦ : ContDiffAt 𝕜 n Φ u)
    (hn : n ≠ 0) (hu : Φ u = u.2) (hnorm : ‖fderiv 𝕜 Φ u ∘L .inr 𝕜 E₁ E₂‖ < 1) :
    ∃ ψ : E₁ → E₂, ψ u.1 = u.2 ∧ ContDiffAt 𝕜 n ψ u.1 ∧
      ∀ᶠ v in 𝓝 u, Φ v = v.2 ↔ ψ v.1 = v.2 := by
  refine hΦ.exists_contDiffAt_and_eventually_apply_eq_iff hn hu ?_
  -- `1 - A` is a unit of the Banach algebra of operators when `‖A‖ < 1`.
  set w := Units.oneSub (fderiv 𝕜 Φ u ∘L .inr 𝕜 E₁ E₂) hnorm
  have hw : (w : E₂ →L[𝕜] E₂) = ContinuousLinearMap.id 𝕜 E₂ - fderiv 𝕜 Φ u ∘L .inr 𝕜 E₁ E₂ := by
    rw [Units.val_oneSub, ContinuousLinearMap.one_def]
  rw [← hw]
  exact .of_inverse (g := ↑w⁻¹) w.mul_inv w.inv_mul

variable {x₀ : E₁} {y₀ : E₂} {S : E₁ → E₂}

/-- **Smooth dependence of a fixed point on a parameter.** Let `Φ : E₁ × E₂ → E₂` be `C^n`,
`n ≠ 0`, at `(x₀, y₀)`, where `y₀` is a fixed point of `Φ (x₀, ·)` at which the partial
derivative of `Φ` in the second variable has norm less than `1`. If `S x` is the only fixed point
of `Φ (x, ·)` near `y₀`, for `x` near `x₀`, then `S` is `C^n` at `x₀`. -/
theorem contDiffAt_of_isFixedPt_of_norm_lt_one (hΦ : ContDiffAt 𝕜 n Φ (x₀, y₀)) (hn : n ≠ 0)
    (hy₀ : Function.IsFixedPt (fun y ↦ Φ (x₀, y)) y₀)
    (hlt : ‖fderiv 𝕜 Φ (x₀, y₀) ∘L .inr 𝕜 E₁ E₂‖ < 1)
    (hS : ∀ᶠ v in 𝓝 (x₀, y₀), Function.IsFixedPt (fun y ↦ Φ (v.1, y)) v.2 → S v.1 = v.2) :
    ContDiffAt 𝕜 n S x₀ := by
  obtain ⟨ψ, hψ₀, hψ, hψeq⟩ :=
    hΦ.exists_contDiffAt_and_eventually_apply_eq_iff_of_norm_lt_one hn hy₀ hlt
  -- Near `x₀` the continuation takes values near `y₀`, where `S` picks the fixed point.
  have hψt : Filter.Tendsto (fun x ↦ (x, ψ x)) (𝓝 x₀) (𝓝 (x₀, y₀)) := by
    simpa [hψ₀] using (continuousAt_id.prodMk (hψ.continuousAt (n := n))).tendsto
  refine hψ.congr_of_eventuallyEq ?_
  filter_upwards [hψt.eventually (hψeq.and hS)] with x hx
  exact hx.2 (hx.1.2 rfl)

/-- **Smooth dependence of the fixed point of a contraction on a parameter.** Let
`Φ : E₁ × E₂ → E₂` be `C^n`, `n ≠ 0`, at `(x₀, y₀)`, where `y₀` is a fixed point of `Φ (x₀, ·)`
and `‖Φ (x₀, y) - y₀‖ ≤ K ‖y - y₀‖` for `y` near `y₀`, with `K < 1`. If `S x` is the only fixed
point of `Φ (x, ·)` near `y₀`, for `x` near `x₀`, then `S` is `C^n` at `x₀`. -/
theorem contDiffAt_of_isFixedPt_of_norm_sub_le (hΦ : ContDiffAt 𝕜 n Φ (x₀, y₀)) (hn : n ≠ 0)
    (hy₀ : Function.IsFixedPt (fun y ↦ Φ (x₀, y)) y₀) {K : ℝ} (hK : K < 1)
    (hK' : ∀ᶠ y in 𝓝 y₀, ‖Φ (x₀, y) - Φ (x₀, y₀)‖ ≤ K * ‖y - y₀‖)
    (hS : ∀ᶠ v in 𝓝 (x₀, y₀), Function.IsFixedPt (fun y ↦ Φ (v.1, y)) v.2 → S v.1 = v.2) :
    ContDiffAt 𝕜 n S x₀ := by
  -- The partial derivative of a map contracting towards `y₀` has norm at most `K`.
  have hd : HasFDerivAt (fun y ↦ Φ (x₀, y)) (fderiv 𝕜 Φ (x₀, y₀) ∘L .inr 𝕜 E₁ E₂) y₀ :=
    (hΦ.differentiableAt hn).hasFDerivAt.comp y₀ (hasFDerivAt_prodMk_right x₀ y₀)
  have hK'' : ∀ᶠ y in 𝓝 y₀, ‖Φ (x₀, y) - Φ (x₀, y₀)‖ ≤ max K 0 * ‖y - y₀‖ :=
    hK'.mono fun y hy ↦ hy.trans (by gcongr; exact le_max_left K 0)
  exact hΦ.contDiffAt_of_isFixedPt_of_norm_lt_one hn hy₀
    ((hd.le_of_lip' (le_max_right K 0) hK'').trans_lt (max_lt hK one_pos)) hS

/-- **Near a nondegenerate fixed point, a continuous branch of fixed points is the only one.** Let
`Φ : E₁ × E₂ → E₂` be `C^n` at `(x₀, y₀)`, `n ≠ 0`, with `1 - ∂₂Φ(x₀, y₀)` invertible, and let `p`
be continuous at `x₀`, with `p x₀ = y₀` and `Φ (x, p x) = p x` for `x` near `x₀`. Then near
`(x₀, y₀)` the only fixed point of `Φ (x, ·)` is `p x`. -/
theorem eventually_eq_of_apply_eq_of_continuousAt (hΦ : ContDiffAt 𝕜 n Φ (x₀, y₀)) (hn : n ≠ 0)
    (hinv : (ContinuousLinearMap.id 𝕜 E₂ - fderiv 𝕜 Φ (x₀, y₀) ∘L .inr 𝕜 E₁ E₂).IsInvertible)
    {p : E₁ → E₂} (hp : ContinuousAt p x₀) (hpx₀ : p x₀ = y₀)
    (hfix : ∀ᶠ x in 𝓝 x₀, Φ (x, p x) = p x) :
    ∀ᶠ v in 𝓝 (x₀, y₀), Φ v = v.2 → v.2 = p v.1 := by
  have hy₀ : Φ (x₀, y₀) = y₀ := by
    rw [← hpx₀]
    exact hfix.self_of_nhds
  -- The fixed points near `(x₀, y₀)` are the graph of a continuation `ψ`, which is `p` near `x₀`.
  obtain ⟨ψ, -, -, hψ⟩ := hΦ.exists_contDiffAt_and_eventually_apply_eq_iff hn hy₀ hinv
  have hψp : ∀ᶠ x in 𝓝 x₀, ψ x = p x := by
    have hpath : Filter.Tendsto (fun x ↦ (x, p x)) (𝓝 x₀) (𝓝 (x₀, y₀)) := by
      simpa [hpx₀] using (continuousAt_id.prodMk hp).tendsto
    filter_upwards [hpath.eventually hψ, hfix] with x h hx
    exact h.1 hx
  filter_upwards [hψ, (continuousAt_fst (p := (x₀, y₀))).tendsto.eventually hψp] with v h hv hfv
  rw [← hv]
  exact (h.1 hfv).symm

end ContDiffAt
