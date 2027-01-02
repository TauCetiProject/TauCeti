/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Normed.Operator.Holder

/-!
# Difference quotients

For a function `f` from a real normed space to a real normed space, a point `x` and a direction
`v`, the difference quotients `(n + 1) • (f (x + v / (n + 1)) - f x)`, `n : ℕ`, sample the
directional derivative of `f` at `x` along the sequence of steps `1 / (n + 1)`. Being a countable
family, they keep measurability in parameters: a limit of them is measurable where a derivative need
not obviously be.

At a point of differentiability they converge to `Df(x) v`: this is Mathlib's
`HasFDerivAt.lim_real` composed with `n ↦ n + 1`.

Inequalities between functions that vanish at `x` pass to their derivatives at `x` through the
one-sided quotients `t⁻¹ • (f (x + t • v) - f x)`, `t ↓ 0`. This file records the quadratic case of
a pairing: `κ ‖G y‖² ≤ G y (U y)` near a common zero of `G` and `U`. The same quotients carry
Hölder bounds: if the differences `f (· + h) - f` are `α`-Hölder with constant proportional to
`‖h‖`, then the derivative is `α`-Hölder where it exists.

For a function of a scalar and a vector variable that is strictly differentiable at a point, the
difference quotients in the scalar variable converge to the partial derivative jointly in both
variables, that is, also when the vector variable moves.

## Main results

* `HasStrictFDerivAt.tendsto_inv_smul_sub_slice_left`: the joint convergence of difference quotients
  in a scalar first variable to the partial derivative.
* `LipschitzOnWith.norm_le_of_tendsto_natCast_add_one_smul_sub`: a limit of the difference
  quotients along `v` of a function `L`-Lipschitz near `x` has norm at most `L ‖v‖`.
* `HasFDerivAt.mul_norm_sq_apply_le_apply_apply`: an inequality `κ ‖G y‖² ≤ G y (U y)` near a common
  zero of `G` and `U` holds for their derivatives there.
* `TauCeti.holderOnWith_fderiv_of_norm_diffQuot_sub_le`: uniform Hölder bounds on the difference
  quotients pass to the derivative, at the points where it exists.
-/

public section

open Filter
open scoped Asymptotics NNReal Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {x : E}

/-- **Joint convergence of difference quotients.** If `f` is strictly differentiable at `(r₀, y₀)`,
then `(r - r₀)⁻¹ • (f (r, y) - f (r₀, y))` tends to the partial derivative of `f` in the first
variable at `(r₀, y₀)` as `(r, y) → (r₀, y₀)` with `r ≠ r₀`. -/
theorem HasStrictFDerivAt.tendsto_inv_smul_sub_slice_left {𝕜 F G : Type*}
    [NontriviallyNormedField 𝕜] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
    [NormedSpace 𝕜 G] {f : 𝕜 × F → G}
    {f' : 𝕜 × F →L[𝕜] G} {r₀ : 𝕜} {y₀ : F} (hf : HasStrictFDerivAt f f' (r₀, y₀)) :
    Tendsto (fun p : 𝕜 × F ↦ (p.1 - r₀)⁻¹ • (f p - f (r₀, p.2)))
      (𝓝[{p | p.1 ≠ r₀}] (r₀, y₀)) (𝓝 (f' (1, 0))) := by
  have hT : Tendsto (fun p : 𝕜 × F ↦ (p, (r₀, p.2))) (𝓝 (r₀, y₀))
      (𝓝 ((r₀, y₀), (r₀, y₀))) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have ho : (fun p : 𝕜 × F ↦ f p - f (r₀, p.2) - (p.1 - r₀) • f' (1, 0)) =o[𝓝 (r₀, y₀)]
      fun p ↦ p.1 - r₀ := by
    have hsub (p : 𝕜 × F) : p - (r₀, p.2) = (p.1 - r₀) • ((1 : 𝕜), (0 : F)) := by ext <;> simp
    refine ((hf.isLittleO.comp_tendsto hT).congr_left fun p ↦ ?_).trans_le fun p ↦ ?_
    · simp only [Function.comp_apply, hsub, map_smul]
    · simp only [Function.comp_apply, hsub, norm_smul]
      simp [Prod.norm_def]
  have h := (ho.tendsto_inv_smul_nhds_zero.mono_left
    (nhdsWithin_le_nhds (s := {p | p.1 ≠ r₀}))).add_const (f' (1, 0))
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [smul_sub, inv_smul_smul₀ (sub_ne_zero.2 hp), sub_add_cancel]

/-- A limit of the difference quotients `(n + 1) • (f (x + v / (n + 1)) - f x)` along a vector
`v`, of a function `f` that is `L`-Lipschitz on a neighbourhood `s` of `x`, has norm at most
`L ‖v‖`. -/
theorem LipschitzOnWith.norm_le_of_tendsto_natCast_add_one_smul_sub {L : ℝ≥0} {s : Set E}
    (hf : LipschitzOnWith L f s) (hs : s ∈ 𝓝 x) {v : E} {c : F}
    (hc : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) • (f (x + ((n : ℝ) + 1)⁻¹ • v) - f x)) atTop
      (𝓝 c)) :
    ‖c‖ ≤ L * ‖v‖ := by
  have hshift : Tendsto (fun n : ℕ ↦ x + ((n : ℝ) + 1)⁻¹ • v) atTop (𝓝 x) := by
    simpa using tendsto_const_nhds.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const v)
  refine le_of_tendsto hc.norm ((hshift.eventually_mem hs).mono fun n hn ↦ ?_)
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hd : ‖f (x + ((n : ℝ) + 1)⁻¹ • v) - f x‖ ≤ L * (((n : ℝ) + 1)⁻¹ * ‖v‖) := by
    simpa [dist_eq_norm, norm_smul, abs_of_pos hn1] using
      hf.dist_le_mul _ hn x (mem_of_mem_nhds hs)
  rw [norm_smul, Real.norm_of_nonneg hn1.le]
  calc ((n : ℝ) + 1) * ‖f (x + ((n : ℝ) + 1)⁻¹ • v) - f x‖
      ≤ ((n : ℝ) + 1) * (L * (((n : ℝ) + 1)⁻¹ * ‖v‖)) := by gcongr
    _ = L * ‖v‖ := by field_simp

/-- Let `G : E → F →L[ℝ] ℝ` and `U : E → F` vanish at `x`, with derivatives `B` and `A` there. An
inequality `κ ‖G y‖² ≤ G y (U y)` near `x` passes to the derivatives: `κ ‖B v‖² ≤ B v (A v)`. For
instance, `G` is the derivative of a function with a critical point at `x`, and `B` its Hessian. -/
theorem HasFDerivAt.mul_norm_sq_apply_le_apply_apply {G : E → F →L[ℝ] ℝ} {U : E → F}
    {B : E →L[ℝ] F →L[ℝ] ℝ} {A : E →L[ℝ] F} (hG : HasFDerivAt G B x) (hU : HasFDerivAt U A x)
    (hG0 : G x = 0) (hU0 : U x = 0) {κ : ℝ} (h : ∀ᶠ y in 𝓝 x, κ * ‖G y‖ ^ 2 ≤ G y (U y)) (v : E) :
    κ * ‖B v‖ ^ 2 ≤ B v (A v) := by
  have hGv := (hG.hasLineDerivAt v).tendsto_slope_zero_right
  have hUv := (hU.hasLineDerivAt v).tendsto_slope_zero_right
  simp only [hG0, hU0, sub_zero] at hGv hUv
  have hline : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
    tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  refine le_of_tendsto_of_tendsto ((hGv.norm.pow 2).const_mul κ)
    ((isBoundedBilinearMap_apply.continuous.tendsto (B v, A v)).comp (hGv.prodMk_nhds hUv)) ?_
  filter_upwards [hline.eventually h, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  have := mul_le_mul_of_nonneg_left ht (sq_nonneg t⁻¹)
  simp only [Function.comp_apply, norm_smul, map_smul, smul_apply, smul_eq_mul, norm_inv,
    Real.norm_of_nonneg ht0.le]
  linarith

/-- **Uniform Hölder bounds on difference quotients pass to the derivative.** If for every step `h`
with `‖h‖ < r` the difference `f (· + h) - f` is `α`-Hölder on `U` with constant `H ‖h‖`, then the
derivative of `f` is `α`-Hölder with constant `H` on the set of points of `U` where `f` is
differentiable. -/
theorem TauCeti.holderOnWith_fderiv_of_norm_diffQuot_sub_le {U : Set E} {r : ℝ} {H α : ℝ≥0}
    (hr : 0 < r)
    (h : ∀ h : E, ‖h‖ < r → ∀ z ∈ U, ∀ w ∈ U,
      ‖(f (z + h) - f z) - (f (w + h) - f w)‖ ≤ H * ‖h‖ * ‖z - w‖ ^ (α : ℝ)) :
    HolderOnWith H α (fderiv ℝ f) {z | z ∈ U ∧ DifferentiableAt ℝ f z} := by
  refine .of_dist_clm_apply_le fun z hz w hw v ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hlim {y : E} (hy : DifferentiableAt ℝ f y) :
      Tendsto (fun t : ℝ ↦ t⁻¹ • (f (y + t • v) - f y)) (𝓝[>] 0) (𝓝 (fderiv ℝ f y v)) :=
    (hy.hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero_right
  refine le_of_tendsto ((hlim hz.2).sub (hlim hw.2)).norm ?_
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖t • v‖ < r :=
    nhdsWithin_le_nhds <| ((continuous_id.smul continuous_const).norm.tendsto _).eventually_lt_const
      (by simpa)
  filter_upwards [hsmall, self_mem_nhdsWithin] with t ht (ht0 : 0 < t)
  rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, inv_mul_le_iff₀ ht0]
  refine (h _ ht z hz.1 w hw.1).trans_eq ?_
  rw [norm_smul, Real.norm_of_nonneg ht0.le]
  ring
