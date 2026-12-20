/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.Order.LocalExtr
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Stability of local-maximum contacts under perturbation

On a finite-dimensional real normed space `V`, every point `x` admits a strict real-analytic
penalty `Q : V → ℝ`, namely `‖toEuclidean (· - x)‖²`: it is nonnegative, vanishes at `x`, and
satisfies `comap Q (𝓝 0) ≤ 𝓝 x`, so `Q (y n) → 0` forces `y n → x`.

Adding `Q` to a `C¹` test function `φ` that touches `u` from above at `x` yields a `C¹` test
function `ψ = φ + Q` with the same derivative at `x` that touches `u` strictly. If functions
`wₙ`, eventually upper semicontinuous on a neighbourhood `Ω` of `x`, approximate `u` from above
near `x`, then maximum points `yₙ` of `wₙ - ψ` on a small closed ball around `x` satisfy `yₙ → x`
and `wₙ(yₙ) → u(x)`, so eventually along `l`, `yₙ ∈ Ω` and `ψ` touches `wₙ` from above at `yₙ`.

## Main statements

* `TauCeti.exists_strict_penalty`: existence of a strict real-analytic penalty at `x`.
* `IsLocalMax.exists_perturbed_isLocalMax`: stability of a local-maximum contact of a `C¹` test
  function with `u` under approximations `wₙ` of `u` from above.

## Provenance

The perturbed contact argument is adapted from
`PDE.Analysis.le_zero_of_tendstoLocallyUniformlyOn_upper_contacts` of PDEAtlas
(https://github.com/lean-dojo/PDEAtlas), commit `3109340`,
`PDE/Analysis/Calculus/ContactStability.lean`, Apache-2.0, generalized to varying approximations
with convergence of the values `wₙ(yₙ) → u(x)` at the perturbed contacts.
-/

public section

open Filter Set Metric
open scoped Topology ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- A strict real-analytic (`C^ω`, hence `C^∞` and `C¹`) penalty at `x`: a nonnegative function
vanishing at `x` whose pullback of `𝓝 0` is contained in `𝓝 x`, so `Q (y n) → 0` forces
`y n → x`. It is `‖toEuclidean (· - x)‖²`, since the norm of `V` itself need not be
differentiable. -/
theorem TauCeti.exists_strict_penalty (x : V) :
    ∃ Q : V → ℝ, ContDiff ℝ ω Q ∧ Q x = 0 ∧ (∀ y, 0 ≤ Q y) ∧ comap Q (𝓝 0) ≤ 𝓝 x := by
  let e := toEuclidean (E := V)
  refine ⟨fun y ↦ ‖e (y - x)‖ ^ 2,
    (e.contDiff.comp (contDiff_id.sub contDiff_const)).norm_sq ℝ, by simp,
    fun y ↦ by positivity, ?_⟩
  have h₀ : Tendsto (fun y ↦ e (y - x)) (comap (fun y ↦ ‖e (y - x)‖ ^ 2) (𝓝 0)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hq : Tendsto (fun y ↦ ‖e (y - x)‖ ^ 2) (comap (fun y ↦ ‖e (y - x)‖ ^ 2) (𝓝 0)) (𝓝 0) :=
      tendsto_comap
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hq.sqrt
  have h₁ : Tendsto (fun y ↦ e.symm (e (y - x)) + x)
      (comap (fun y ↦ ‖e (y - x)‖ ^ 2) (𝓝 0)) (𝓝 (e.symm 0 + x)) :=
    ((e.symm.continuous.tendsto 0).comp h₀).add_const x
  simpa only [Tendsto, ContinuousLinearEquiv.symm_apply_apply, sub_add_cancel, map_zero,
    zero_add, Filter.map_id'] using h₁

variable {ι : Type*} {l : Filter ι} {Ω : Set V}

/-- **Perturbed contacts.** Let `φ` be `C¹` at `x` and touch `u` from above at `x`
(`u - φ` has a local maximum at `x`), let `Ω` be a neighbourhood of `x`, and suppose that
eventually along `l`, `wₙ` is upper semicontinuous on `Ω`. If the `wₙ` approximate `u` from above
near `x` in the sense that on some neighbourhood `U` of `x`, for every `ε > 0`, eventually
`wₙ y < u y + ε` for all `y ∈ U`, and for points `zₙ → x`, for every `ε > 0`, eventually
`u x - ε < wₙ (zₙ)`, then there exist a function `ψ` of class `C¹` at `x` with `Dψ(x) = Dφ(x)`
and points `yₙ` with `yₙ → x` and `wₙ(yₙ) → u(x)` such that eventually along `l`, `yₙ ∈ Ω` and
`ψ` touches `wₙ` from above at `yₙ` (`wₙ - ψ` has a local maximum at `yₙ`).

Locally uniform limits use `zₙ = x`; suprema of families use approximate maximizers `zₙ`. -/
theorem IsLocalMax.exists_perturbed_isLocalMax {u φ : V → ℝ} {x : V}
    (hmax : IsLocalMax (fun y ↦ u y - φ y) x) (hΩ : Ω ∈ 𝓝 x) (hφ : ContDiffAt ℝ 1 φ x)
    {w : ι → V → ℝ} (hw : ∀ᶠ n in l, UpperSemicontinuousOn (w n) Ω)
    (hupper : ∃ U ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ U, w n y < u y + ε) {z : ι → V}
    (hz : Tendsto z l (𝓝 x)) (hlower : ∀ ε > 0, ∀ᶠ n in l, u x - ε < w n (z n)) :
    ∃ ψ : V → ℝ, ContDiffAt ℝ 1 ψ x ∧ fderiv ℝ ψ x = fderiv ℝ φ x ∧ ∃ y : ι → V,
      Tendsto y l (𝓝 x) ∧ Tendsto (fun n ↦ w n (y n)) l (𝓝 (u x)) ∧
        ∀ᶠ n in l, y n ∈ Ω ∧ IsLocalMax (fun z ↦ w n z - ψ z) (y n) := by
  obtain ⟨Q, hQ, hQx, hQ₀, hQy⟩ := TauCeti.exists_strict_penalty x
  have hQ₁ : ContDiff ℝ 1 Q := hQ.of_le le_top
  let ψ : V → ℝ := fun y ↦ φ y + Q y
  have hψ : ContDiffAt ℝ 1 ψ x := hφ.add hQ₁.contDiffAt
  have hψφ : fderiv ℝ ψ x = fderiv ℝ φ x := by
    rw [fderiv_fun_add hφ.differentiableAt_one (hQ₁.differentiable_one x),
      IsLocalMin.fderiv_eq_zero (f := Q) (.of_forall fun y ↦ hQx ▸ hQ₀ y), add_zero]
  refine ⟨ψ, hψ, hψφ, ?_⟩
  obtain ⟨U, hU, hwU⟩ := hupper
  have hnear : ∀ᶠ y in 𝓝 x, y ∈ Ω ∧ y ∈ U ∧ u y - φ y ≤ u x - φ x ∧ ContDiffAt ℝ 1 ψ y :=
    Eventually.and hΩ <| Eventually.and hU <| hmax.and <| hψ.eventually (by simp)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnear
  have hψK : ContinuousOn ψ (closedBall x r) :=
    fun y hy ↦ (hball hy).2.2.2.continuousAt.continuousWithinAt
  have hex (n : ι) : ∃ y ∈ closedBall x r,
      UpperSemicontinuousOn (w n) Ω → IsMaxOn (fun z ↦ w n z - ψ z) (closedBall x r) y := by
    by_cases hwn : UpperSemicontinuousOn (w n) Ω
    · have husc : UpperSemicontinuousOn (fun y ↦ w n y - ψ y) (closedBall x r) := by
        simp only [sub_eq_add_neg]
        exact (hwn.mono fun y hy ↦ (hball hy).1).add hψK.neg.upperSemicontinuousOn
      exact (husc.exists_isMaxOn ⟨x, mem_closedBall_self hr.le⟩ (isCompact_closedBall x r)).imp
        fun _ ⟨hyK, hmax⟩ ↦ ⟨hyK, fun _ ↦ hmax⟩
    · exact ⟨x, mem_closedBall_self hr.le, fun h ↦ absurd h hwn⟩
  choose y hyK hymax using hex
  have hest {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, Q (y n) < 3 * δ ∧
      u x - 2 * δ + (ψ (y n) - ψ x) < w n (y n) ∧ w n (y n) < u x + (φ (y n) - φ x) + δ := by
    filter_upwards [hw, hwU δ hδ, hlower δ hδ, hz.eventually (closedBall_mem_nhds x hr),
      Metric.tendsto_nhds.1 (hψ.continuousAt.tendsto.comp hz) δ hδ] with n hwn hn hzn hzK hψn
    have hcon : w n (z n) - ψ (z n) ≤ w n (y n) - ψ (y n) := hymax n hwn hzK
    rw [Function.comp_apply, Real.dist_eq, abs_lt] at hψn
    simp only [ψ, hQx, add_zero] at hcon ⊢
    refine ⟨?_, ?_, ?_⟩ <;>
      linarith [hψn.1, hψn.2, hn (y n) (hball (hyK n)).2.1, (hball (hyK n)).2.2.1]
  have hy : Tendsto y l (𝓝 x) := (tendsto_comap_iff.2 <| Metric.tendsto_nhds.2 fun ε hε ↦ by
    filter_upwards [hest (by positivity : 0 < ε / 3)] with n hn
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hQ₀ _)]
    linarith [hn.1]).mono_right hQy
  refine ⟨y, hy, ?_, ?_⟩
  · have hψy := (hψ.continuousAt.tendsto.comp hy).sub_const (ψ x)
    have hφy := (hφ.continuousAt.tendsto.comp hy).sub_const (φ x)
    simp only [sub_self] at hψy hφy
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hest (by positivity : 0 < ε / 3),
      Metric.tendsto_nhds.1 hψy (ε / 3) (by positivity),
      Metric.tendsto_nhds.1 hφy (ε / 3) (by positivity)] with n hn hψn hφn
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_lt] at hψn hφn ⊢
    constructor <;> linarith [hn.2.1, hn.2.2]
  · filter_upwards [hw, hy.eventually (ball_mem_nhds x hr)] with n hwn hn
    exact ⟨(hball (ball_subset_closedBall hn)).1,
      (hymax n hwn).isLocalMax (closedBall_mem_nhds_of_mem hn)⟩
