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
import TauCeti.Analysis.Calculus.FrechetSubdifferential.ContDiff
import TauCeti.Analysis.Real.Sqrt
import TauCeti.Topology.Order.LocalExtr

/-!
# Stability of local-maximum contacts under perturbation

On a finite-dimensional real normed space `V`, every point `x` admits a strict real-analytic
penalty `Q : V → ℝ`, namely `‖toEuclidean · - toEuclidean x‖²`: it is nonnegative, vanishes at `x`,
and satisfies `comap Q (𝓝 0) ≤ 𝓝 x`, so `Q (y n) → 0` forces `y n → x`.

If `φ` is differentiable at `x` and touches `u` from above at `x`, it can first be replaced by a
global `C¹` contact `φ₁` with the same derivative at `x` via the Fréchet superdifferential
characterization. Adding `Q` yields a global `C¹` test function `ψ = φ₁ + Q` with the same
derivative at `x` that touches `u` strictly. If functions `wₙ`, eventually upper semicontinuous on
a neighbourhood `Ω` of `x`, approximate `u` from above near `x`, then maximum points `yₙ` of
`wₙ - ψ` on a small closed ball around `x` satisfy `yₙ → x` and `wₙ(yₙ) → u(x)`, so eventually
along `l`, `yₙ ∈ Ω` and `ψ` touches `wₙ` from above at `yₙ`.

## Main statements

* `TauCeti.exists_strict_penalty`: existence of a strict real-analytic penalty at `x`.
* `IsLocalMax.exists_perturbed_isLocalMax`: stability of a local-maximum contact of a
  differentiable test function with `u` under approximations `wₙ` of `u` from above.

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
`y n → x`. It is `‖toEuclidean · - toEuclidean x‖²`, since the norm of `V` itself need not be
differentiable. -/
theorem TauCeti.exists_strict_penalty (x : V) :
    ∃ Q : V → ℝ, ContDiff ℝ ω Q ∧ Q x = 0 ∧ (∀ y, 0 ≤ Q y) ∧ comap Q (𝓝 0) ≤ 𝓝 x := by
  let e := toEuclidean (E := V)
  refine ⟨fun y ↦ ‖e y - e x‖ ^ 2, (e.contDiff.sub contDiff_const).norm_sq ℝ, by simp,
    fun y ↦ by positivity, ?_⟩
  rw [← tendsto_id', e.toHomeomorph.isInducing.tendsto_nhds_iff,
    tendsto_iff_norm_sub_tendsto_zero, ← Real.tendsto_sq_nhds_zero_iff]
  exact tendsto_comap

variable {ι : Type*} {l : Filter ι} {Ω : Set V}

/-- **Perturbed contacts.** Let `φ` be differentiable at `x` and touch `u` from above at `x`
(`u - φ` has a local maximum at `x`), let `Ω` be a neighbourhood of `x`, and suppose that
eventually along `l`, `wₙ` is upper semicontinuous on `Ω`. If the `wₙ` approximate `u` from above
near `x` in the sense that on some neighbourhood `U` of `x`, for every `ε > 0`, eventually
`wₙ y < u y + ε` for all `y ∈ U`, and for points `zₙ → x`, for every `ε > 0`, eventually
`u x - ε < wₙ (zₙ)`, then there exist a function `ψ` of class `C¹` on `V` with `Dψ(x) = Dφ(x)`
and points `yₙ` with `yₙ → x` and `wₙ(yₙ) → u(x)` such that eventually along `l`, `yₙ ∈ Ω` and
`ψ` touches `wₙ` from above at `yₙ` (`wₙ - ψ` has a local maximum at `yₙ`).

Locally uniform limits use `zₙ = x`; suprema of families use approximate maximizers `zₙ`. -/
theorem IsLocalMax.exists_perturbed_isLocalMax {u φ : V → ℝ} {x : V}
    (hmax : IsLocalMax (fun y ↦ u y - φ y) x) (hΩ : Ω ∈ 𝓝 x) (hφ : DifferentiableAt ℝ φ x)
    {w : ι → V → ℝ} (hw : ∀ᶠ n in l, UpperSemicontinuousOn (w n) Ω)
    (hupper : ∃ U ∈ 𝓝 x, ∀ ε > 0, ∀ᶠ n in l, ∀ y ∈ U, w n y < u y + ε) {z : ι → V}
    (hz : Tendsto z l (𝓝 x)) (hlower : ∀ ε > 0, ∀ᶠ n in l, u x - ε < w n (z n)) :
    ∃ ψ : V → ℝ, ContDiff ℝ 1 ψ ∧ fderiv ℝ ψ x = fderiv ℝ φ x ∧ ∃ y : ι → V,
      Tendsto y l (𝓝 x) ∧ Tendsto (fun n ↦ w n (y n)) l (𝓝 (u x)) ∧
        ∀ᶠ n in l, y n ∈ Ω ∧ IsLocalMax (fun z ↦ w n z - ψ z) (y n) := by
  obtain ⟨φ₁, hφ₁, hφ₁', hφ₁u, hlt⟩ :=
    TauCeti.mem_frechetSuperdifferential_iff_exists_contDiff.1
      (hmax.mem_frechetSuperdifferential hφ.hasFDerivAt)
  obtain ⟨Q, hQ, hQx, hQ₀, hQy⟩ := TauCeti.exists_strict_penalty x
  have hQ₁ : ContDiff ℝ 1 Q := hQ.of_le le_top
  let ψ : V → ℝ := fun y ↦ φ₁ y + Q y
  have hψ : ContDiff ℝ 1 ψ := hφ₁.add hQ₁
  have hψφ : fderiv ℝ ψ x = fderiv ℝ φ x := by
    rw [fderiv_fun_add (hφ₁.differentiable_one x) (hQ₁.differentiable_one x),
      IsLocalMin.fderiv_eq_zero (f := Q) (.of_forall fun y ↦ hQx ▸ hQ₀ y), add_zero, hφ₁']
  refine ⟨ψ, hψ, hψφ, ?_⟩
  obtain ⟨U, hU, hwU⟩ := hupper
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp <|
    Eventually.and hΩ <| Eventually.and hU <| TauCeti.isLocalMax_sub_of_eventually_lt hφ₁u hlt
  obtain ⟨y, hymax⟩ := Filter.skolem.mp <| hw.mono fun n hwn ↦ by
    have husc : UpperSemicontinuousOn (fun y ↦ w n y - ψ y) (closedBall x r) := by
      simp only [sub_eq_add_neg]
      exact (hwn.mono fun y hy ↦ (hball hy).1).add
        hψ.continuous.continuousOn.neg.upperSemicontinuousOn
    exact husc.exists_isMaxOn ⟨x, mem_closedBall_self hr.le⟩ (isCompact_closedBall x r)
  have hest {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n in l, Q (y n) < 3 * δ ∧
      u x - 2 * δ + (ψ (y n) - ψ x) < w n (y n) ∧ w n (y n) < u x + (φ₁ (y n) - φ₁ x) + δ := by
    filter_upwards [hymax, hwU δ hδ, hlower δ hδ, hz.eventually (closedBall_mem_nhds x hr),
      Metric.tendsto_nhds.1 ((hψ.continuous.tendsto x).comp hz) δ hδ] with
      n ⟨hyK, hmaxy⟩ hn hzn hzK hψn
    have hcon : w n (z n) - ψ (z n) ≤ w n (y n) - ψ (y n) := hmaxy hzK
    rw [Function.comp_apply, Real.dist_eq, abs_lt] at hψn
    simp only [ψ, hQx, add_zero] at hcon ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith [hψn.1, hψn.2, hn (y n) (hball hyK).2.1, (hball hyK).2.2]
  have hy : Tendsto y l (𝓝 x) := (tendsto_comap_iff.2 <| Metric.tendsto_nhds.2 fun ε hε ↦ by
    filter_upwards [hest (by positivity : 0 < ε / 3)] with n hn
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hQ₀ _)]
    linarith [hn.1]).mono_right hQy
  refine ⟨y, hy, ?_, ?_⟩
  · have hψy := ((hψ.continuous.tendsto x).comp hy).sub_const (ψ x)
    have hφy := ((hφ₁.continuous.tendsto x).comp hy).sub_const (φ₁ x)
    simp only [sub_self] at hψy hφy
    refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    filter_upwards [hest (by positivity : 0 < ε / 3),
      Metric.tendsto_nhds.1 hψy (ε / 3) (by positivity),
      Metric.tendsto_nhds.1 hφy (ε / 3) (by positivity)] with n hn hψn hφn
    simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_lt] at hψn hφn ⊢
    constructor <;> linarith [hn.2.1, hn.2.2]
  · filter_upwards [hymax, hy.eventually (ball_mem_nhds x hr)] with n ⟨_, hmaxy⟩ hn
    exact ⟨(hball (ball_subset_closedBall hn)).1,
      hmaxy.isLocalMax (closedBall_mem_nhds_of_mem hn)⟩
