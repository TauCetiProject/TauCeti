/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Difference quotients

For a function `f` from a real normed space to a real normed space, a point `x` and a direction
`v`, the difference quotients `(n + 1) • (f (x + v / (n + 1)) - f x)`, `n : ℕ`, sample the
directional derivative of `f` at `x` along the sequence of steps `1 / (n + 1)`. Being a countable
family, they keep measurability in parameters: a limit of them is measurable where a derivative need
not obviously be.

At a point of differentiability they converge to `Df(x) v`: this is Mathlib's
`HasFDerivAt.lim_real` composed with `n ↦ n + 1`. On a finite-dimensional space, over any complete
nontrivially normed field, the difference quotients along the vectors of a basis thus determine
operators which converge to `Df(x)`, for functions between topological vector spaces.

Inequalities between functions that vanish at `x` pass to their derivatives at `x` through the
one-sided quotients `t⁻¹ • (f (x + t • v) - f x)`, `t ↓ 0`. This file records the quadratic case of
a pairing: `κ ‖G y‖² ≤ G y (U y)` near a common zero of `G` and `U`.

## Main results

* `HasFDerivAt.tendsto_sum_coord_smulRight_smul_sub`: the derivative at a point is the limit of the
  operators built from the difference quotients along the vectors of a basis.
* `LipschitzOnWith.norm_le_of_tendsto_natCast_add_one_smul_sub`: a limit of the difference
  quotients along `v` of a function `L`-Lipschitz near `x` has norm at most `L ‖v‖`.
* `HasFDerivAt.mul_norm_sq_apply_le_apply_apply`: an inequality `κ ‖G y‖² ≤ G y (U y)` near a common
  zero of `G` and `U` holds for their derivatives there.
-/

public section

open Filter
open scoped NNReal Topology

/-- The derivative of `f` at `x` is the limit, in the topology of bounded convergence (that of the
operator norm, for normed spaces), of the operators whose values on the vectors `b i` of a basis are
the difference quotients `c n • (f (x + (c n)⁻¹ • b i) - f x)`, for scalars `c n` with
`‖c n‖ → ∞`. -/
theorem HasFDerivAt.tendsto_sum_coord_smulRight_smul_sub {𝕜 E F ι α : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E] [T2Space E]
    [FiniteDimensional 𝕜 E] [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F]
    [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F] [Fintype ι] {f : E → F}
    {f' : E →L[𝕜] F} {x : E} (hf : HasFDerivAt f f' x) (b : Module.Basis ι 𝕜 E) {c : α → 𝕜}
    {l : Filter α} (hc : Tendsto (fun n ↦ ‖c n‖) l atTop) :
    Tendsto (fun n ↦ ∑ i, (LinearMap.toContinuousLinearMap (b.coord i)).smulRight
      (c n • (f (x + (c n)⁻¹ • b i) - f x))) l (𝓝 f') := by
  rw [← b.sum_coord_smulRight f']
  exact tendsto_finsetSum _ fun i _ ↦ ((ContinuousLinearMap.smulRightL 𝕜 𝕜 𝕜 E F
    (LinearMap.toContinuousLinearMap (b.coord i))).continuous.tendsto _).comp (hf.lim (b i) hc)

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f : E → F} {x : E}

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
