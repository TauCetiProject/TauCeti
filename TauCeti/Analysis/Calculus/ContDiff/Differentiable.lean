/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Analysis.Calculus.ContDiff.DifferentialEquation

/-!
# Differentiability of `C^n` maps

Because `ContDiffWithinAt 𝕜 1 f s x` propagates to a `𝓝[insert x s] x`-neighborhood
(`ContDiffWithinAt.eventually`) and implies `DifferentiableWithinAt`, any map that is `C^n` at (or
within `s` at) `x` with `1 ≤ n` is differentiable near `x`. Lowering to order `1` first avoids the
`n ≠ ∞` restriction of `ContDiffAt.eventually`, so both `n = ∞` and `n = ω` are covered. On an
open set, the iterated derivatives of order `m < n` of a `C^n` map are differentiable.

Conversely, strict differentiability everywhere gives `C¹`: if `f` has strict derivative `f' x₀`
at `x₀`, then `f - f' x₀` is `ε`-Lipschitz near `x₀` for every `ε > 0`, so its derivative
`f' x - f' x₀` at every nearby point `x` has norm at most `ε`. Over `ℝ` or `ℂ`, a `C¹` map is
strictly differentiable everywhere (`ContDiffAt.hasStrictFDerivAt`), so for these fields the two
notions agree.

A function of one variable with a prescribed `C^n` derivative within a set is `C^(n+1)` there, for
any set: `contDiffOn_succ_iff_derivWithin` in Mathlib asks for unique differentiability, because it
speaks about `derivWithin`.

## Main declarations

* `ContDiffWithinAt.eventually_differentiableWithinAt`: `C^n` within `s` at `x` (`1 ≤ n`) implies
  `DifferentiableWithinAt` eventually in `𝓝[insert x s] x`.
* `ContDiffAt.eventually_differentiableAt`: `C^n` at `x` (`1 ≤ n`) implies `DifferentiableAt`
  eventually in `𝓝 x`.
* `ContDiffAt.differentiableAt_deriv_two`: the derivative of a function of one variable that is
  `C²` at `x` is differentiable at `x`.
* `ContDiffAt.continuousAt_deriv`: the derivative of a function of one variable that is `C^n` at
  `x`, with `n ≠ 0`, is continuous at `x`.
* `ContDiffOn.differentiableOn_iteratedFDeriv_of_isOpen`: a map `C^n` on an open set has
  differentiable iterated derivatives of order `m < n` there.
* `ContDiffOn.differentiableWithinAt_of_inter`: a `C^n` map on `s ∩ O`, with `n ≠ 0` and `O` open,
  is differentiable within `s` at the points of `s ∩ O`.
* `ContDiffOn.continuousOn_fderivWithin_of_inter`: the derivative within a set of unique
  differentiability `s` of a `C¹` map on `s ∩ O`, for `O` open, is continuous on `s ∩ O`.
* `ContDiffOn.exists_ball_norm_fderivWithin_sub_lt`: a `C^n` map on `s ∩ O`, with `n ≠ 0`, is
  differentiable within `s` near a point, with derivative close to the one at the point.
* `ContDiffOn.exists_eventually_norm_fderiv_le`: a `C¹` map on a set of unique differentiability
  `s` has a locally bounded derivative at the interior points of `s`.
* `HasStrictFDerivAt.continuousAt_of_eventually_hasFDerivAt`: a derivative field that is the
  strict derivative at `x` is continuous at `x`.
* `TauCeti.contDiff_one_of_forall_hasStrictFDerivAt`: a map that is strictly differentiable at
  every point is `C¹`.
* `TauCeti.contDiffOn_succ_of_hasDerivWithinAt`: a function of one variable with a `C^n` derivative
  within a set is `C^(n+1)` there.
-/

public section

open scoped ContDiff Topology

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {n : ℕ∞ω} {f : E → F} {s : Set E} {x : E}

/-- If `f` is `C^n` within `s` at `x` with `1 ≤ n`, then `f` is differentiable within `s` at all
points in a `𝓝[insert x s] x`-neighborhood of `x`. -/
theorem ContDiffWithinAt.eventually_differentiableWithinAt
    (hf : ContDiffWithinAt 𝕜 n f s x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝[insert x s] x, DifferentiableWithinAt 𝕜 f s y :=
  ((hf.of_le hn).eventually (by simp)).mono fun _ hy ↦ hy.differentiableWithinAt one_ne_zero

/-- If `f` is `C^n` at `x` with `1 ≤ n`, then `f` is differentiable on a neighborhood of `x`. -/
theorem ContDiffAt.eventually_differentiableAt (hf : ContDiffAt 𝕜 n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
  ((hf.of_le hn).eventually (by simp)).mono fun _ hy ↦ hy.differentiableAt_one

/-- The derivative of a function of one variable that is `C²` at `x` is differentiable at `x`. -/
theorem ContDiffAt.differentiableAt_deriv_two {f : 𝕜 → F} {x : 𝕜} (hf : ContDiffAt 𝕜 2 f x) :
    DifferentiableAt 𝕜 (deriv f) x :=
  (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)

/-- The derivative of a function of one variable that is `C^n` at `x`, with `n ≠ 0`, is continuous
at `x`. -/
theorem ContDiffAt.continuousAt_deriv {f : 𝕜 → F} {x : 𝕜} (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0) :
    ContinuousAt (deriv f) x := by
  simpa only [fderiv_apply_one_eq_deriv] using
    (hf.continuousAt_fderiv hn).clm_apply (continuousAt_const (y := (1 : 𝕜)))

/-- A map that is `C^n` on an open set has differentiable iterated derivatives of every order
`m < n` there. -/
theorem ContDiffOn.differentiableOn_iteratedFDeriv_of_isOpen {m : ℕ} (hf : ContDiffOn 𝕜 n f s)
    (hmn : m < n) (hs : IsOpen s) : DifferentiableOn 𝕜 (iteratedFDeriv 𝕜 m f) s :=
  (hf.differentiableOn_iteratedFDerivWithin hmn hs.uniqueDiffOn).congr fun _ hx ↦
    (iteratedFDerivWithin_of_isOpen m hs hx).symm

/-- If `f` is `C^n`, `n ≠ 0`, on the part `s ∩ O` of a set `s` in an open set `O`, it is
differentiable within `s`, and not only within `s ∩ O`, at the points of `s ∩ O`. -/
theorem ContDiffOn.differentiableWithinAt_of_inter {O : Set E} (hf : ContDiffOn 𝕜 n f (s ∩ O))
    (hn : n ≠ 0) (hO : IsOpen O) (hx : x ∈ s ∩ O) : DifferentiableWithinAt 𝕜 f s x :=
  (differentiableWithinAt_inter (hO.mem_nhds hx.2)).1 (hf.differentiableOn hn x hx)

/-- If `f` is `C¹` on the part `s ∩ O` of a set of unique differentiability `s` in an open set `O`,
its derivative within `s` is continuous on `s ∩ O`. -/
theorem ContDiffOn.continuousOn_fderivWithin_of_inter {O : Set E} (hf : ContDiffOn 𝕜 n f (s ∩ O))
    (hs : UniqueDiffOn 𝕜 s) (hO : IsOpen O) (hn : 1 ≤ n) :
    ContinuousOn (fderivWithin 𝕜 f s) (s ∩ O) :=
  (hf.continuousOn_fderivWithin (hs.inter hO) hn).congr
    fun _ hz ↦ (fderivWithin_inter (hO.mem_nhds hz.2)).symm

/-- If `f` is `C^n`, `n ≠ 0`, on `s ∩ O` with `O` open, and has derivative `A` within `s` at `x`,
then on the part of `s` in a small ball around `x` it is differentiable within `s` with derivative
close to `A`. -/
theorem ContDiffOn.exists_ball_norm_fderivWithin_sub_lt {O : Set E} {A : E →L[𝕜] F} {c : ℝ}
    (hf : ContDiffOn 𝕜 n f (s ∩ O)) (hn : n ≠ 0) (hO : IsOpen O) (hxO : x ∈ O)
    (hs : UniqueDiffOn 𝕜 s) (hx : x ∈ s) (hA : HasFDerivWithinAt f A s x) (hc : 0 < c) :
    ∃ δ > 0, Metric.ball x δ ⊆ O ∧ ∀ y ∈ s ∩ Metric.ball x δ,
      ‖fderivWithin 𝕜 f s y - A‖ < c ∧ DifferentiableWithinAt 𝕜 f s y := by
  have hmem {y : E} (hy : y ∈ O) : s ∩ O ∈ 𝓝[s] y := inter_mem_nhdsWithin s (hO.mem_nhds hy)
  have hcont : ContinuousWithinAt (fderivWithin 𝕜 f s) s x :=
    (hf.continuousOn_fderivWithin_of_inter hs hO (ENat.one_le_iff_ne_zero_withTop.2 hn)
      x ⟨hx, hxO⟩).mono_of_mem_nhdsWithin (hmem hxO)
  rw [ContinuousWithinAt, hA.fderivWithin (hs x hx)] at hcont
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhdsWithin_iff.1
    (hcont.eventually (Metric.ball_mem_nhds _ hc))
  obtain ⟨δ₂, hδ₂, hballO⟩ := Metric.isOpen_iff.1 hO x hxO
  have hle := (Metric.ball_subset_ball (min_le_right δ₁ δ₂)).trans hballO
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, hle, fun y hy ↦ ⟨?_, ?_⟩⟩
  · simpa [dist_eq_norm] using hball₁ ⟨Metric.ball_subset_ball (min_le_left _ _) hy.2, hy.1⟩
  · exact hf.differentiableWithinAt_of_inter hn hO ⟨hy.1, hle hy.2⟩

/-- A map `C^n` (`1 ≤ n`) on a set of unique differentiability `s` is, near each point of `s`,
differentiable with a uniformly bounded derivative at the interior points of `s`. -/
theorem ContDiffOn.exists_eventually_norm_fderiv_le (hf : ContDiffOn 𝕜 n f s)
    (hs : UniqueDiffOn 𝕜 s) (hn : 1 ≤ n) (hx : x ∈ s) :
    ∃ B, 0 ≤ B ∧ ∀ᶠ y in 𝓝[s] x, y ∈ interior s →
      DifferentiableAt 𝕜 f y ∧ ‖fderiv 𝕜 f y‖ ≤ B := by
  refine ⟨‖fderivWithin 𝕜 f s x‖ + 1, by positivity, ?_⟩
  filter_upwards [(hf.continuousOn_fderivWithin hs hn x hx).norm.eventually
    (gt_mem_nhds (lt_add_one _))] with y hy hys
  -- at an interior point, `fderivWithin` is `fderiv`
  have hsy := mem_interior_iff_mem_nhds.1 hys
  refine ⟨((hf.contDiffAt hsy).of_le hn).differentiableAt_one, ?_⟩
  rw [← fderivWithin_of_mem_nhds hsy]
  exact hy.le

/-- **A strict derivative is continuous at its point.** If `f` has derivative `f' x` at every `x`
near `x₀`, and `f' x₀` is its strict derivative at `x₀`, then `f'` is continuous at `x₀`. -/
theorem HasStrictFDerivAt.continuousAt_of_eventually_hasFDerivAt {f' : E → E →L[𝕜] F}
    (hf : HasStrictFDerivAt f (f' x) x) (hf' : ∀ᶠ y in 𝓝 x, HasFDerivAt f (f' y) y) :
    ContinuousAt f' x := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  -- `f - f' x` has strict derivative `0` at `x`, so it is `ε / 2`-Lipschitz near `x`
  obtain ⟨s, hs, hlip⟩ := (hf.sub (f' x).hasStrictFDerivAt).exists_lipschitzOnWith_of_nnNorm_lt
    ⟨ε / 2, by positivity⟩ (by rw [sub_self, nnNorm_zero]; exact NNReal.coe_pos.1 (half_pos hε))
  filter_upwards [hf', eventually_mem_nhds_iff.2 hs] with y hy hsy
  rw [dist_eq_norm]
  exact ((hy.sub (f' x).hasFDerivAt).le_of_lipschitzOn hsy hlip).trans_lt (half_lt_self hε)

namespace TauCeti

/-- **Strict differentiability everywhere gives `C¹`.** A map with strict derivative `f' x` at
every point `x` is `C¹`. -/
theorem contDiff_one_of_forall_hasStrictFDerivAt {f' : E → E →L[𝕜] F}
    (hf : ∀ x, HasStrictFDerivAt f (f' x) x) : ContDiff 𝕜 1 f :=
  contDiff_one_iff_hasFDerivAt.2 ⟨f', continuous_iff_continuousAt.2 fun x ↦
    (hf x).continuousAt_of_eventually_hasFDerivAt
      (Filter.Eventually.of_forall fun y ↦ (hf y).hasFDerivAt), fun x ↦ (hf x).hasFDerivAt⟩

/-- A function of one variable whose derivative within a set `t` is `C^n` on `t` is `C^(n+1)` on
`t`. The set is arbitrary, and `n` may be infinite. -/
theorem contDiffOn_succ_of_hasDerivWithinAt {n : ℕ∞} {f f' : 𝕜 → F} {t : Set 𝕜}
    (hf : ∀ x ∈ t, HasDerivWithinAt f (f' x) t x) (hf' : ContDiffOn 𝕜 n f' t) :
    ContDiffOn 𝕜 (n + 1) f t :=
  contDiffOn_succ_of_hasFDerivWithinAt_comp (S := Prod.fst ⁻¹' t)
    (V := fun p ↦ ContinuousLinearMap.toSpanSingleton 𝕜 (f' p.1))
    ((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := 𝕜)).contDiff.comp_contDiffOn
      (hf'.comp contDiffOn_fst fun _ hp ↦ hp))
    (fun _ hx ↦ hx) fun x hx ↦ (hf x hx).hasFDerivWithinAt

end TauCeti

end
