/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.RCLike.Basic
import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic

/-!
# Uniform local injectivity in families of maps

Let `f i` be maps between normed spaces, indexed by `i` and a filter `l`, whose derivatives
`D (f i) z` converge, as `i` tends to `l` and `z` to `z₀`, to a linear map `A` with a continuous
left inverse. Then the `f i` are injective on one neighbourhood of `z₀` for all `i` near `l`
(`TauCeti.exists_mem_nhds_eventually_injOn_of_tendsto_fderiv`). Composed with a left inverse of `A`,
the derivatives are close to the identity on a ball about `z₀`, and the mean value inequality
applies there (`Convex.injOn_and_injective_of_norm_hasFDerivWithin_sub_le`).
-/

public section

open Filter Function Set Topology

namespace TauCeti

/-- **Maps with derivative close to a split injective linear map are uniformly locally injective.**
Let `f i` be maps between normed spaces whose derivatives `D (f i) z` converge, as `i` tends to `l`
and `z` to `z₀`, to a linear map with a continuous left inverse, for instance to an injective linear
map into a finite-dimensional space. Then `f i` is injective on one neighbourhood of `z₀` for all
`i` near `l`. No differentiability is assumed: near a nonzero map the derivatives do not vanish, so
the maps are differentiable there. -/
theorem exists_mem_nhds_eventually_injOn_of_tendsto_fderiv {ι 𝕜 E F : Type*}
    [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {l : Filter ι} {f : ι → E → F} {z₀ : E} {A : E →L[𝕜] F} (hA : A.HasLeftInverse)
    (hf : Tendsto (fun q : ι × E ↦ fderiv 𝕜 (f q.1) q.2) (l ×ˢ 𝓝 z₀) (𝓝 A)) :
    ∃ t ∈ 𝓝 z₀, ∀ᶠ i in l, InjOn (f i) t := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact ⟨univ, univ_mem, .of_forall fun _ ↦ subsingleton_of_subsingleton.injOn _⟩
  -- Near `A ≠ 0` the derivatives do not vanish, so the maps are differentiable there.
  have hd : ∀ᶠ q : ι × E in l ×ˢ 𝓝 z₀, DifferentiableAt 𝕜 (f q.1) q.2 := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hA0 : A ≠ 0 := fun h ↦ hv (hA.injective (by simp [h]))
    filter_upwards [hf.eventually (isOpen_ne.mem_nhds hA0)] with q hq
    by_contra h
    exact hq (fderiv_zero_of_not_differentiableAt h)
  obtain ⟨P, hPA⟩ := hA
  have hclose : ∀ᶠ q : ι × E in l ×ˢ 𝓝 z₀, ‖P‖ * ‖fderiv 𝕜 (f q.1) q.2 - A‖ ≤ 1 / 2 := by
    have h : Tendsto (fun q : ι × E ↦ ‖P‖ * ‖fderiv 𝕜 (f q.1) q.2 - A‖) (l ×ˢ 𝓝 z₀) (𝓝 0) := by
      simpa using (hf.sub_const A).norm.const_mul ‖P‖
    exact (h.eventually_lt_const (by norm_num)).mono fun _ ↦ le_of_lt
  obtain ⟨p, hp, r, hr, h⟩ := eventually_prod_iff.1 (hd.and hclose)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hr
  -- Balls are convex for the real structure underlying the `𝕜`-structure.
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  refine ⟨Metric.ball z₀ ε, Metric.ball_mem_nhds _ hε, hp.mono fun i hi ↦ ?_⟩
  exact ((convex_ball z₀ ε).injOn_and_injective_of_norm_hasFDerivWithin_sub_le hPA
    (fun z hz ↦ (h hi (hball z hz)).1.hasFDerivAt.hasFDerivWithinAt)
    fun z hz ↦ (h hi (hball z hz)).2).1

end TauCeti
