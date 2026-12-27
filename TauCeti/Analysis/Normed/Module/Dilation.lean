/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Dilations of functions with a limit at infinity

A continuous function `g` on a proper normed space with a limit at infinity is almost unchanged by
dilations of ratio close to `1`, uniformly over the whole space: `g (r • x) - g x` is small when `r`
is close to `1`, whatever the point `x`. This is `Continuous.tendsto_comp_smul_sub_comp`.
Uniform continuity alone is not enough, since the distance from `r • x` to `x` is not bounded: the
statement is false for `g x = sin x` on `ℝ`.
-/

public section

open Filter
open scoped Topology

/-- **Dilations of ratio close to `1`.** Let `g` be a continuous function on a proper normed space
with a limit at infinity. If `r i → 1`, then `g (r i • x i) - g (x i) → 0` for every family of
points `x i`, bounded or not. -/
theorem Continuous.tendsto_comp_smul_sub_comp {ι 𝕜 E F : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] [ProperSpace E]
    [AddGroup F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    {g : E → F} (hg : Continuous g) {y : F} (hy : Tendsto g (cocompact E) (𝓝 y)) {l : Filter ι}
    {r : ι → 𝕜} (hr : Tendsto r l (𝓝 1)) (x : ι → E) :
    Tendsto (fun i ↦ g (r i • x i) - g (x i)) l (𝓝 0) := by
  -- Along an ultrafilter, `x i` tends to infinity or to a point.
  refine (tendsto_iff_ultrafilter _ _ _).2 fun U hU ↦ ?_
  replace hr := hr.mono_left hU
  by_cases hx : Tendsto x U (cocompact E)
  · have hrx : Tendsto (fun i ↦ r i • x i) U (cocompact E) := by
      rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded] at hx ⊢
      obtain ⟨i, hi⟩ := (hx.eventually_gt_atTop 0).exists
      have h1 : 0 < ‖(1 : 𝕜)‖ :=
        pos_of_mul_pos_left (by rwa [← norm_smul, one_smul]) (norm_nonneg (x i))
      simp only [norm_smul]
      exact hr.norm.pos_mul_atTop h1 hx
    simpa using (hy.comp hrx).sub (hy.comp hx)
  · obtain ⟨K, hxK, hK⟩ := disjoint_cocompact_right _ |>.1 <| (U.map x).disjoint_iff_not_le.2 hx
    obtain ⟨z, -, hz : Tendsto x U (𝓝 z)⟩ := hK.ultrafilter_le_nhds' (U.map x) hxK
    have h := (hg.tendsto _).comp (hr.smul hz)
    rw [one_smul] at h
    simpa using h.sub ((hg.tendsto _).comp hz)
