/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fréchet differentiability from directional ray derivatives

If `D : E → E →L[𝕜] X` is a family of bounded `𝕜`-linear maps continuous at `a`, and for small `Y`
the real ray `s ↦ f (a + s • Y)` has derivative `D (a + t • Y) Y` along `[0, 1]`, then applying the
mean-value bound to `t ↦ f (a + t • Y) - t • D a Y` yields `HasFDerivAt f (D a) a` without assuming
completeness of `X`.

## Main results

* `HasFDerivAt.of_rays`: `𝕜`-Fréchet differentiability at `a` from directional ray derivatives.

## Provenance

Adapted from `New.hasFDerivAt_of_rays` in
`src/Lib/DiscreteSeries/Holomorphic/HighestVectorExtension.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, commit `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
generalized from `ℂ`, basepoint `0`, and Banach-space codomain to any `[NontriviallyNormedField 𝕜]`,
basepoint `a : E`, local continuity `ContinuousAt D a`, and normed codomain `X`.
-/

public section

open Filter Set Topology

/-- If `D : E → E →L[𝕜] X` is continuous at `a` and, for `Y` near `0`, the real ray
`s ↦ f (a + s • Y)` has derivative `D (a + t • Y) Y` along `[0, 1]`, then `f` has `𝕜`-Fréchet
derivative `D a` at `a`. -/
theorem HasFDerivAt.of_rays {𝕜 E X : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    {f : E → X} {D : E → E →L[𝕜] X} {a : E} (hD_cont : ContinuousAt D a)
    (hray : ∀ᶠ Y : E in 𝓝 0, ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun s : ℝ ↦ f (a + s • Y)) (D (a + t • Y) Y) (Icc 0 1) t) :
    HasFDerivAt f (D a) a := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hDδ⟩ := Metric.continuousAt_iff.1 hD_cont ε hε
  filter_upwards [hray, Metric.ball_mem_nhds (0 : E) hδ] with Y hY hYδ
  rw [Metric.mem_ball, dist_zero_right] at hYδ
  let g (t : ℝ) : X := f (a + t • Y) - t • D a Y
  have hg_deriv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt g ((D (a + t • Y) - D a) Y) (Icc 0 1) t := by
    simpa only [id_eq, one_smul, sub_apply] using
      (hY t ht).fun_sub ((hasDerivWithinAt_id t (Icc 0 1)).smul_const (D a Y))
  have hg_bound (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖(D (a + t • Y) - D a) Y‖ ≤ ε * ‖Y‖ := by
    have hdist : dist (a + t • Y) a < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg Y) ht.2).trans_lt hYδ
    have hDnorm : ‖D (a + t • Y) - D a‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hDδ hdist).le
    exact (ContinuousLinearMap.le_opNorm _ Y).trans
      (mul_le_mul_of_nonneg_right hDnorm (norm_nonneg Y))
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le hg_deriv hg_bound
    ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
  have hsub : g 1 - g 0 = f (a + Y) - f a - D a Y := by
    simp only [g, one_smul, zero_smul, add_zero, sub_zero]
    abel
  simpa only [hsub, sub_zero, norm_one, mul_one] using hmvt
