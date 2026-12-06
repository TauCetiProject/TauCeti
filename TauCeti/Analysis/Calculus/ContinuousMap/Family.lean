/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Calculus.ContinuousMap.Basic

/-!
# Superposition by a family of maps on continuous maps

Let `K` be a compact space and `v : K × E → F` a continuous map, a family of maps `v(t, ·)`
indexed by the points `t` of `K`. The superposition operator

`f ↦ (t ↦ v(t, f(t)))`, `C(K, E) → C(K, F)`,

with the uniform norm, is written `fun f ↦ v.comp ((ContinuousMap.id K).prodMk f)`. Such operators
arise when a nonlinear differential operator with variable coefficients is evaluated along a
curve, for instance the time-dependent vector field `X_t(γ(t))` along a loop `γ`.

The operator is continuous for any continuous `v : K × E → Y`, as soon as `(K, E)` is a locally
compact pair, for instance for compact `K` and normed `E` (`ContinuousMap.continuous_comp_prodMk`).
If each `v(t, ·)` has derivative `D(t, x)` at every point `x`, for a continuous family
`D : K × E → (E →L F)`, then the operator is continuously differentiable, and its derivative at
`f` is pointwise application of the derivatives along `f`, `h ↦ (t ↦ D(t, f(t)) h(t))`
(`ContinuousMap.hasFDerivAt_comp_prodMk`, `ContinuousMap.hasStrictFDerivAt_comp_prodMk`,
`ContinuousMap.contDiff_comp_prodMk`), which depends continuously on `f` in operator norm
(`ContinuousMap.continuous_applyContinuousLinearMap_comp_prodMk`). The remainder estimate is the
mean value inequality at each point `t`, on the convex set of values at `t` of a ball around `f`;
the continuity of `f ↦ (t ↦ D(t, f(t)))` in the uniform norm makes it uniform in `t`.

The autonomous case, `v(t, x) = v(x)`, is `ContinuousMap.hasFDerivAt_postcomp`; the same operator
on bounded continuous functions over a noncompact domain needs uniform hypotheses on the family
(`BoundedContinuousFunction.hasFDerivAt_diagCLM_comp`).

## References

* J. Appell and P. P. Zabrejko, *Nonlinear Superposition Operators*, Cambridge Tracts in
  Mathematics 95, Cambridge University Press, 1990.
-/

public section

open Filter Metric Set Topology

namespace ContinuousMap

/-- **Superposition by a continuous family is continuous.** For a continuous map
`w : K × E → Y`, the operator `f ↦ (t ↦ w(t, f(t)))` on `C(K, E)`, with the compact-open
topology, is continuous. This holds whenever `(K, E)` is a locally compact pair, for instance
when `K` is locally compact, or compact with `E` an `R₁` space such as a normed space. -/
theorem continuous_comp_prodMk {K E Y : Type*} [TopologicalSpace K] [TopologicalSpace E]
    [LocallyCompactPair K E] [TopologicalSpace Y] (w : C(K × E, Y)) :
    Continuous fun f : C(K, E) ↦ w.comp ((ContinuousMap.id K).prodMk f) :=
  continuous_of_continuous_uncurry _ (w.continuous.comp (continuous_snd.prodMk continuous_eval))

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **The derivative of superposition by a family.** If each `v(t, ·)` has derivative `D(t, x)`
at every `x`, for a continuous family `D`, then `f ↦ (t ↦ v(t, f(t)))` has derivative
`h ↦ (t ↦ D(t, f(t)) h(t))` at every `f`. -/
theorem hasFDerivAt_comp_prodMk {v : C(K × E, F)} {D : C(K × E, E →L[𝕜] F)}
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) (f : C(K, E)) :
    HasFDerivAt (fun g : C(K, E) ↦ v.comp ((ContinuousMap.id K).prodMk g))
      (applyContinuousLinearMap (D.comp ((ContinuousMap.id K).prodMk f))) f := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  -- Along the inputs of a small ball around `f`, the derivatives are uniformly `c`-close to
  -- those along `f`.
  obtain ⟨δ, hδ, hd⟩ := (Metric.continuous_iff (α := C(K, E)) (β := C(K, E →L[𝕜] F))).1
    (continuous_comp_prodMk D) f c hc
  rw [Metric.eventually_nhds_iff_ball]
  refine ⟨δ, hδ, fun g hg ↦ (norm_le _ (mul_nonneg hc.le (norm_nonneg _))).2 fun t ↦ ?_⟩
  -- At `t`, apply the mean value inequality on the convex set of values at `t` of the ball.
  let ev : C(K, E) →ₗ[ℝ] E := (evalCLM (R := ℝ) t : C(K, E) →L[ℝ] E)
  have hb : ∀ y ∈ ev '' ball f δ, ‖D (t, y) - D (t, f t)‖ ≤ c := by
    rintro _ ⟨k, hk, rfl⟩
    rw [ContinuousLinearMap.coe_coe, evalCLM_apply, ← dist_eq_norm]
    simpa using (dist_apply_le_dist t).trans (hd k (mem_ball.1 hk)).le
  have h := (convex_ball f δ).linear_image ev |>.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (f := fun y ↦ v (t, y)) (fun y _ ↦ (hv t y).hasFDerivWithinAt) hb
    (mem_image_of_mem ev (mem_ball_self hδ)) (mem_image_of_mem ev hg)
  have hgf : ‖g t - f t‖ ≤ ‖g - f‖ := by simpa using norm_coe_le_norm (g - f) t
  simpa [ev] using h.trans (mul_le_mul_of_nonneg_left hgf hc.le)

omit [IsRCLikeNormedField 𝕜] in
/-- The derivatives `h ↦ (t ↦ D(t, f(t)) h(t))` of superposition by a family depend continuously
on `f`, in operator norm. -/
theorem continuous_applyContinuousLinearMap_comp_prodMk (D : C(K × E, E →L[𝕜] F)) :
    Continuous fun f : C(K, E) ↦
      applyContinuousLinearMap (D.comp ((ContinuousMap.id K).prodMk f)) :=
  applyContinuousLinearMap.continuous.comp (continuous_comp_prodMk D)

/-- **Superposition by a family is strictly differentiable.** Under the hypotheses of
`ContinuousMap.hasFDerivAt_comp_prodMk`, the derivative is strict. -/
theorem hasStrictFDerivAt_comp_prodMk {v : C(K × E, F)} {D : C(K × E, E →L[𝕜] F)}
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) (f : C(K, E)) :
    HasStrictFDerivAt (fun g : C(K, E) ↦ v.comp ((ContinuousMap.id K).prodMk g))
      (applyContinuousLinearMap (D.comp ((ContinuousMap.id K).prodMk f))) f := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  exact hasStrictFDerivAt_of_hasFDerivAt_of_continuousAt
    (Eventually.of_forall (hasFDerivAt_comp_prodMk hv))
    (continuous_applyContinuousLinearMap_comp_prodMk D).continuousAt

/-- **Superposition by a family is continuously differentiable.** Under the hypotheses of
`ContinuousMap.hasFDerivAt_comp_prodMk`, `f ↦ (t ↦ v(t, f(t)))` is `C¹`. -/
theorem contDiff_comp_prodMk {v : C(K × E, F)} {D : C(K × E, E →L[𝕜] F)}
    (hv : ∀ t x, HasFDerivAt (fun y ↦ v (t, y)) (D (t, x)) x) :
    ContDiff 𝕜 1 fun g : C(K, E) ↦ v.comp ((ContinuousMap.id K).prodMk g) :=
  contDiff_one_iff_hasFDerivAt.2
    ⟨_, continuous_applyContinuousLinearMap_comp_prodMk D, hasFDerivAt_comp_prodMk hv⟩

end ContinuousMap
