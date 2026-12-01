/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction
public import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Superposition by a family of maps on bounded continuous functions

A superposition operator whose nonlinearity depends on the point of the domain,
`f ↦ (t ↦ g t (f t))` for a family `g : α → X → Y`, arises whenever a nonlinear differential
operator with variable coefficients is evaluated along a map, for instance the coefficients
`A(z, u(z))` of a quasilinear Cauchy–Riemann operator. This file shows that such an operator on
bounded continuous functions is `C^n` when the family `g` is uniformly `C^n` in the value, uniformly
in the point.

The uniformity in the point is expressed by bundling the family into one map
`G : X → (α →ᵇ Y)`, `G x t = g t x`, into bounded continuous functions with the sup norm, and asking
that `G` be uniformly `C^n` (`TauCeti.UniformContDiffOn`) and Lipschitz. The operator is then the
superposition `f ↦ G ∘ f`, with values in bounded continuous functions with values in
`α →ᵇ Y`, followed by the diagonal `BoundedContinuousFunction.diagCLM`, the continuous linear
map `F ↦ (t ↦ F t t)` from `α →ᵇ (α →ᵇ Y)` to `α →ᵇ Y`. Hence it is `C^n` by the corresponding
result for superposition operators
(`BoundedContinuousFunction.contDiffAt_comp_of_uniformContDiffOn`;
`BoundedContinuousFunction.contDiff_diagCLM_comp`).

Regularity of the bundled map `G` passes to the family `g`: the derivative of `G` at `x` is read
off pointwise from the derivatives `g' t x` of the maps `g t`, so a bound on the derivative of `G`
bounds every `g' t x`, and uniform continuity of `G` or of its derivative makes `g` or `g'`
uniformly equicontinuous.

## Main declarations

* `BoundedContinuousFunction.contDiff_diagCLM_comp`: the superposition `f ↦ (t ↦ G (f t) t)` by a
  Lipschitz, uniformly `C^n` bundled family `G : X → (α →ᵇ Y)` is `C^n`.
* `BoundedContinuousFunction.hasFDerivAt_diagCLM_comp`: its derivative at `f₀` is
  `h ↦ (t ↦ G' (f₀ t) (h t) t)`; `BoundedContinuousFunction.fderiv_diagCLM_comp_apply` writes it
  as `t ↦ g' t (f₀ t) (h t)` through the derivatives `g'` of the family.
* `BoundedContinuousFunction.apply_apply_eq_of_hasFDerivAt`: a derivative `D` of the bundled map
  `G` at `x` satisfies `D η t = g' t x η`.
* `BoundedContinuousFunction.norm_le_of_hasFDerivAt`,
  `BoundedContinuousFunction.uniformEquicontinuous_of_hasFDerivAt` and
  `BoundedContinuousFunction.uniformEquicontinuous_of_uniformContinuous`: a bound on the
  derivative of `G` bounds `g'`, and uniform continuity of the derivative of `G`, or of `G`, makes
  `g'`, or `g`, uniformly equicontinuous.
-/

public section

open Set
open scoped NNReal BoundedContinuousFunction

namespace BoundedContinuousFunction

/-- A family `g` whose bundling `G x t = g t x` into bounded continuous functions is uniformly
continuous is uniformly equicontinuous: uniformly continuous in the value, uniformly in the
point. -/
theorem uniformEquicontinuous_of_uniformContinuous {α β γ : Type*} [TopologicalSpace α]
    [PseudoMetricSpace β] [PseudoMetricSpace γ] {g : α → β → γ} {G : β → α →ᵇ γ}
    (hG : ∀ x t, G x t = g t x) (hGu : UniformContinuous G) : UniformEquicontinuous g := by
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hGδ⟩ := Metric.uniformContinuous_iff.1 hGu ε hε
  exact ⟨δ, hδ, fun x x' hxx' t ↦ by
    simpa only [hG] using (dist_coe_le_dist t).trans_lt (hGδ hxx')⟩

variable {α 𝕜 X Y : Type*} [TopologicalSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
  {g : α → X → Y} {g' : α → X → X →L[𝕜] Y} {G : X → α →ᵇ Y}

/-- **The derivative of a bundled family is read off pointwise.** If the bundling
`G x t = g t x` of a family `g` has derivative `D` at `x`, and each `g t` has derivative `g' t x`
at `x`, then `D η t = g' t x η`. -/
theorem apply_apply_eq_of_hasFDerivAt (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {D : X →L[𝕜] α →ᵇ Y} {x : X}
    (hD : HasFDerivAt G D x) (η : X) (t : α) : D η t = g' t x η := by
  have h := (evalCLM 𝕜 t : (α →ᵇ Y) →L[𝕜] Y).hasFDerivAt.comp x hD
  rw [show evalCLM 𝕜 t ∘ G = g t from funext fun x ↦ by simp [hG]] at h
  simpa using congrArg (· η) (h.unique (hg t x))

/-- If the bundling `G x t = g t x` of a family `g` has derivatives bounded by `C`, then so has
every map `g t`. -/
theorem norm_le_of_hasFDerivAt (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {D : X → X →L[𝕜] α →ᵇ Y}
    (hD : ∀ x, HasFDerivAt G (D x) x) {C : ℝ} (hDC : ∀ x, ‖D x‖ ≤ C) (t : α) (x : X) :
    ‖g' t x‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (hDC x)) fun η ↦ by
    rw [← apply_apply_eq_of_hasFDerivAt hG hg (hD x) η t]
    exact (norm_coe_le_norm _ t).trans ((D x).le_of_opNorm_le (hDC x) η)

/-- If the bundling `G x t = g t x` of a family `g` has a uniformly continuous derivative, then the
derivatives `g'` of the maps `g t` are uniformly equicontinuous: uniformly continuous in the value,
uniformly in the point. -/
theorem uniformEquicontinuous_of_hasFDerivAt (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {D : X → X →L[𝕜] α →ᵇ Y}
    (hD : ∀ x, HasFDerivAt G (D x) x) (hDu : UniformContinuous D) : UniformEquicontinuous g' := by
  refine Metric.uniformEquicontinuous_iff.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hDδ⟩ := Metric.uniformContinuous_iff.1 hDu ε hε
  refine ⟨δ, hδ, fun x x' hxx' t ↦ lt_of_le_of_lt ?_ (hDδ hxx')⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun η ↦ ?_
  rw [_root_.sub_apply, ← apply_apply_eq_of_hasFDerivAt hG hg (hD x) η t,
    ← apply_apply_eq_of_hasFDerivAt hG hg (hD x') η t, ← sub_apply,
    ← _root_.sub_apply]
  exact (norm_coe_le_norm _ t).trans (ContinuousLinearMap.le_opNorm _ _)

variable [IsRCLikeNormedField 𝕜]

/-- **Superposition by a family is `C^n`.** Let `G : X → (α →ᵇ Y)` be Lipschitz and uniformly `C^n`
on `X`; read as a family of maps `x ↦ G x t` indexed by `t : α`, it is uniformly `C^n` in `x`,
uniformly in `t`. Then the superposition `f ↦ (t ↦ G (f t) t)` is `C^n` on the bounded continuous
functions with the sup norm. -/
theorem contDiff_diagCLM_comp {C : ℝ≥0} (hG : LipschitzWith C G) {n : ℕ}
    (hGn : TauCeti.UniformContDiffOn 𝕜 n G univ) :
    ContDiff 𝕜 n fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hG f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ (diagCLM 𝕜).contDiff.comp_contDiffAt _
    (contDiffAt_comp_of_uniformContDiffOn hG hGn one_pos fun _ ↦ subset_univ _)

/-- **The derivative of superposition by a family.** Let `G : X → (α →ᵇ Y)` be Lipschitz and
differentiable, with a uniformly continuous derivative `G'`. Then the superposition
`f ↦ (t ↦ G (f t) t)` is differentiable at `f₀`, with derivative
`h ↦ (t ↦ G' (f₀ t) (h t) t)`: the diagonal of pointwise application of the bounded continuous
family `Φ t = G' (f₀ t)`, which exists by `BoundedContinuousFunction.exists_eq_comp`. -/
theorem hasFDerivAt_diagCLM_comp {C : ℝ≥0} (hG : LipschitzWith C G)
    {G' : X → X →L[𝕜] α →ᵇ Y} (hGd : ∀ x, HasFDerivAt G (G' x) x) (hG' : UniformContinuous G')
    {f₀ : α →ᵇ X} {Φ : α →ᵇ (X →L[𝕜] α →ᵇ Y)} (hΦ : ∀ t, Φ t = G' (f₀ t)) :
    HasFDerivAt (fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hG f)) (diagCLM 𝕜 ∘L applyCLM Φ) f₀ :=
  (diagCLM 𝕜).hasFDerivAt.comp f₀ (hasFDerivAt_comp hG (fun x _ ↦ hGd x)
    hG'.uniformContinuousOn one_pos (fun _ ↦ subset_univ _) hΦ)

/-- **The derivative of superposition by a family, pointwise.** Let the bundling `G x t = g t x`
of a family `g` be Lipschitz, with a uniformly continuous derivative, and let each `g t` have
derivative `g' t x` at `x`. Then the derivative of the superposition `f ↦ (t ↦ g t (f t))` at `f₀`
sends `h` to `t ↦ g' t (f₀ t) (h t)`. -/
theorem fderiv_diagCLM_comp_apply (hG : ∀ x t, G x t = g t x)
    (hg : ∀ t x, HasFDerivAt (g t) (g' t x) x) {C : ℝ≥0} (hGL : LipschitzWith C G)
    {D : X → X →L[𝕜] α →ᵇ Y} (hD : ∀ x, HasFDerivAt G (D x) x) (hDu : UniformContinuous D)
    (f₀ h : α →ᵇ X) (t : α) :
    fderiv 𝕜 (fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hGL f)) f₀ h t = g' t (f₀ t) (h t) := by
  obtain ⟨Φ, hΦ⟩ := exists_eq_comp (s := univ) hGL (fun x _ ↦ hD x) hDu.continuous.continuousOn
    (f := f₀) fun _ ↦ mem_univ _
  rw [(hasFDerivAt_diagCLM_comp hGL hD hDu hΦ).fderiv]
  simp [hΦ, apply_apply_eq_of_hasFDerivAt hG hg (hD _)]

end BoundedContinuousFunction
