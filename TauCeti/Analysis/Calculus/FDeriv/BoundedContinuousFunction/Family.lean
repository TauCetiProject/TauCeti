/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.FDeriv.BoundedContinuousFunction

/-!
# Superposition by a family of maps on bounded continuous functions

A superposition operator whose nonlinearity depends on the point of the domain,
`f ↦ (t ↦ G t (f t))`, arises whenever a nonlinear differential operator with variable coefficients
is evaluated along a map, for instance the coefficients `A(z, u(z))` of a quasilinear
Cauchy–Riemann operator. This file shows that such an operator on bounded continuous functions is
`C^n` when the family `G` is uniformly `C^n` in the value, uniformly in the point.

The uniformity in the point is expressed by bundling the family into one map
`G : X → (α →ᵇ Y)`, `G x t = G t x`, into bounded continuous functions with the sup norm, and asking
that `G` be uniformly `C^n` (`TauCeti.UniformContDiffOn`) and Lipschitz. The operator is then the
superposition `f ↦ G ∘ f`, with values in bounded continuous functions with values in
`α →ᵇ Y`, followed by the **diagonal** `BoundedContinuousFunction.diagCLM`, the continuous linear
map `F ↦ (t ↦ F t t)` from `α →ᵇ (α →ᵇ Y)` to `α →ᵇ Y`. Hence it is `C^n` by the corresponding
result for superposition operators
(`BoundedContinuousFunction.contDiffAt_comp_of_uniformContDiffOn`;
`BoundedContinuousFunction.contDiff_diagCLM_comp`).

## Main declarations

* `BoundedContinuousFunction.diagCLM`: the diagonal `F ↦ (t ↦ F t t)`, a continuous linear map of
  norm at most one (`BoundedContinuousFunction.norm_diagCLM_apply_le`).
* `BoundedContinuousFunction.contDiff_diagCLM_comp`: the superposition `f ↦ (t ↦ G (f t) t)` by a
  Lipschitz, uniformly `C^n` family `G : X → (α →ᵇ Y)` is `C^n`.
* `BoundedContinuousFunction.hasFDerivAt_diagCLM_comp`: its derivative at `f₀` is
  `h ↦ (t ↦ G' (f₀ t) (h t) t)`.
-/

public section

open Set
open scoped NNReal BoundedContinuousFunction

namespace BoundedContinuousFunction

variable {α 𝕜 X Y : Type*} [TopologicalSpace α] [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

section Diagonal

variable (𝕜) in
/-- The **diagonal** of a bounded continuous family of bounded continuous functions on the same
space, `F ↦ (t ↦ F t t)`, as a continuous linear map. -/
noncomputable def diagCLM : (α →ᵇ (α →ᵇ Y)) →L[𝕜] α →ᵇ Y :=
  LinearMap.mkContinuous
    { toFun F := ofNormedAddCommGroup (fun t ↦ F t t) (F.continuous.eval continuous_id) ‖F‖
        fun t ↦ ((F t).norm_coe_le_norm t).trans (F.norm_coe_le_norm t)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
    1 fun F ↦ by
      rw [one_mul]
      exact norm_ofNormedAddCommGroup_le _ (norm_nonneg F)
        fun t ↦ ((F t).norm_coe_le_norm t).trans (F.norm_coe_le_norm t)

@[simp]
theorem diagCLM_apply (F : α →ᵇ (α →ᵇ Y)) (t : α) : diagCLM 𝕜 F t = F t t := by
  simp [diagCLM]

/-- The diagonal of `F` has sup norm at most that of `F`. -/
theorem norm_diagCLM_apply_le (F : α →ᵇ (α →ᵇ Y)) : ‖diagCLM 𝕜 F‖ ≤ ‖F‖ :=
  (norm_le (norm_nonneg F)).2 fun t ↦ by
    simpa using ((F t).norm_coe_le_norm t).trans (F.norm_coe_le_norm t)

end Diagonal

variable [IsRCLikeNormedField 𝕜]

/-- **Superposition by a family is `C^n`.** Let `G : X → (α →ᵇ Y)` be Lipschitz and uniformly `C^n`
on `X`; read as a family of maps `x ↦ G x t` indexed by `t : α`, it is uniformly `C^n` in `x`,
uniformly in `t`. Then the superposition `f ↦ (t ↦ G (f t) t)` is `C^n` on the bounded continuous
functions with the sup norm. -/
theorem contDiff_diagCLM_comp {C : ℝ≥0} {G : X → α →ᵇ Y} (hG : LipschitzWith C G) {n : ℕ}
    (hGn : TauCeti.UniformContDiffOn 𝕜 n G univ) :
    ContDiff 𝕜 n fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hG f) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ (diagCLM 𝕜).contDiff.comp_contDiffAt _
    (contDiffAt_comp_of_uniformContDiffOn hG hGn one_pos fun _ ↦ subset_univ _)

/-- **The derivative of superposition by a family.** Let `G : X → (α →ᵇ Y)` be Lipschitz and
differentiable, with a uniformly continuous derivative `G'`. Then the superposition
`f ↦ (t ↦ G (f t) t)` is differentiable at `f₀`, with derivative
`h ↦ (t ↦ G' (f₀ t) (h t) t)`: the diagonal of pointwise application of the bounded continuous
family `Φ t = G' (f₀ t)`, which exists by `BoundedContinuousFunction.exists_eq_comp`. -/
theorem hasFDerivAt_diagCLM_comp {C : ℝ≥0} {G : X → α →ᵇ Y} (hG : LipschitzWith C G)
    {G' : X → X →L[𝕜] α →ᵇ Y} (hGd : ∀ x, HasFDerivAt G (G' x) x) (hG' : UniformContinuous G')
    {f₀ : α →ᵇ X} {Φ : α →ᵇ (X →L[𝕜] α →ᵇ Y)} (hΦ : ∀ t, Φ t = G' (f₀ t)) :
    HasFDerivAt (fun f : α →ᵇ X ↦ diagCLM 𝕜 (comp G hG f)) (diagCLM 𝕜 ∘L applyCLM Φ) f₀ :=
  (diagCLM 𝕜).hasFDerivAt.comp f₀ (hasFDerivAt_comp hG (fun x _ ↦ hGd x)
    hG'.uniformContinuousOn one_pos (fun _ ↦ subset_univ _) hΦ)

end BoundedContinuousFunction
