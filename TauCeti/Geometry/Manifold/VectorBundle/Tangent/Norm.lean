/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.VectorBundle.FiberNorm

/-!
# Compatible continuous tangent norms

A family of norms `ν x` on the tangent spaces of a `C¹` manifold `M` modelled on a real normed
space `E` is a family of *compatible continuous tangent norms*
(`TauCeti.IsContinuousTangentNorm I M ν`) when it is a continuous fibre norm on the tangent
bundle (`TauCeti.IsContinuousFiberNorm`): each `ν x` is comparable with the norm of `E` in the
tangent trivialization at `x`, and the norms read in a tangent trivialization vary continuously,
uniformly on the unit ball of `E`. The model space may be an infinite-dimensional Banach space,
and no smoothness of `ν` is required. The API of `TauCeti.IsContinuousFiberNorm` (independence of
the trivialization, local and compact comparison with the model norm, continuity of the
evaluation on the tangent bundle) applies.

## Main results

* `TauCeti.isContinuousTangentNorm_modelSpace`: the norm of `E`, on `E` viewed as a manifold
  modelled on itself.
* `TauCeti.isContinuousTangentNorm_const`: any seminorm on `E` comparable with the norm.
* `TauCeti.isContinuousTangentNorm_norm`: the norms of a continuous Riemannian metric.
* `Bundle.ContMDiffRiemannianMetric.isContinuousTangentNorm_seminorm`: the same for a metric given
  as an argument, with the norms `Bundle.RiemannianMetric.seminorm`.
-/

@[expose] public section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A family of *compatible continuous tangent norms* on a `C¹` manifold: norms on the tangent
spaces forming a continuous fibre norm on the tangent bundle. -/
abbrev IsContinuousTangentNorm (ν : ∀ x : M, Seminorm ℝ (TangentSpace I x)) : Prop :=
  IsContinuousFiberNorm E (TangentSpace I : M → Type _) ν

/-- On a real normed space viewed as a manifold modelled on itself, every seminorm comparable with
the norm of the space is a compatible continuous tangent norm, constant in the base point. It need
not come from an inner product. -/
theorem isContinuousTangentNorm_const {ν₀ : Seminorm ℝ E} {c C : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ≤ ν₀ v ∧ ν₀ v ≤ C * ‖v‖) :
    IsContinuousTangentNorm 𝓘(ℝ, E) E fun _ ↦ ν₀ where
  exists_bounds _ := ⟨c, hc, C, fun v ↦ by
    rw [TangentBundle.symmL_model_space]
    -- The identity `1` acts on the tangent space `TangentSpace 𝓘(ℝ, E) x`, a type synonym for `E`
    -- through which the simp lemmas for `1` do not apply; by definition the goal is one about `E`.
    exact h v⟩
  eventually_abs_sub_le b₀ ε hε := Filter.Eventually.of_forall fun b v ↦ by
    rw [TangentBundle.symmL_model_space, TangentBundle.symmL_model_space]
    -- As above, on the tangent spaces at `b` and `b₀`, both type synonyms for `E`.
    change |ν₀ v - ν₀ v| ≤ ε * ‖v‖
    rw [sub_self, abs_zero]
    positivity

variable (E) in
/-- On a real normed space viewed as a manifold modelled on itself, the norm of the space is a
compatible continuous tangent norm. -/
theorem isContinuousTangentNorm_modelSpace :
    IsContinuousTangentNorm 𝓘(ℝ, E) E fun _ ↦ normSeminorm ℝ E :=
  isContinuousTangentNorm_const one_pos (C := 1) fun v ↦ by simp

/-- The norms of a continuous Riemannian metric on a `C¹` manifold are compatible continuous
tangent norms. -/
theorem isContinuousTangentNorm_norm [RiemannianBundle fun x : M ↦ TangentSpace I x]
    [IsContinuousRiemannianBundle E fun x : M ↦ TangentSpace I x] :
    IsContinuousTangentNorm I M fun x ↦ normSeminorm ℝ (TangentSpace I x) :=
  isContinuousFiberNorm_norm E fun x : M ↦ TangentSpace I x

variable {I M} in
/-- The norms of a Riemannian metric `g` of any regularity `n`, continuity included, are compatible
continuous tangent norms. The metric is an argument, not an instance. -/
theorem _root_.Bundle.ContMDiffRiemannianMetric.isContinuousTangentNorm_seminorm {n : ℕ∞ω}
    (g : ContMDiffRiemannianMetric I n E fun x : M ↦ TangentSpace I x) :
    IsContinuousTangentNorm I M g.toRiemannianMetric.seminorm :=
  g.toContinuousRiemannianMetric.isContinuousFiberNorm_seminorm

end TauCeti
