/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import TauCeti.Topology.VectorBundle.FiberNorm
import TauCeti.Topology.Compactness.Compact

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
* `IsCompact.exists_trivializationAt_norm_bounds`: uniform operator-norm bounds for the tangent
  trivialization and its inverse over a compact subset of a chart source.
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

/-- Over a compact subset of an extended chart source, the preferred tangent-bundle trivialization
and its inverse have uniformly bounded operator norms with respect to a continuous Riemannian
metric. -/
theorem _root_.IsCompact.exists_trivializationAt_norm_bounds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (TangentSpace I : M → Type _)]
    [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]
    {p : M} {K : Set M} (hK : IsCompact K) (hKsrc : K ⊆ (extChartAt I p).source) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ x ∈ K,
      ‖(trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ x‖ ≤ M₀ ∧
      ‖(trivializationAt E (TangentSpace I) p).symmL ℝ x‖ ≤ M₀ := by
  let ep := trivializationAt E (TangentSpace I) p
  obtain ⟨M₀, hM₀⟩ := hK.exists_forall_of_forall_exists_eventually (r := (· ≤ ·))
    (p := fun M₀ y ↦ ‖ep.continuousLinearMapAt ℝ y‖ ≤ M₀ ∧ ‖ep.symmL ℝ y‖ ≤ M₀)
    (fun _ _ hab _ h ↦ ⟨h.1.trans hab, h.2.trans hab⟩) fun x hx ↦ by
      have hxbase : x ∈ ep.baseSet := by
        rw [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
        exact hKsrc hx
      obtain ⟨c, hc, C, hbd⟩ := (isContinuousTangentNorm_norm I M).eventually_bounds ep hxbase
      refine ⟨max c⁻¹ (max 0 C), ?_⟩
      refine (?_ : ∀ᶠ y in nhds x, _).filter_mono nhdsWithin_le_nhds
      filter_upwards [ep.open_baseSet.mem_nhds hxbase, hbd] with y hybase hy
      refine ⟨ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_,
        ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_⟩
      · have h1 := (hy (ep.continuousLinearMapAt ℝ y w)).1
        rw [ep.symmL_continuousLinearMapAt hybase w] at h1
        have hle : ‖ep.continuousLinearMapAt ℝ y w‖ ≤ c⁻¹ * ‖w‖ := by
          rwa [le_inv_mul_iff₀ hc]
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg w))
      · exact (hy v).2.trans
          (mul_le_mul_of_nonneg_right ((le_max_right 0 C).trans (le_max_right _ _)) (norm_nonneg v))
  exact ⟨max 1 M₀, le_max_left _ _, fun x hx ↦
    ⟨(hM₀ x hx).1.trans (le_max_right _ _), (hM₀ x hx).2.trans (le_max_right _ _)⟩⟩

end TauCeti
