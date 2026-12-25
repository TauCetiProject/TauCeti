/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.RicciFlow.ReducedGeometry.Distance
public import TauCeti.Geometry.RicciFlow.ReducedAction.Pullback
public import TauCeti.Topology.Covering.Convex
import TauCeti.Geometry.Manifold.ContMDiff.Curve
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Topology.Covering.Homeomorph

/-!
# Reduced distance under spatial pullback

For a curve that is manifold differentiable on the open integration interval, square-time
actions agree in a pullback metric and for its image in the original metric. This compares
reduced distances under a fixed local diffeomorphism. A global diffeomorphism identifies
the competitors in both directions.
For a smooth covering, a curve lifts from a chosen start to some point in the target fibre, so
the reduced distance downstairs is the infimum over that fibre of the distances upstairs.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, Chapters 6–7.
* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public noncomputable section

open Bundle Filter MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [T2Space N] [IsManifold J ∞ N]
  {g : ℝ → ContMDiffRiemannianMetric J ∞ F (TangentSpace J : N → Type _)}
  {f : M → N} (hf : ContMDiff I J (∞ + 1) f) (hi : ∀ x, (mfderiv I J f x).IsInvertible)
  {T b : ℝ} {p q : M} {α : ℝ → M}

/-- A curve is admissible for the pullback action exactly when its image is admissible for the
original action, provided the source curve has the required regularity and endpoints. -/
theorem _root_.ContMDiff.isReducedActionPath_pullback_iff (hp : α 0 = p) (hq : α b = q)
    (hc : ContinuousOn α (Icc 0 b)) (hd : ContMDiffOn 𝓘(ℝ) I 1 α (Ioo 0 b)) :
    IsReducedActionPath I (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective)) T b p q α ↔
      IsReducedActionPath J g T b (f p) (f q) (f ∘ α) := by
  have hmapC : ContinuousOn (f ∘ α) (Icc 0 b) := hf.continuous.comp_continuousOn hc
  have hmapD : ContMDiffOn 𝓘(ℝ) J 1 (f ∘ α) (Ioo 0 b) :=
    (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞ + 1)).comp_contMDiffOn hd
  refine ⟨fun h ↦ ⟨h.nonneg, congrArg f hp, congrArg f hq, hmapC, hmapD, ?_⟩,
    fun h ↦ ⟨h.nonneg, hp, hq, hc, hd, ?_⟩⟩
  · exact (hf.intervalIntegrable_regularizedReducedActionDensity_pullback_iff hi
      (hd.mdifferentiableOn_uIoo_of_le one_ne_zero h.nonneg)).1 h.intervalIntegrable
  · exact (hf.intervalIntegrable_regularizedReducedActionDensity_pullback_iff hi
      (hd.mdifferentiableOn_uIoo_of_le one_ne_zero h.nonneg)).2 h.intervalIntegrable

/-- Every action value for the pullback family is an action value for the original family. -/
theorem _root_.ContMDiff.reducedActionValues_pullback_subset :
    reducedActionValues I (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective)) T b p q ⊆
      reducedActionValues J g T b (f p) (f q) := by
  intro c hc
  obtain ⟨α, hα, rfl⟩ := mem_reducedActionValues_iff.mp hc
  have h := (hf.isReducedActionPath_pullback_iff hi hα.source hα.target
    hα.continuousOn hα.contMDiffOn).1 hα
  rw [hf.regularizedReducedAction_pullback hi
    (hα.contMDiffOn.mdifferentiableOn_uIoo_of_le one_ne_zero hα.nonneg)]
  exact h.action_mem

/-- Restricting the competitors to those coming from a fixed local diffeomorphism
can only increase the reduced distance. -/
theorem _root_.ContMDiff.reducedDistance_le_pullback {S : Set ℝ} {τ : ℝ} :
    reducedDistance J g S T (f p) (f q) τ ≤
      reducedDistance I (fun t ↦ (g t).pullback f hf (fun x ↦ (hi x).injective)) S T p q τ := by
  by_cases ht : 0 < τ ∧ Icc (T - τ) T ⊆ S
  · rw [reducedDistance_eq_iInf_of_pos_of_subset ht.1 ht.2,
      reducedDistance_eq_iInf_of_pos_of_subset ht.1 ht.2]
    exact le_iInf_comp (fun c : reducedActionValues J g T (Real.sqrt τ) (f p) (f q) ↦
      ((c.val / (2 * Real.sqrt τ) : ℝ) : EReal))
      (Set.inclusion (hf.reducedActionValues_pullback_subset hi))
  · simp only [reducedDistance_eq_top_of_invalid_slab ht, le_top]

/-- An admissible path lifts through a smooth covering from any chosen point above its start.
Its endpoint lies over the original endpoint, and the lift preserves its action in the
pullback family. -/
theorem IsReducedActionPath.exists_covering_lift {β : ℝ → N} {y : N}
    (hβ : IsReducedActionPath J g T b (f p) y β) (hcov : IsCoveringMap f)
    (hlocal : IsLocalDiffeomorph I J (∞ + 1) f) :
    ∃ α : ℝ → M, IsReducedActionPath I (fun t ↦ (g t).pullback f hlocal.contMDiff
          (fun x ↦ (hlocal.isInvertible_mfderiv (by simp) x).injective)) T b p (α b) α ∧
      EqOn (f ∘ α) β (Icc 0 b) ∧
      regularizedReducedAction I (fun t ↦ (g t).pullback f hlocal.contMDiff
          (fun x ↦ (hlocal.isInvertible_mfderiv (by simp) x).injective)) T α 0 b =
        regularizedReducedAction J g T β 0 b := by
  obtain ⟨α, hc, hp, he⟩ := hcov.exists_continuousOn_lift_of_convex (convex_Icc 0 b)
    hβ.continuousOn (left_mem_Icc.2 hβ.nonneg) hβ.source.symm
  have hd := ((hlocal.of_le (by simp : (1 : ℕ∞ω) ≤ ∞ + 1)).comp_contMDiffOn_iff
    (hc.mono Ioo_subset_Icc_self)).1 (hβ.contMDiffOn.congr (he.mono Ioo_subset_Icc_self))
  have hproj : EqOn (f ∘ α) β (uIoo 0 b) := by
    rw [uIoo_of_le hβ.nonneg]
    exact he.mono Ioo_subset_Icc_self
  have hdiff := hd.mdifferentiableOn_uIoo_of_le one_ne_zero hβ.nonneg
  have hi := hlocal.isInvertible_mfderiv (by simp : (∞ : ℕ∞ω) + 1 ≠ 0)
  refine ⟨α, ⟨hβ.nonneg, hp, rfl, hc, hd, ?_⟩, he, ?_⟩
  · exact (hlocal.contMDiff.intervalIntegrable_regularizedReducedActionDensity_pullback_iff hi
      hdiff).2 (hβ.intervalIntegrable.regularizedReducedActionDensity_congr_uIoo hproj.symm)
  · rw [hlocal.contMDiff.regularizedReducedAction_pullback hi hdiff]
    exact hproj.regularizedReducedAction_congr_uIoo

/-- A fixed diffeomorphism identifies the action values by projection and lifting. -/
@[simp↓]
theorem _root_.Diffeomorph.reducedActionValues_pullback (e : M ≃ₘ^(∞ + 1)⟮I, J⟯ N) :
    reducedActionValues I (fun t ↦ (g t).pullback e e.contMDiff
        (fun x ↦ (e.isInvertible_mfderiv (x := x) (by simp)).injective)) T b p q =
      reducedActionValues J g T b (e p) (e q) := by
  refine Subset.antisymm (e.contMDiff.reducedActionValues_pullback_subset
    (fun x ↦ e.isInvertible_mfderiv (x := x) (by simp))) ?_
  intro c hcβ
  obtain ⟨β, hβ, rfl⟩ := mem_reducedActionValues_iff.mp hcβ
  obtain ⟨α, hα, he, hact⟩ :=
    hβ.exists_covering_lift (by simpa only [e.coe_toHomeomorph] using e.toHomeomorph.isCoveringMap)
      e.isLocalDiffeomorph
  have hq : α b = q := EquivLike.injective e ((he (right_mem_Icc.2 hβ.nonneg)).trans hβ.target)
  exact mem_reducedActionValues_iff.mpr ⟨α, hq ▸ hα, hact⟩

/-- Reduced distance is invariant under a fixed diffeomorphism pulling back the metric family. -/
@[simp↓]
theorem _root_.Diffeomorph.reducedDistance_pullback (e : M ≃ₘ^(∞ + 1)⟮I, J⟯ N)
    {S : Set ℝ} {τ : ℝ} :
    reducedDistance I (fun t ↦ (g t).pullback e e.contMDiff
        (fun x ↦ (e.isInvertible_mfderiv (x := x) (by simp)).injective)) S T p q τ =
      reducedDistance J g S T (e p) (e q) τ := by
  by_cases ht : 0 < τ ∧ Icc (T - τ) T ⊆ S
  · rw [reducedDistance_eq_iInf_of_pos_of_subset ht.1 ht.2,
      reducedDistance_eq_iInf_of_pos_of_subset ht.1 ht.2, e.reducedActionValues_pullback]
  · simp only [reducedDistance_eq_top_of_invalid_slab ht]

/-- Through a smooth covering, the reduced distance from the projected starting point to `y`
is the infimum of the reduced distances from the chosen lift `p` to points over `y`. -/
theorem _root_.IsCoveringMap.reducedDistance_eq_iInf (hcov : IsCoveringMap f)
    (hlocal : IsLocalDiffeomorph I J (∞ + 1) f) (y : N) {S : Set ℝ} {τ : ℝ} :
    reducedDistance J g S T (f p) y τ =
      ⨅ q : f ⁻¹' {y}, reducedDistance I (fun t ↦ (g t).pullback f hlocal.contMDiff
        (fun x ↦ (hlocal.isInvertible_mfderiv (by simp) x).injective)) S T p q.val τ := by
  let G := fun t ↦ (g t).pullback f hlocal.contMDiff
    (fun x ↦ (hlocal.isInvertible_mfderiv (by simp) x).injective)
  refine le_antisymm (le_iInf fun q ↦ ?_) ?_
  · have hq : f q.val = y := q.property
    exact (congrArg (fun z ↦ reducedDistance J g S T (f p) z τ) hq.symm).le.trans
      (hlocal.contMDiff.reducedDistance_le_pullback (hlocal.isInvertible_mfderiv (by simp)))
  by_cases ht : 0 < τ ∧ Icc (T - τ) T ⊆ S
  · apply (le_reducedDistance_iff ht.1 ht.2).2
    intro β hβ
    obtain ⟨α, hα, he, hact⟩ := hβ.exists_covering_lift hcov hlocal
    have hy : f (α (Real.sqrt τ)) = y :=
      (he (right_mem_Icc.2 hβ.nonneg)).trans hβ.target
    have ha := hα.reducedDistance_le ht.1 ht.2
    rw [hact] at ha
    exact (iInf_le (fun q : f ⁻¹' {y} ↦ reducedDistance I G S T p q.val τ) ⟨_, hy⟩).trans ha
  · simp only [reducedDistance_eq_top_of_invalid_slab ht, le_top]

end TauCeti.Manifold
