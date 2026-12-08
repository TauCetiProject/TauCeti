/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Amenable.WeakStar

import TauCeti.Analysis.LocallyConvex.WeakDual.Basic

/-!
# The action on the weak-* compact convex set of means

A topological group acts on the means on its bounded uniformly continuous functions by
precomposition with inverse left translations. This action is jointly continuous for the weak-*
topology on means and preserves convex combinations. Its fixed points are the left-invariant
means. The same set of means is the weak-* closed convex hull of point evaluations.

The action on means is the one in Rickert, *Amenable groups and groups with the fixed point
property*, Theorem 4.2.
-/

public section

noncomputable section

open Filter Set Topology

namespace TauCeti.Mean

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The means form a convex subset of the weak-* dual. -/
theorem convex_range_toWeakDual :
    Convex ℝ (range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) := by
  convert
    (convex_range_toContinuousLinearMap (G := G)).linear_image
      (StrongDual.toWeakDual : StrongDual ℝ (UCB G) ≃ₗ[ℝ] WeakDual ℝ (UCB G)).toLinearMap
    using 1
  rw [← range_comp]
  congr 1
  funext m
  exact (WeakDual.toWeakDual_toStrongDual m.toWeakDual).symm.trans
    (congrArg StrongDual.toWeakDual m.toStrongDual_toWeakDual)

/-- The weak-* closed convex hull of the evaluation means consists of all means. -/
theorem closedConvexHull_range_eval_toWeakDual :
    closedConvexHull ℝ (range fun g : G => (eval G g).toWeakDual) =
      range (toWeakDual : Mean G → WeakDual ℝ (UCB G)) := by
  refine le_antisymm
    (closedConvexHull_min (range_comp_subset_range _ _) convex_range_toWeakDual
      isClosed_range_toWeakDual) ?_
  rintro _ ⟨m, rfl⟩
  by_contra h
  obtain ⟨l, c, hl, hcm⟩ := geometric_hahn_banach_closed_point convex_closedConvexHull
    isClosed_closedConvexHull h
  obtain ⟨f, hf⟩ := WeakDual.exists_forall_apply_eq_apply l
  rw [hf, toWeakDual_apply] at hcm
  refine hcm.not_ge (m.apply_le_of_forall_le fun g => ?_)
  have hcg := hl _ (subset_closedConvexHull (mem_range_self g))
  simpa only [hf, toWeakDual_apply, eval_apply] using hcg.le

/-- The action on the means in the weak-* dual by precomposing with inverse left translations. -/
instance : MulAction G (range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) := by
  let translate (g : G) (m : range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) :
      range (toWeakDual : Mean G → WeakDual ℝ (UCB G)) :=
    ⟨StrongDual.toWeakDual (m.val.toStrongDual.comp
      (UCB.leftTranslation g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap),
      mem_range_toWeakDual_iff.2 <| by
        obtain ⟨hpos, hone⟩ := mem_range_toWeakDual_iff.1 m.property
        simp only [StrongDual.toWeakDual_apply, ContinuousLinearMap.comp_apply,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
          WeakDual.toStrongDual_apply, UCB.leftTranslation_apply_one]
        exact ⟨fun f hf => hpos _ <| by
          simpa only [map_zero] using (UCB.leftTranslation_le_leftTranslation_iff (g := g⁻¹)).2 hf,
          hone⟩⟩
  have heval (g : G) (m : range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) (f : UCB G) :
      (translate g m).val f = m.val (UCB.leftTranslation g⁻¹ f) := by
    simp only [translate, StrongDual.toWeakDual_apply, ContinuousLinearMap.comp_apply,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
      WeakDual.toStrongDual_apply]
  exact
    { smul := translate
      one_smul := fun m => Subtype.ext (DFunLike.ext _ _ fun f =>
        (heval 1 m f).trans (by simp))
      mul_smul := fun g h m => Subtype.ext (DFunLike.ext _ _ fun f => by
        -- Evaluate the local action itself before the global smul instance exists.
        change (translate (g * h) m).val f = (translate g (translate h m)).val f
        simp only [heval, mul_inv_rev, map_mul, LinearIsometryEquiv.coe_mul, Function.comp_apply]) }

/-- The contragredient action evaluates a mean on the inverse left translate. -/
@[simp]
theorem smul_range_toWeakDual_apply (g : G)
    (m : range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) (f : UCB G) :
    (g • m).val f = m.val (UCB.leftTranslation g⁻¹ f) := by
  -- Unfold the subtype action here to expose its specified evaluation formula.
  change (StrongDual.toWeakDual (m.val.toStrongDual.comp
    (UCB.leftTranslation g⁻¹).toContinuousLinearEquiv.toContinuousLinearMap)) f = _
  simp only [StrongDual.toWeakDual_apply, ContinuousLinearMap.comp_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearEquiv.coe_coe,
    WeakDual.toStrongDual_apply]

/-- On the weak-* compact set of means the action is jointly continuous. -/
instance : ContinuousSMul G (range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) where
  continuous_smul := by
    refine continuous_induced_rng.2 <| WeakDual.continuous_of_continuous_eval fun f => ?_
    simp only [Function.comp_apply, smul_range_toWeakDual_apply]
    refine continuous_iff_continuousAt.2 fun p => Metric.tendsto_nhds.2 fun ε hε => ?_
    have htrans : Continuous fun q : G × range (toWeakDual : Mean G → WeakDual ℝ (UCB G)) =>
        UCB.leftTranslation q.1⁻¹ f :=
      (UCB.continuous_leftTranslation_apply f).comp continuous_fst.inv
    have heval : Continuous fun q : G × range (toWeakDual : Mean G → WeakDual ℝ (UCB G)) =>
        q.2.val (UCB.leftTranslation p.1⁻¹ f) :=
      WeakDual.continuous_eval (continuous_subtypeVal.comp continuous_snd)
        (UCB.leftTranslation p.1⁻¹ f)
    filter_upwards [Metric.tendsto_nhds.1 htrans.continuousAt (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.1 heval.continuousAt (ε / 2) (half_pos hε)] with q hq hq'
    obtain ⟨m, hm⟩ := q.2.property
    have hbound : dist (q.2.val (UCB.leftTranslation q.1⁻¹ f))
        (q.2.val (UCB.leftTranslation p.1⁻¹ f)) ≤
        dist (UCB.leftTranslation q.1⁻¹ f) (UCB.leftTranslation p.1⁻¹ f) := by
      rw [← hm, toWeakDual_apply, toWeakDual_apply]
      simpa using m.lipschitzWith.dist_le_mul _ _
    exact (dist_triangle _ (q.2.val (UCB.leftTranslation p.1⁻¹ f)) _).trans_lt
      (by linarith)

/-- The action on the means preserves two-point convex combinations in the weak-* dual. -/
theorem smul_convexComb_range_toWeakDual (g : G)
    (m n : range (toWeakDual : Mean G → WeakDual ℝ (UCB G)))
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (g • (⟨a • m.val + b • n.val,
      convex_range_toWeakDual m.property n.property ha hb hab⟩ :
        range (toWeakDual : Mean G → WeakDual ℝ (UCB G)))).val =
      a • (g • m).val + b • (g • n).val := by
  exact DFunLike.ext _ _ fun f => by simp

/-- The fixed points of the action on the weak-* compact set of means are the invariant means. -/
theorem isLeftInvariant_iff_forall_smul_eq (m : Mean G) :
    m.IsLeftInvariant ↔
      ∀ g : G, g • (⟨m.toWeakDual, mem_range_self m⟩ :
        range (toWeakDual : Mean G → WeakDual ℝ (UCB G))) = ⟨m.toWeakDual, mem_range_self m⟩ := by
  rw [isLeftInvariant_iff]
  constructor
  · intro h g
    refine Subtype.ext (DFunLike.ext _ _ fun f => ?_)
    simpa using h g⁻¹ f
  · intro h g f
    simpa using DFunLike.congr_fun (congrArg Subtype.val (h g⁻¹)) f

end TauCeti.Mean
