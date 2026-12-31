/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Topology.MetricSpace.Holder

/-!
# The local Hölder condition on an open submanifold

A map `f` on a manifold is `C^{k,α}` at a point `x` of an open subset `U` exactly when its
restriction to the open submanifold `U` is (`TauCeti.contMDiffHolderAt_comp_subtypeVal_iff`). The
preferred chart of `U` at `x` is the restriction of the preferred chart of the manifold at `x`, so
this holds for every exponent `α`, including `α > 1`, where the condition depends on the chart.
-/

public section

open Set TopologicalSpace
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {k : ℕ} {α : ℝ≥0}

/-- The restriction of a map to an open submanifold `U` is `C^{k,α}` at `x ∈ U` exactly when the map
is. -/
theorem contMDiffHolderAt_comp_subtypeVal_iff {f : M → N} {U : Opens M} {x : U} :
    ContMDiffHolderAt I J k α (f ∘ (Subtype.val : U → M)) x ↔
      ContMDiffHolderAt I J k α f (x : M) := by
  have hz : extChartAt I x x = extChartAt I (x : M) (x : M) := Opens.extChartAt_apply U x x
  -- On the target of the chart of `U`, the two chart representatives agree.
  have hrep : EqOn (writtenInExtChartAt I J x (f ∘ (Subtype.val : U → M)))
      (writtenInExtChartAt I J (x : M) f) (extChartAt I x).target := fun y hy ↦ by
    simp only [writtenInExtChartAt, Function.comp_apply, Opens.coe_extChartAt_symm_apply U x hy]
  have hcont : ContinuousAt (f ∘ (Subtype.val : U → M)) x ↔ ContinuousAt f (x : M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
  rw [contMDiffHolderAt_iff, contMDiffHolderAt_iff, hcont, hz]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨r, hr, C, hdom, hd, hH⟩
    have heq := hrep.mono (hdom.trans inter_subset_left)
    refine ⟨r, hr, C, fun y hy ↦ ⟨Opens.extChartAt_target_subset U x (hdom hy).1, ?_⟩,
      hd.congr heq.symm, hH.congr (heq.iteratedFDerivWithin k)⟩
    simpa only [mem_preimage, Function.comp_apply,
      Opens.coe_extChartAt_symm_apply U x (hdom hy).1] using (hdom hy).2
  · rintro ⟨R, hR, C, hdom, hd, hH⟩
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
    rw [hz] at hεU
    have hsub : range I ∩ Metric.ball (extChartAt I (x : M) (x : M)) (min R ε) ⊆
        range I ∩ Metric.ball (extChartAt I (x : M) (x : M)) R :=
      inter_subset_inter_right _ (Metric.ball_subset_ball (min_le_left _ _))
    have htar : range I ∩ Metric.ball (extChartAt I (x : M) (x : M)) (min R ε) ⊆
        (extChartAt I x).target :=
      fun y hy ↦ hεU ⟨Metric.ball_subset_ball (min_le_right _ _) hy.2, hy.1⟩
    have heq := hrep.mono htar
    refine ⟨min R ε, lt_min hR hε, C, fun y hy ↦ ⟨htar hy, ?_⟩, (hd.mono hsub).congr heq,
      (holderOnWith_iteratedFDerivWithin_inter_ball_of_le (min_le_left _ _) hd
        (hH.mono hsub)).congr (heq.symm.iteratedFDerivWithin k)⟩
    simpa only [mem_preimage, Function.comp_apply, Opens.coe_extChartAt_symm_apply U x (htar hy)]
      using (hdom (hsub hy)).2

end TauCeti
