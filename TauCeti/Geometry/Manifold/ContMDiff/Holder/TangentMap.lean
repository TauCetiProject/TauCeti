/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiff.Holder
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Analysis.Holder.TangentMap
import TauCeti.Geometry.Manifold.ContMDiff.Defs
import TauCeti.Geometry.Manifold.MFDeriv.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.Submersion
import TauCeti.Topology.MetricSpace.Holder

/-!
# The tangent map of a Hölder map

For `1 ≤ k` and `α ≤ 1`, the tangent map `tangentMap I J f : TangentBundle I M → TangentBundle J N`
of a map `f` that is `C^{k,α}` at a point is `C^{k-1,α}` at every tangent vector over that point,
for the charts of the tangent bundles (`TauCeti.ContMDiffHolderAt.contMDiffHolderAt_tangentMap`);
boundary and corners are allowed. This is the Hölder analogue of Mathlib's
`ContMDiffAt.contMDiffAt_tangentMap`. The setwise and global forms are
`TauCeti.ContMDiffHolderOn.contMDiffHolderOn_tangentMap` and
`TauCeti.ContMDiffHolder.contMDiffHolder_tangentMap`.

In the tangent-bundle charts at `p` and at its image, the representative of the tangent map is
`(z, v) ↦ (f̂ z, Df̂(z) v)` on a relative ball, where `f̂` is the representative of `f` in the
charts at `p.proj` and `f p.proj` and `Df̂` its derivative within the model range
(`TauCeti.eqOn_writtenInExtChartAt_tangentMap`, with domain given by
`TauCeti.prod_univ_subset_extChartAt_tangent_target_inter_preimage`). A relative ball in
the tangent bundle chart is the product of a relative ball of the base chart and a ball of
directions, and on it the Euclidean estimate
`ContDiffOn.exists_holderOnWith_iteratedFDerivWithin_prodMk_fderivWithin` applies.

Both hypotheses are needed. For `k = 0` the claim fails for `x ↦ |x|` on `ℝ`, which is `C^{0,1}`
and whose tangent map is discontinuous at the nonzero vectors over `0`. For `α > 1` it fails for the
identity of `ℝ`, which is `C^{1,2}` because its derivative is constant, while its tangent map, the
identity of `ℝ × ℝ`, is not `2`-Hölder on any ball.
-/

public section

open Bundle Set
open scoped ContDiff Manifold NNReal Topology

namespace TauCeti

variable {E E' H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} [IsManifold I 1 M]
  [IsManifold J 1 N] {f : M → N} {k : ℕ} {α : ℝ≥0}

/-- For `1 ≤ k` and `α ≤ 1`, if `f` is `C^{k,α}` at `p.proj`, then its tangent map is `C^{k-1,α}`
at `p` for the charts of the tangent bundles. -/
theorem ContMDiffHolderAt.contMDiffHolderAt_tangentMap {p : TangentBundle I M} (hk : 1 ≤ k)
    (hα : α ≤ 1) (hf : ContMDiffHolderAt I J k α f p.proj) :
    ContMDiffHolderAt I.tangent J.tangent (k - 1) α (tangentMap I J f) p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  set x := p.proj
  -- Choose the chart ball of `f` inside the open set where `f` is differentiable.
  have hU : {y | MDifferentiableAt I J f y} ∈ 𝓝 x :=
    hf.contMDiffAt.eventually_mdifferentiableAt (by exact_mod_cast m.succ_ne_zero)
  obtain ⟨r, hr, C, hdom, hd, hH⟩ := hf.exists_chartBall_subset hU
  set F := writtenInExtChartAt I J x f
  set S := range I ∩ Metric.ball (extChartAt I x x) r
  set T := Metric.ball (extChartAt I.tangent p p).2 r
  -- The relative ball of the tangent bundle chart is a product of balls.
  have hp : extChartAt I.tangent p p = (extChartAt I x x, (extChartAt I.tangent p p).2) := by
    rw [ModelWithCorners.tangent, Bundle.extChartAt_apply_of_mem_baseSet p (by simp)]
  have hST : range I.tangent ∩ Metric.ball (extChartAt I.tangent p p) r = S ×ˢ T := by
    rw [hp, ← ball_prod_same, ModelWithCorners.tangent, ModelWithCorners.range_prod,
      prod_inter_prod]
    simp [S, T, ModelWithCorners.tangent]
  have hsub : S ×ˢ T ⊆ S ×ˢ univ := prod_mono subset_rfl (subset_univ T)
  have hdomT := hsub.trans <| prod_univ_subset_extChartAt_tangent_target_inter_preimage
    fun _ hz ↦ ⟨(hdom hz).1, (hdom hz).2.1⟩
  have hrep := (eqOn_writtenInExtChartAt_tangentMap hdom).mono hsub
  -- On `S ×ˢ T` the representative of the tangent map is `(z, v) ↦ (F z, DF(z) v)`, with the
  -- derivative within `S`, to which the Euclidean estimate applies.
  have hrep' : EqOn (writtenInExtChartAt I.tangent J.tangent p (tangentMap I J f))
      (fun q : E × E ↦ (F q.1, fderivWithin ℝ F S q.1 q.2)) (S ×ˢ T) := fun q hq ↦
    (hrep hq).trans <| by
      dsimp only
      rw [← fderivWithin_inter (Metric.isOpen_ball.mem_nhds hq.1.2)]
  have hS : UniqueDiffOn ℝ S := I.uniqueDiffOn.inter Metric.isOpen_ball
  have hd' := (hd.contDiffOn_prodMk_fderivWithin_apply hS (m := m) (by norm_cast)).mono hsub
  obtain ⟨C', hH'⟩ := hd.exists_holderOnWith_iteratedFDerivWithin_prodMk_fderivWithin (t := T) hS
    (I.convex_range.inter (convex_ball _ _)) (Metric.isBounded_ball.subset inter_subset_right)
    Metric.isOpen_ball.uniqueDiffOn Metric.isBounded_ball hα hH
  refine contMDiffHolderAt_iff.2 ⟨hf.contMDiffAt.continuousAt_tangentMap (by exact_mod_cast hk),
    r, hr, C', ?_, ?_, ?_⟩ <;> simp only [hST]
  · exact hdomT
  · exact hd'.congr hrep'
  · exact hH'.congr fun q hq ↦ (iteratedFDerivWithin_congr hrep' hq m).symm

/-- For `1 ≤ k` and `α ≤ 1`, if `f` is `C^{k,α}` on `s`, then its tangent map is `C^{k-1,α}` on
the tangent vectors over `s`. -/
theorem ContMDiffHolderOn.contMDiffHolderOn_tangentMap {s : Set M} (hk : 1 ≤ k) (hα : α ≤ 1)
    (hf : ContMDiffHolderOn I J k α f s) :
    ContMDiffHolderOn I.tangent J.tangent (k - 1) α (tangentMap I J f)
      (π E (TangentSpace I) ⁻¹' s) :=
  contMDiffHolderOn_iff.2 fun p hp ↦
    (contMDiffHolderOn_iff.1 hf p.proj hp).contMDiffHolderAt_tangentMap hk hα

/-- For `1 ≤ k` and `α ≤ 1`, the tangent map of a `C^{k,α}` map is `C^{k-1,α}` for the charts of
the tangent bundles: the Hölder analogue of `ContMDiff.contMDiff_tangentMap`. -/
theorem ContMDiffHolder.contMDiffHolder_tangentMap (hk : 1 ≤ k) (hα : α ≤ 1)
    (hf : ContMDiffHolder I J k α f) :
    ContMDiffHolder I.tangent J.tangent (k - 1) α (tangentMap I J f) :=
  contMDiffHolder_iff.2 fun p ↦ (contMDiffHolder_iff.1 hf p.proj).contMDiffHolderAt_tangentMap hk hα

end TauCeti
