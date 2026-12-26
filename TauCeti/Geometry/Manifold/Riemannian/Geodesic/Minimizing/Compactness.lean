/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Minimizing.Basic
public import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Geometry.Manifold.Riemannian.Restriction.Distance
import TauCeti.Topology.EMetricSpace.Component

/-!
# Compact neighbourhoods of finite radius in a complete Riemannian extended metric space

A manifold with several connected components carries its Riemannian distance as an extended metric,
which is infinite between points of different components. Such a space is not proper, but by the
Hopf-Rinow theorem in the components it still has compact closed balls of finite radius when it is
complete, and so do the closed neighbourhoods of finite radius of its compact subsets.

## Main results

* `TauCeti.Manifold.isCompact_closedEBall_of_completeSpace`: closed balls of finite radius are
  compact.
* `TauCeti.Manifold.isCompact_cthickening_of_completeSpace`: closed neighbourhoods of finite radius
  of compact sets are compact.

## References

* M. P. do Carmo, *Riemannian Geometry*, Birkhäuser, 1992, Ch. 7, §2, Thm. 2.8.
-/

public section

open Bundle Metric Set
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [EMetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [CompleteSpace M]

include I

/-- **Closed balls of finite radius are compact** in a complete Riemannian extended metric space,
whose points can be at infinite distance from each other. The model `I` cannot be inferred from the
conclusion, so it is an explicit argument. -/
theorem isCompact_closedEBall_of_completeSpace (x : M) {r : ENNReal} (hr : r ≠ ⊤) :
    IsCompact (closedEBall x r) := by
  let U := TauCeti.eballTopOpens x
  let x' : U := ⟨x, mem_eball_self ENNReal.zero_lt_top⟩
  have : ProperSpace U := properSpace_of_completeSpace I
  have himage : Subtype.val '' closedEBall x' r = closedEBall x r := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hz
    · exact fun hy ↦ ⟨⟨y, (mem_closedEBall.1 hy).trans_lt hr.lt_top⟩, hy, rfl⟩
  rw [← himage, ← ENNReal.ofReal_toReal hr, closedEBall_ofReal ENNReal.toReal_nonneg]
  exact (isCompact_closedBall x' r.toReal).image continuous_subtypeVal

/-- **Closed neighbourhoods of finite radius of compact sets are compact** in a complete Riemannian
extended metric space. -/
theorem isCompact_cthickening_of_completeSpace {K : Set M} (hK : IsCompact K) (r : ℝ) :
    IsCompact (cthickening r K) := by
  obtain ⟨t, -, ht⟩ := hK.elim_nhds_subcover (fun x ↦ eball x 1) fun x _ ↦
    eball_mem_nhds x one_pos
  refine (t.isCompact_biUnion fun x _ ↦ isCompact_closedEBall_of_completeSpace I x
    (r := ENNReal.ofReal r + 1) (by finiteness)).of_isClosed_subset isClosed_cthickening ?_
  intro y hy
  rw [mem_cthickening_iff] at hy
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp at hy
  obtain ⟨z, hz, hyz⟩ := hK.exists_infEDist_eq_edist hne y
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (ht hz)
  exact mem_iUnion₂.2 ⟨x, hx, (edist_triangle y z x).trans (add_le_add (hyz ▸ hy) hzx.le)⟩

end TauCeti.Manifold
