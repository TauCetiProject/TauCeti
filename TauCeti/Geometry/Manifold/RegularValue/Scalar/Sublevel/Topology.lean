/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.CriticalPoints
public import TauCeti.Geometry.Manifold.RegularValue.Scalar.Sublevel.Basic
import TauCeti.Geometry.Manifold.Boundary.Interior
import TauCeti.Topology.Order.LocalExtr

/-!
# The topology of sublevels at a regular value

Let `f : M → ℝ` be a continuous function on a boundaryless manifold and `c` a regular value of
`f`. A point of the level `f⁻¹(c)` is neither a local maximum nor a local minimum of `f`, by
Fermat's theorem (`IsLocalExtr.mem_criticalPoints`), so it is a limit both of points where
`f < c` and of points where `f > c`. Hence the topological interior of the sublevel `{f ≤ c}` in
`M` is the strict sublevel `{f < c}`, the closure of `{f < c}` is `{f ≤ c}`, and the frontier of
`{f ≤ c}` is the level `f⁻¹(c)`. These set identities use continuity and a regular value.
At each point of the level, the nonzero derivative implies differentiability there.

For the closure equality alone, it suffices that `{f ≤ c}` is closed and every point of
`f⁻¹(c)` lies in the manifold interior. The manifold may have boundary away from that level.

When `f` is `C¹`, `M` is modelled on a space of dimension `n + 1` and the model `I` is
boundaryless (`I.Boundaryless`), the sublevel `{f ≤ c}` is a manifold with boundary for the atlas
`TauCeti.scalarRegularSublevelChartedSpace` (`TauCeti.isManifold_scalarRegularSublevel`), whose
manifold interior and boundary are `{f < c}` and `f⁻¹(c)` (`TauCeti.interior_scalarRegularSublevel`,
`TauCeti.boundary_scalarRegularSublevel`). The results here say that these are also its topological
interior and frontier in `M`, so the sublevel is a regular domain: a closed codimension-zero
submanifold with boundary. The `C¹` local connectedness and interior preconnectedness results
use the sublevel atlas in positive dimension. In dimension zero the model is discrete.

## Main results

* `TauCeti.mem_criticalPoints_of_mem_interior_setOf_le`: an interior point of the manifold in the
  interior of the sublevel through it is critical.
* `TauCeti.IsRegularValue.interior_setOfPred_le`, `TauCeti.IsRegularValue.closure_setOfPred_lt`,
  `TauCeti.IsRegularValue.closure_setOfPred_gt` and
  `TauCeti.IsRegularValue.frontier_setOfPred_le`: the interior, closure and frontier of the
  sublevels at a regular value.
* `TauCeti.IsRegularValue.locallyConnectedSpace_setOfPred_le`: a `C¹` regular sublevel is locally
  connected in the subspace topology.
* `TauCeti.IsRegularValue.isPreconnected_interior_setOfPred_le`: the ambient interior of a
  preconnected `C¹` regular sublevel is preconnected.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition 5.47 (regular sublevel sets are regular domains).
-/

public section

open Filter Module Set
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- An interior point of the manifold lying in the interior of the sublevel `{y | f y ≤ f x}`
through it is a critical point of `f`: it is a local maximum. -/
theorem mem_criticalPoints_of_mem_interior_setOf_le {f : M → ℝ} {x : M}
    (hx : x ∈ interior {y | f y ≤ f x}) (hxI : I.IsInteriorPoint x) : x ∈ criticalPoints I f :=
  IsLocalMax.mem_criticalPoints (mem_interior_iff_mem_nhds.1 hx) hxI

section Topology

variable [BoundarylessManifold I M] {f : M → ℝ} {c : ℝ}

/-- **The interior of a regular sublevel.** On a boundaryless manifold, the interior of the
sublevel `{f ≤ c}` of a continuous function at a regular value `c` is the strict sublevel
`{f < c}`: a point of the level `f⁻¹(c)` in that interior would be a local maximum of `f`, hence a
critical point. -/
theorem IsRegularValue.interior_setOfPred_le (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hf : Continuous f) : interior {x | f x ≤ c} = {x | f x < c} := by
  refine Subset.antisymm (fun x hx ↦ ?_)
    (interior_maximal (fun _ hx ↦ mem_ofPred.2 (mem_ofPred.1 hx).le)
      (isOpen_lt hf continuous_const))
  refine (mem_ofPred.1 (interior_subset hx)).lt_of_ne fun hxc ↦ ?_
  refine isRegularPoint_iff_notMem_criticalPoints.1 (hreg.isRegularPoint hxc)
    (IsLocalMax.mem_criticalPoints ?_ BoundarylessManifold.isInteriorPoint)
  filter_upwards [mem_interior_iff_mem_nhds.1 hx] with y (hy : f y ≤ c)
  exact hy.trans hxc.ge

omit [BoundarylessManifold I M] in
/-- **The closure of a regular strict sublevel.** If `c` is a regular value of `f`, the sublevel
`{f ≤ c}` is closed and the level `f⁻¹(c)` lies in the manifold interior, then the closure of
`{f < c}` is `{f ≤ c}`. -/
theorem IsRegularValue.closure_setOfPred_lt (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hclosed : IsClosed {x | f x ≤ c}) (hint : ∀ x, f x = c → I.IsInteriorPoint x) :
    closure {x | f x < c} = {x | f x ≤ c} := by
  refine closure_setOfPred_gt_eq_iff.2 ⟨hclosed, fun x hxc hmin ↦ ?_⟩
  exact isRegularPoint_iff_notMem_criticalPoints.1 (hreg.isRegularPoint hxc)
    (IsLocalMin.mem_criticalPoints hmin (hint x hxc))

omit [BoundarylessManifold I M] in
/-- **The closure of a regular strict superlevel.** If `c` is a regular value of `f`, the superlevel
`{c ≤ f}` is closed and the level `f⁻¹(c)` lies in the manifold interior, then the closure of
`{c < f}` is `{c ≤ f}`. -/
theorem IsRegularValue.closure_setOfPred_gt (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hclosed : IsClosed {x | c ≤ f x}) (hint : ∀ x, f x = c → I.IsInteriorPoint x) :
    closure {x | c < f x} = {x | c ≤ f x} := by
  refine closure_setOfPred_lt_eq_iff.2 ⟨hclosed, fun x hxc hmax ↦ ?_⟩
  exact isRegularPoint_iff_notMem_criticalPoints.1 (hreg.isRegularPoint hxc)
    (IsLocalMax.mem_criticalPoints hmax (hint x hxc))

/-- **The frontier of a regular sublevel is the level.** On a boundaryless manifold, the frontier
of the sublevel `{f ≤ c}` of a continuous function at a regular value `c` is the level
`f⁻¹(c)`. -/
theorem IsRegularValue.frontier_setOfPred_le (hreg : IsRegularValue I 𝓘(ℝ) f c)
    (hf : Continuous f) : frontier {x | f x ≤ c} = {x | f x = c} := by
  rw [frontier, (isClosed_le hf continuous_const).closure_eq, hreg.interior_setOfPred_le hf]
  ext x
  simp only [Set.mem_sdiff, mem_ofPred, not_lt, le_antisymm_iff]

end Topology

variable [I.Boundaryless] [FiniteDimensional ℝ E] [IsManifold I 1 M]
  {f : M → ℝ} {a : ℝ}

/-- A preconnected regular sublevel of a `C¹` function on a finite-dimensional boundaryless
`C¹` manifold has preconnected ambient interior. -/
theorem IsRegularValue.isPreconnected_interior_setOfPred_le
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) 1 f)
    (hD : IsPreconnected {x | f x ≤ a}) :
    IsPreconnected (interior {x | f x ≤ a}) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton H := I.injective.subsingleton
    have : DiscreteTopology M := ChartedSpace.discreteTopology H M
    simpa only [(isOpen_discrete _).interior_eq] using hD
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
      (ne_of_gt (finrank_pos (R := ℝ) (M := E)))
    let D := {x | f x ≤ a}
    let : ChartedSpace (EuclideanHalfSpace (d + 1)) D :=
      scalarRegularSublevelChartedSpace hf hreg hd
    have : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp hD
    have hi := (𝓡∂ (d + 1)).isPreconnected_interior_of_finiteDimensional (M := D)
    have himage : (Subtype.val : D → M) '' (𝓡∂ (d + 1)).interior D = {x | f x < a} := by
      rw [interior_scalarRegularSublevel hreg hd (by simp) hf]
      rw [← preimage_ofPred_eq (f := (Subtype.val : D → M)) (p := fun x ↦ f x < a),
        image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left]
      exact fun _ hx ↦ (mem_ofPred_eq.mp hx).le
    rw [hreg.interior_setOfPred_le hf.continuous, ← himage]
    exact hi.image _ continuous_subtypeVal.continuousOn

omit [IsManifold I 1 M] in
/-- A regular sublevel of a `C¹` function on a finite-dimensional boundaryless manifold
is locally connected, including in dimension zero. -/
theorem IsRegularValue.locallyConnectedSpace_setOfPred_le
    (hreg : IsRegularValue I 𝓘(ℝ) f a) (hf : ContMDiff I 𝓘(ℝ) 1 f) :
    LocallyConnectedSpace {x | f x ≤ a} := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have : Subsingleton H := I.injective.subsingleton
    have : DiscreteTopology M := ChartedSpace.discreteTopology H M
    infer_instance
  · obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero
      (ne_of_gt (finrank_pos (R := ℝ) (M := E)))
    let : ChartedSpace (EuclideanHalfSpace (d + 1)) {x | f x ≤ a} :=
      scalarRegularSublevelChartedSpace hf hreg hd
    exact ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace (d + 1)) _

end TauCeti
