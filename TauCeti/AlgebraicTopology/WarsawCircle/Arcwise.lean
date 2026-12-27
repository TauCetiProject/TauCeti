/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.WarsawCircle.Basic
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.Connected.Arcwise
import TauCeti.Topology.Path.Order
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Arcs in the Warsaw circle and in the closed topologist's sine curve

A path-connected Hausdorff space is arcwise connected (`PathConnectedSpace.exists_injective_path`),
and a locally path-connected one has arbitrarily small arcwise connected neighbourhoods
(`LocallyPathConnectedSpace.exists_isOpen_forall_exists_injective_path`). The Warsaw circle and the
closed topologist's sine curve inside it show what these hypotheses exclude:

* the closed sine curve is compact and connected, but no path in it joins a point of the limit
  segment to a point of the oscillating graph, so connectedness cannot replace path-connectedness in
  the first statement;
* the Warsaw circle is compact, Hausdorff and path-connected, hence arcwise connected, but the
  second statement fails at every point of the limit segment.

The reason is a description of all paths and arcs in the Warsaw circle. Paths lift along the
continuous bijection `WarsawCircle.ofHalfLine` from `[0, ∞)`, so a path from the point of parameter
`s` to the point of parameter `t` passes through all points with parameters between `s` and `t`, and
an injective one through no others. In particular exactly one arc joins two given distinct points,
and a path from the limit segment to the graph contains the whole closing arc, however close its
ends are.

## Main results

* `TauCeti.WarsawCircle.existsUnique_path_map_ofHalfLine`: paths lift uniquely to `[0, ∞)`.
* `TauCeti.WarsawCircle.joinedIn_ofHalfLine_iff`: two points are joined in a set exactly when the
  set contains all points with parameters between theirs.
* `TauCeti.WarsawCircle.existsUnique_arc`: exactly one arc joins two given distinct points.
* `TauCeti.WarsawCircle.preimage_warsawCircleClosingArc_subset_range`: a path from the limit segment
  to the graph contains the closing arc.
* `TauCeti.not_joinedIn_warsawCircleSineCurve`: no path in the closed sine curve joins the limit
  segment to the graph.
* `TauCeti.WarsawCircle.not_forall_exists_isOpen_forall_exists_injective_path`: no point of the
  limit segment has arbitrarily small arcwise connected neighbourhoods.

## References

* S. Willard, *General Topology*, Addison-Wesley, 1970, Section 31.
* D. Bolla and D. Loeffler, `Counterexamples.TopologistsSineCurve` in the Mathlib repository, which
  proves that the closure of the graph of `sin x⁻¹` over all of `(0, ∞)` is connected and not
  path-connected.
-/

public section

open Function Set Topology

namespace TauCeti

namespace WarsawCircle

variable {s t : Ici (0 : ℝ)} {p q : WarsawCircle}

/-! ### Paths and arcs -/

/-- A path in the Warsaw circle lifts uniquely along `ofHalfLine` to a path in `[0, ∞)` between the
parameters of its ends. -/
theorem existsUnique_path_map_ofHalfLine (γ : Path (ofHalfLine s) (ofHalfLine t)) :
    ∃! δ : Path s t, δ.map ofHalfLine.continuous = γ := by
  have h (r : unitInterval) := ofHalfLine_liftOfHalfLine_apply γ.toContinuousMap r
  refine ⟨⟨liftOfHalfLine γ.toContinuousMap, ofHalfLine_injective ((h 0).trans γ.source),
    ofHalfLine_injective ((h 1).trans γ.target)⟩, Path.ext (funext h), fun δ hδ ↦ ?_⟩
  ext r
  exact congrArg _ (ofHalfLine_injective ((DFunLike.congr_fun hδ r).trans (h r).symm))

/-- A path in the Warsaw circle passes through every point whose parameter lies between those of its
ends. -/
theorem image_uIcc_subset_range (γ : Path (ofHalfLine s) (ofHalfLine t)) :
    ofHalfLine '' uIcc s t ⊆ range γ := by
  obtain ⟨δ, rfl, -⟩ := existsUnique_path_map_ofHalfLine γ
  rw [Path.map_coe, range_comp]
  exact image_mono δ.uIcc_subset_range

/-- An arc in the Warsaw circle consists of the points whose parameters lie between those of its
ends. -/
theorem range_eq_image_uIcc_of_injective {γ : Path (ofHalfLine s) (ofHalfLine t)}
    (hγ : Injective γ) : range γ = ofHalfLine '' uIcc s t := by
  obtain ⟨δ, rfl, -⟩ := existsUnique_path_map_ofHalfLine γ
  rw [Path.map_coe] at hγ ⊢
  rw [range_comp, Path.range_eq_uIcc_of_injective hγ.of_comp]

/-- Two points of the Warsaw circle are joined by a path in a set exactly when the set contains
every point whose parameter lies between theirs. -/
theorem joinedIn_ofHalfLine_iff {F : Set WarsawCircle} :
    JoinedIn F (ofHalfLine s) (ofHalfLine t) ↔ ofHalfLine '' uIcc s t ⊆ F := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ (image_uIcc_subset_range γ).trans (range_subset_iff.2 hγ), fun h ↦ ?_⟩
  have : PathConnectedSpace (Ici (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ici 0).isPathConnected nonempty_Ici)
  exact ((joinedIn_iff_uIcc_subset.2 Subset.rfl).map
    ofHalfLine.continuous.continuousOn).mono h

/-- **The Warsaw circle is uniquely arcwise connected**: exactly one subset is the range of an
injective path between two given distinct points. -/
theorem existsUnique_arc (hpq : p ≠ q) :
    ∃! A : Set WarsawCircle, ∃ γ : Path p q, Injective γ ∧ range γ = A := by
  obtain ⟨s, rfl⟩ := ofHalfLine_surjective p
  obtain ⟨t, rfl⟩ := ofHalfLine_surjective q
  obtain ⟨γ, hγ⟩ := PathConnectedSpace.exists_injective_path hpq
  refine ⟨range γ, ⟨γ, hγ, rfl⟩, ?_⟩
  rintro _ ⟨δ, hδ, rfl⟩
  rw [range_eq_image_uIcc_of_injective hδ, range_eq_image_uIcc_of_injective hγ]

/-! ### Failure of local arcwise connectedness -/

/-- Every path in the Warsaw circle from a point of the limit segment to a point of the oscillating
graph traverses the whole closing arc, however close its ends are. -/
theorem preimage_warsawCircleClosingArc_subset_range (hp : (p : ℝ × ℝ) ∈ warsawCircleLimitSegment)
    (hq : (q : ℝ × ℝ) ∈ warsawCircleSineGraph) (γ : Path p q) :
    (↑) ⁻¹' warsawCircleClosingArc ⊆ range γ := by
  obtain ⟨s, rfl⟩ := ofHalfLine_surjective p
  obtain ⟨t, rfl⟩ := ofHalfLine_surjective q
  intro w hw
  obtain ⟨r, rfl⟩ := ofHalfLine_surjective w
  have hs := coe_ofHalfLine_mem_warsawCircleLimitSegment_iff.1 hp
  have ht := coe_ofHalfLine_mem_warsawCircleSineGraph_iff.1 hq
  have hr := coe_ofHalfLine_mem_warsawCircleClosingArc_iff.1 hw
  exact image_uIcc_subset_range γ
    (mem_image_of_mem _ (Icc_subset_uIcc ⟨hs.trans hr.1, hr.2.trans ht⟩))

/-- Every neighbourhood of a point of the limit segment contains points of the oscillating graph. -/
theorem exists_mem_warsawCircleSineGraph_of_mem_nhds
    (hp : (p : ℝ × ℝ) ∈ warsawCircleLimitSegment) {V : Set WarsawCircle} (hV : V ∈ 𝓝 p) :
    ∃ q ∈ V, (q : ℝ × ℝ) ∈ warsawCircleSineGraph := by
  obtain ⟨W, hW, hWV⟩ := mem_nhds_subtype _ _ _ |>.1 hV
  have hcl : (p : ℝ × ℝ) ∈ closure warsawCircleSineGraph :=
    closure_warsawCircleSineGraph ▸ warsawCircleLimitSegment_subset_warsawCircleSineCurve hp
  obtain ⟨x, hxW, hx⟩ := mem_closure_iff_nhds.1 hcl W hW
  exact ⟨⟨x, warsawCircleSineCurve_subset_warsawCircleSet
    (warsawCircleSineGraph_subset_warsawCircleSineCurve hx)⟩, hWV hxW, hx⟩

/-- **The Warsaw circle is not locally arcwise connected** at any point of the limit segment: the
conclusion of `LocallyPathConnectedSpace.exists_isOpen_forall_exists_injective_path` fails there,
although the space is compact, Hausdorff and path-connected. -/
theorem not_forall_exists_isOpen_forall_exists_injective_path
    (hp : (p : ℝ × ℝ) ∈ warsawCircleLimitSegment) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V : Set WarsawCircle, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, ∀ z ∈ V, y ≠ z →
      ∃ γ : Path y z, Injective γ ∧ range γ ⊆ V := by
  intro h
  have hp1 : (p : ℝ × ℝ).1 < 1 := by simp [(mem_warsawCircleLimitSegment_iff.1 hp).1]
  obtain ⟨V, hV, hpV, hVU, harc⟩ := h oscillationOpen
    (isOpen_oscillationOpen.mem_nhds (mem_oscillationOpen_of_mem_warsawCircleSineCurve
      (warsawCircleLimitSegment_subset_warsawCircleSineCurve hp) hp1))
  obtain ⟨q, hqV, hq⟩ := exists_mem_warsawCircleSineGraph_of_mem_nhds hp (hV.mem_nhds hpV)
  have hq0 := (mem_warsawCircleSineGraph_iff.1 hq).1.1
  have hp0 := (mem_warsawCircleLimitSegment_iff.1 hp).1
  obtain ⟨γ, -, hγ⟩ := harc p hpV q hqV (by rintro rfl; exact hq0.ne' hp0)
  exact not_joinedIn_oscillationOpen hp0 hq0 ⟨γ, range_subset_iff.1 (hγ.trans hVU)⟩

end WarsawCircle

/-! ### The closed topologist's sine curve -/

/-- No path in the closed topologist's sine curve joins a point of the limit segment to a point of
the oscillating graph. -/
theorem not_joinedIn_warsawCircleSineCurve {p q : ℝ × ℝ} (hp : p ∈ warsawCircleLimitSegment)
    (hq : q ∈ warsawCircleSineGraph) : ¬ JoinedIn warsawCircleSineCurve p q := by
  rintro ⟨γ, hγ⟩
  have hsub := warsawCircleSineCurve_subset_warsawCircleSet
  -- The same path in the Warsaw circle would pass through `(0, -2)`.
  let δ : Path (⟨p, hsub (warsawCircleLimitSegment_subset_warsawCircleSineCurve hp)⟩ : WarsawCircle)
      ⟨q, hsub (warsawCircleSineGraph_subset_warsawCircleSineCurve hq)⟩ :=
    { toFun r := ⟨γ r, hsub (hγ r)⟩
      continuous_toFun := by fun_prop
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  have hc : ((0, -2) : ℝ × ℝ) ∈ warsawCircleClosingArc := by simp
  obtain ⟨r, hr⟩ := WarsawCircle.preimage_warsawCircleClosingArc_subset_range hp hq δ
    (a := ⟨_, warsawCircleClosingArc_subset_warsawCircleSet hc⟩) hc
  have hr' : γ r = (0, -2) := congrArg Subtype.val hr
  have hs : ((0, -2) : ℝ × ℝ) ∈ warsawCircleSineCurve := hr' ▸ hγ r
  simpa using warsawCircleSineCurve_inter_warsawCircleClosingArc.subset ⟨hs, hc⟩

/-- **The closed topologist's sine curve is not path-connected**, although it is compact
(`TauCeti.isCompact_warsawCircleSineCurve`) and connected
(`TauCeti.isConnected_warsawCircleSineCurve`). So connectedness cannot replace path-connectedness in
`PathConnectedSpace.exists_injective_path`. -/
theorem not_isPathConnected_warsawCircleSineCurve : ¬ IsPathConnected warsawCircleSineCurve :=
  fun h ↦
    have h₀ : ((0, 0) : ℝ × ℝ) ∈ warsawCircleLimitSegment := by simp
    have h₁ : ((1, Real.sin 1) : ℝ × ℝ) ∈ warsawCircleSineGraph := by simp
    not_joinedIn_warsawCircleSineCurve h₀ h₁ (h.joinedIn _
      (warsawCircleLimitSegment_subset_warsawCircleSineCurve h₀) _
      (warsawCircleSineGraph_subset_warsawCircleSineCurve h₁))

end TauCeti
