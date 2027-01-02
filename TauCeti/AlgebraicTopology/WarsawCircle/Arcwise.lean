/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.WarsawCircle.Basic
public import TauCeti.Topology.Arc.Basic
import Mathlib.Analysis.Convex.PathConnected
import TauCeti.Topology.Connected.Arcwise
import TauCeti.Topology.Homotopy.Path
import TauCeti.Topology.Path.Order
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Arcs in the Warsaw circle and in the closed topologist's sine curve

A path-connected Hausdorff space is arcwise connected (`PathConnectedSpace.exists_injective_path`),
and a locally path-connected one has arbitrarily small open arcwise connected neighbourhoods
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
ends are. Since the graph accumulates at every point of the limit segment, every path-connected
neighbourhood of such a point contains the closing arc too.

## Main results

* `Path.existsUnique_map_warsawCircleOfHalfLine`: paths lift uniquely to `[0, ∞)`.
* `TauCeti.WarsawCircle.joinedIn_ofHalfLine_iff`: two points are joined in a set exactly when the
  set contains all points with parameters between theirs.
* `TauCeti.WarsawCircle.existsUnique_isArcBetween`: exactly one arc joins two given distinct points.
* `TauCeti.WarsawCircle.preimage_warsawCircleClosingArc_subset_range`: a path from the limit segment
  to the graph contains the closing arc.
* `TauCeti.WarsawCircle.preimage_warsawCircleClosingArc_subset_of_isPathConnected`: a path-connected
  neighbourhood of a point of the limit segment contains the closing arc.
* `TauCeti.not_joinedIn_warsawCircleSineCurve`: no path in the closed sine curve joins the limit
  segment to the graph.
* `TauCeti.WarsawCircle.not_forall_exists_isOpen_forall_exists_injective_path`: no point of the
  limit segment has arbitrarily small open arcwise connected neighbourhoods.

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

/-- A path in the Warsaw circle lifts uniquely along `WarsawCircle.ofHalfLine` to a path in `[0, ∞)`
between the parameters of its ends. -/
theorem _root_.Path.existsUnique_map_warsawCircleOfHalfLine
    (γ : Path (ofHalfLine s) (ofHalfLine t)) :
    ∃! δ : Path s t, δ.map ofHalfLine.continuous = γ := by
  have h (r : unitInterval) := ofHalfLine_liftOfHalfLine_apply γ.toContinuousMap r
  refine ⟨⟨liftOfHalfLine γ.toContinuousMap, ofHalfLine_injective ((h 0).trans γ.source),
    ofHalfLine_injective ((h 1).trans γ.target)⟩, Path.ext (funext h), fun δ hδ ↦ ?_⟩
  ext r
  exact congrArg _ (ofHalfLine_injective ((DFunLike.congr_fun hδ r).trans (h r).symm))

/-- A path in the Warsaw circle passes through every point whose parameter lies between those of its
ends. -/
theorem _root_.Path.image_warsawCircleOfHalfLine_uIcc_subset_range
    (γ : Path (ofHalfLine s) (ofHalfLine t)) :
    ofHalfLine '' uIcc s t ⊆ range γ := by
  obtain ⟨δ, rfl, -⟩ := γ.existsUnique_map_warsawCircleOfHalfLine
  rw [Path.map_coe, range_comp]
  exact image_mono δ.uIcc_subset_range

/-- An arc in the Warsaw circle consists of the points whose parameters lie between those of its
ends. -/
theorem range_eq_image_uIcc_of_injective {γ : Path (ofHalfLine s) (ofHalfLine t)}
    (hγ : Injective γ) : range γ = ofHalfLine '' uIcc s t := by
  obtain ⟨δ, rfl, -⟩ := γ.existsUnique_map_warsawCircleOfHalfLine
  rw [Path.map_coe] at hγ ⊢
  rw [range_comp, Path.range_eq_uIcc_of_injective hγ.of_comp]

/-- Two points of the Warsaw circle are joined by a path in a set exactly when the set contains
every point whose parameter lies between theirs. -/
theorem joinedIn_ofHalfLine_iff {F : Set WarsawCircle} :
    JoinedIn F (ofHalfLine s) (ofHalfLine t) ↔ ofHalfLine '' uIcc s t ⊆ F := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ γ.image_warsawCircleOfHalfLine_uIcc_subset_range.trans
    (range_subset_iff.2 hγ), fun h ↦ ?_⟩
  have : PathConnectedSpace (Ici (0 : ℝ)) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Ici 0).isPathConnected nonempty_Ici)
  exact (((PathConnectedSpace.joined s t).joinedIn_iff_uIcc_subset.2 Subset.rfl).map
    ofHalfLine.continuous.continuousOn).mono h

/-- **The Warsaw circle is uniquely arcwise connected**: exactly one subset is an arc between two
given distinct points. -/
theorem existsUnique_isArcBetween (hpq : p ≠ q) : ∃! A : Set WarsawCircle, IsArcBetween p q A := by
  obtain ⟨s, rfl⟩ := ofHalfLine_surjective p
  obtain ⟨t, rfl⟩ := ofHalfLine_surjective q
  obtain ⟨γ, hγ⟩ := PathConnectedSpace.exists_injective_path hpq
  refine ⟨range γ, isArcBetween_range hγ, fun A hA ↦ ?_⟩
  obtain ⟨δ, hδ, rfl⟩ := isArcBetween_iff.1 hA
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
  exact γ.image_warsawCircleOfHalfLine_uIcc_subset_range
    (mem_image_of_mem _ (Icc_subset_uIcc ⟨hs.trans hr.1, hr.2.trans ht⟩))

/-- Every path-connected neighbourhood, open or not, of a point of the limit segment contains the
whole closing arc. So a neighbourhood of such a point that misses a point of the closing arc is not
path-connected. -/
theorem preimage_warsawCircleClosingArc_subset_of_isPathConnected
    (hp : (p : ℝ × ℝ) ∈ warsawCircleLimitSegment) {V : Set WarsawCircle} (hV : V ∈ 𝓝 p)
    (h : IsPathConnected V) : (↑) ⁻¹' warsawCircleClosingArc ⊆ V := by
  obtain ⟨q, hqV, hq⟩ := exists_mem_warsawCircleSineGraph_of_mem_nhds hp hV
  obtain ⟨γ, hγ⟩ := h.joinedIn p (mem_of_mem_nhds hV) q hqV
  exact (preimage_warsawCircleClosingArc_subset_range hp hq γ).trans (range_subset_iff.2 hγ)

/-- **The Warsaw circle is not locally arcwise connected** at any point of the limit segment: the
conclusion of `LocallyPathConnectedSpace.exists_isOpen_forall_exists_injective_path` fails there,
although the space is compact, Hausdorff and path-connected. -/
theorem not_forall_exists_isOpen_forall_exists_injective_path
    (hp : (p : ℝ × ℝ) ∈ warsawCircleLimitSegment) :
    ¬ ∀ U ∈ 𝓝 p, ∃ V : Set WarsawCircle, IsOpen V ∧ p ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, ∀ z ∈ V, y ≠ z →
      ∃ γ : Path y z, Injective γ ∧ range γ ⊆ V := by
  intro h
  -- A path-connected neighbourhood of `p` cannot omit the corner `(0, -2)` of the closing arc.
  have hc : ((0, -2) : ℝ × ℝ) ∈ warsawCircleClosingArc := by simp
  let c : WarsawCircle := ⟨(0, -2), warsawCircleClosingArc_subset_warsawCircleSet hc⟩
  have hpc : p ≠ c := by
    rintro rfl
    norm_num [c] at hp
  obtain ⟨V, hV, hpV, hVc, harc⟩ := h {c}ᶜ (compl_singleton_mem_nhds hpc)
  have hVp : IsPathConnected V := ⟨p, hpV, fun {q} hqV ↦ by
    rcases eq_or_ne p q with rfl | hpq
    · exact JoinedIn.refl hpV
    · obtain ⟨γ, -, hγ⟩ := harc p hpV q hqV hpq
      exact ⟨γ, range_subset_iff.1 hγ⟩⟩
  have hcV : c ∈ V :=
    preimage_warsawCircleClosingArc_subset_of_isPathConnected hp (hV.mem_nhds hpV) hVp hc
  simpa using hVc hcV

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
    γ.codRestrict fun r ↦ hsub (hγ r)
  have hc : ((0, -2) : ℝ × ℝ) ∈ warsawCircleClosingArc := by simp
  obtain ⟨r, hr⟩ := WarsawCircle.preimage_warsawCircleClosingArc_subset_range hp hq δ
    (a := ⟨_, warsawCircleClosingArc_subset_warsawCircleSet hc⟩) hc
  have hr' : γ r = (0, -2) := by simpa [δ] using congrArg Subtype.val hr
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
