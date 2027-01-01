/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.Collar.Local
import TauCeti.Geometry.Manifold.Boundary.HalfSpaceChart
import TauCeti.Topology.OpenPartialHomeomorph.Constructions

/-!
# The part of a topological manifold over an interval

Let `p : M → ℝ` be a continuous function on a topological space, and let `a < b`. If every point of
`M` over `(a, b)` has a chart with values in `ℝⁿ⁺¹`, and every point `x` over `a` or `b` has a chart
whose zeroth coordinate is `p - p x`, then the part `p⁻¹([a, b])` of `M` is a topological manifold
with boundary, whose boundary consists of the points over `a` and `b`
(`TauCeti.exists_chartedSpace_euclideanHalfSpace_boundary_eq_of_range_eq_preimage_Icc`).

For a smooth function on a smooth manifold and regular values `a`, `b` this is
`TauCeti.boundary_scalarRegularBand`. Here there is no smooth structure: that `a` and `b` are
regular values is replaced by charts in which `p` is a coordinate. Such charts occur for the spaces
of pairs `(p, u)` of a parameter and a solution of an equation depending on it, for instance in
Floer theory, where the implicit function theorem gives the charts one at a time.

## References

* J. Milnor, *Topology from the Differentiable Viewpoint*, University Press of Virginia, 1965, §2
  (Lemma 3: the part of a manifold where a function is nonnegative).
-/

public section

open Function Set Topology
open scoped Manifold

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {p : M → ℝ} {a b : ℝ}

/-- **A point at an end of the interval.** Suppose that `q x = 0` and that near `x` the set `s` is
`{w | 0 ≤ q w}`. Then a chart of `M` at `x` whose zeroth coordinate is `q` restricts to a half-space
chart of `s` in which `x` is at height zero. -/
private theorem exists_halfSpaceChart_of_apply_zero_eq {s : Set M} {x : M} (hx : x ∈ s) {q : M → ℝ}
    (hq : q x = 0) {U : Set M} (hU : IsOpen U) (hxU : x ∈ U) (hs : ∀ w ∈ U, w ∈ s ↔ 0 ≤ q w)
    {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))} (hxe : x ∈ e.source)
    (he : ∀ w ∈ e.source, e w 0 = q w) :
    ∃ c : OpenPartialHomeomorph s (EuclideanHalfSpace (n + 1)),
      ⟨x, hx⟩ ∈ c.source ∧ (c ⟨x, hx⟩).val 0 = 0 := by
  have hmem : ∀ w ∈ (e.restrOpen U hU).source, w ∈ s ↔ 0 ≤ e.restrOpen U hU w 0 := fun w hw ↦ by
    rw [e.restrOpen_source] at hw
    rw [hs w hw.2, ← he w hw.1, e.coe_restrOpen]
  have hxs : x ∈ (e.restrOpen U hU).source := by
    rw [e.restrOpen_source]
    exact ⟨hxe, hxU⟩
  refine ⟨(e.restrOpen U hU).halfSpaceChart hmem ⟨x, hx⟩, by simpa using hxs, ?_⟩
  rw [OpenPartialHomeomorph.coe_halfSpaceChart_apply hmem _ hxs, e.coe_restrOpen, he x hxe, hq]

/-- **A point inside the interval.** A chart of `M` at a point `x` that has a neighbourhood
contained in `s` gives a half-space chart of `s` at `x` in which `x` is not at height zero. -/
private theorem exists_halfSpaceChart_of_isOpen_subset {s U : Set M} (hU : IsOpen U) (hUs : U ⊆ s)
    {x : M} (hxU : x ∈ U) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1)))}
    (hxe : x ∈ e.source) :
    ∃ c : OpenPartialHomeomorph s (EuclideanHalfSpace (n + 1)),
      ⟨x, hUs hxU⟩ ∈ c.source ∧ (c ⟨x, hUs hxU⟩).val 0 ≠ 0 := by
  let j := (EuclideanHalfSpace.isOpenEmbedding_interiorEmbedding n).toOpenPartialHomeomorph
  have hs : ∀ z ∈ (e.restrOpen U hU).target, (e.restrOpen U hU).symm z ∈ s := fun z hz ↦ by
    have h := (e.restrOpen U hU).map_target hz
    rw [e.restrOpen_source] at h
    exact hUs h.2
  let c := (e.restrOpen U hU).subtypeCoord s ⟨⟨x, hUs hxU⟩⟩ id id (fun {z} hz ↦ hs z hz)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) continuous_id continuousOn_id
  refine ⟨c.trans j, ?_, ?_⟩
  · have hxc : x ∈ (e.restrOpen U hU).source := by
      rw [e.restrOpen_source]
      exact ⟨hxe, hxU⟩
    have hcs : c.source = Subtype.val ⁻¹' (e.restrOpen U hU).source :=
      OpenPartialHomeomorph.subtypeCoord_source ..
    rw [OpenPartialHomeomorph.trans_source, hcs]
    exact ⟨hxc, by simp [j]⟩
  · simp [c, j]

/-- **The part of a topological manifold over an interval is a manifold with boundary.** Let
`p : M → ℝ` be continuous and `a < b`, and suppose that every point of `M` over `[a, b]` has a chart
with values in `ℝⁿ⁺¹`, which for the points `x` with `p x = a` or `p x = b` can be chosen with
zeroth coordinate `p - p x`. If `j : X → M` is an embedding with range `p⁻¹([a, b])`, then `X` has
an atlas modelled on the half-space whose boundary consists of the points over `a` and `b`. The
atlas is topological: no compatibility of its charts is claimed. -/
theorem exists_chartedSpace_euclideanHalfSpace_boundary_eq_of_range_eq_preimage_Icc {X : Type*}
    [TopologicalSpace X] (hp : Continuous p) (hab : a < b)
    (hM : ∀ x, p x ∈ Ioo a b →
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))), x ∈ e.source)
    (hM' : ∀ x, p x = a ∨ p x = b →
      ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 1))),
        x ∈ e.source ∧ ∀ w ∈ e.source, e w 0 = p w - p x)
    {j : X → M} (hj : IsEmbedding j) (hr : range j = p ⁻¹' Icc a b) :
    ∃ _ : ChartedSpace (EuclideanHalfSpace (n + 1)) X,
      (𝓡∂ (n + 1)).boundary X = {x | p (j x) = a ∨ p (j x) = b} := by
  refine exists_chartedSpace_euclideanHalfSpace_boundary_eq fun x ↦ ?_
  have hx : j x ∈ range j := mem_range_self x
  -- It is enough to find charts of the range of `j`.
  suffices h : ∃ c : OpenPartialHomeomorph (range j) (EuclideanHalfSpace (n + 1)),
      ⟨j x, hx⟩ ∈ c.source ∧ ((c ⟨j x, hx⟩).val 0 = 0 ↔ p (j x) = a ∨ p (j x) = b) by
    obtain ⟨c, hc, hc0⟩ := h
    exact ⟨hj.toHomeomorph.toOpenPartialHomeomorph.trans c, ⟨mem_univ _, hc⟩, hc0⟩
  have hmem (w : M) : w ∈ range j ↔ a ≤ p w ∧ p w ≤ b := by rw [hr, mem_preimage, mem_Icc]
  obtain ⟨ha, hb⟩ := (hmem _).1 hx
  obtain ha | ha := ha.eq_or_lt
  · obtain ⟨e, hxe, he⟩ := hM' (j x) (.inl ha.symm)
    obtain ⟨c, hc, hc0⟩ := exists_halfSpaceChart_of_apply_zero_eq hx (q := fun w ↦ p w - p (j x))
      (sub_self _) (isOpen_Iio.preimage hp) (show p (j x) < b by rwa [← ha])
      (fun w (hw : p w < b) ↦ by rw [hmem, sub_nonneg, ← ha, and_iff_left hw.le]) hxe he
    exact ⟨c, hc, iff_of_true hc0 (.inl ha.symm)⟩
  obtain hb | hb := hb.eq_or_lt
  · obtain ⟨e, hxe, he⟩ := hM' (j x) (.inr hb)
    obtain ⟨c, hc, hc0⟩ := exists_halfSpaceChart_of_apply_zero_eq hx
      (q := fun w ↦ -(p w - p (j x))) (by simp) (isOpen_Ioi.preimage hp) ha
      (fun w (hw : a < p w) ↦ by
        rw [hmem, neg_nonneg, sub_nonpos, hb, and_iff_right hw.le])
      (e := e.transHomeomorph (Homeomorph.neg _)) (by simpa using hxe)
      (fun w hw ↦ by simp [he w (by simpa using hw)])
    exact ⟨c, hc, iff_of_true hc0 (.inr hb)⟩
  · obtain ⟨e, hxe⟩ := hM (j x) ⟨ha, hb⟩
    obtain ⟨c, hc, hc0⟩ := exists_halfSpaceChart_of_isOpen_subset
      (isOpen_Ioo.preimage hp) (fun w hw ↦ (hmem w).2 ⟨hw.1.le, hw.2.le⟩) ⟨ha, hb⟩ hxe
    exact ⟨c, hc, iff_of_false hc0 (by rintro (h | h) <;> linarith)⟩

end TauCeti
