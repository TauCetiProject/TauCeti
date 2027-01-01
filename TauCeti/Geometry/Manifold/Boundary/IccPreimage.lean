/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Instances.Real
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import TauCeti.Geometry.Manifold.Boundary.Charts
import TauCeti.Geometry.Manifold.Boundary.HalfSpaceChart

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

open Function OpenPartialHomeomorph Set Topology
open scoped Manifold

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] {n : ℕ} {p : M → ℝ} {a b : ℝ}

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
    obtain ⟨c, hc, hc0⟩ := exists_halfSpaceChart_apply_zero_eq hx (q := fun w ↦ p w - p (j x))
      (sub_self _) (isOpen_Iio.preimage hp) (show p (j x) < b by rwa [← ha])
      (fun w (hw : p w < b) ↦ by rw [hmem, sub_nonneg, ← ha, and_iff_left hw.le]) hxe he
    exact ⟨c, hc, iff_of_true hc0 (.inl ha.symm)⟩
  obtain hb | hb := hb.eq_or_lt
  · obtain ⟨e, hxe, he⟩ := hM' (j x) (.inr hb)
    obtain ⟨c, hc, hc0⟩ := exists_halfSpaceChart_apply_zero_eq hx
      (q := fun w ↦ -(p w - p (j x))) (by simp) (isOpen_Ioi.preimage hp) ha
      (fun w (hw : a < p w) ↦ by
        rw [hmem, neg_nonneg, sub_nonpos, hb, and_iff_right hw.le])
      (e := e.transHomeomorph (Homeomorph.neg _)) (by simpa using hxe)
      (fun w hw ↦ by simp [he w (by simpa using hw)])
    exact ⟨c, hc, iff_of_true hc0 (.inr hb)⟩
  · obtain ⟨e, hxe⟩ := hM (j x) ⟨ha, hb⟩
    obtain ⟨c, hc, hc0⟩ := exists_halfSpaceChart_val_ne_zero_of_isOpen_subset
      (isOpen_Ioo.preimage hp) (fun w hw ↦ (hmem w).2 ⟨hw.1.le, hw.2.le⟩) ⟨ha, hb⟩ hxe
    exact ⟨c, hc, iff_of_false hc0 (by rintro (h | h) <;> linarith)⟩

end TauCeti
