/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import TauCeti.Topology.Instances.Real.RegularOpen

/-!
# Sets of locally finite perimeter on the line are unions of intervals

Let `Ω ⊆ ℝ` be open and let `s ⊆ ℝ` be a null-measurable set of locally finite perimeter in `Ω`.
Then `s ∩ Ω` agrees almost everywhere with `W ∩ Ω` for an open set `W ⊆ ℝ` whose connected
components, open intervals, have pairwise disjoint closures, and whose frontier in `Ω`, the set of
endpoints of these intervals lying in `Ω`, is the essential boundary `∂ᵉs ∩ Ω`, a locally finite
subset of `Ω` (`TauCeti.Real.exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter`).

## Proof

The essential boundary meets every compact subset of `Ω` in finitely many points
(`TauCeti.Real.finite_essentialBoundary_inter_of_perimeter_ne_top`), so every point of `Ω` off
`∂ᵉs` has a ball in `Ω` without essential boundary points, on which `s` is null or conull
(`TauCeti.Real.measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero`); such a ball lies in the
essential interior or in the essential exterior of `s`
(`TauCeti.Real.ball_subset_essentialInterior_or_essentialExterior`). Hence `W₀ = Ω ∩ ∂ⁱs`, the
points of `Ω` of density one, is open, and it agrees almost everywhere with `s ∩ Ω` by Lebesgue's
density theorem. Two intervals of `W₀` may share an endpoint outside `Ω`; the regularization
`W = interior (closure W₀)` merges them, adds to `W₀` only points of `∂ᵉs` inside `Ω`, and is a
regular open set, whose components have pairwise disjoint closures
(`TauCeti.Real.disjoint_closure_connectedComponentIn`).

## Main results

* `TauCeti.Real.finite_essentialBoundary_inter_of_locallyFinite_perimeter`: the essential boundary
  of a set of locally finite perimeter in `Ω` meets each compact subset of `Ω` in a finite set.
* `TauCeti.Real.isOpen_essentialInterior_inter_of_locallyFinite_perimeter`: its points of density
  one in `Ω` form an open set.
* `TauCeti.Real.frontier_interior_closure_essentialInterior_inter_of_locallyFinite_perimeter`: the
  frontier in `Ω` of the regularization of this open set is `∂ᵉs ∩ Ω`.
* `TauCeti.Real.exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter`: the structure statement.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (sets of finite perimeter in one variable).
* A. Cianchi, N. Fusco, F. Maggi, A. Pratelli, *On the isoperimetric deficit in Gauss space*,
  Amer. J. Math. (2011) (the one-dimensional characterization of sets of finite perimeter).
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal

namespace TauCeti.Real

variable {s : Set ℝ} {Ω : Opens ℝ}

/-- **Locally finite essential boundary.** If `s` has locally finite perimeter in `Ω`, the
essential boundary of `s` meets every compact subset of `Ω` in finitely many points. -/
theorem finite_essentialBoundary_inter_of_locallyFinite_perimeter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞)
    {K : Set ℝ} (hK : IsCompact K) (hKΩ : K ⊆ Ω) :
    (essentialBoundary volume s ∩ K).Finite := by
  obtain ⟨U, hKU, hU⟩ := hfin K hK hKΩ
  exact (finite_essentialBoundary_inter_of_perimeter_ne_top hs hU).subset
    (inter_subset_inter_right _ hKU)

/-- Every point of `Ω` off the essential boundary of a set of locally finite perimeter in `Ω` has a
ball in `Ω` that lies in the points of `Ω` of density one or misses their closure. -/
private theorem exists_ball_subset_or_disjoint (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞)
    {x : ℝ} (hxΩ : x ∈ Ω) (hx : x ∉ essentialBoundary volume s) :
    ∃ ε > 0, ball x ε ⊆ Ω ∧ (ball x ε ⊆ essentialInterior volume s ∩ Ω ∨
      Disjoint (ball x ε) (closure (essentialInterior volume s ∩ Ω))) := by
  obtain ⟨U, hxU, hU⟩ := hfin {x} isCompact_singleton (singleton_subset_iff.2 hxΩ)
  have hF := finite_essentialBoundary_inter_of_perimeter_ne_top hs hU
  have hV : IsOpen (((U : Set ℝ) ∩ Ω) \ (essentialBoundary volume s ∩ U)) :=
    (U.isOpen.inter Ω.isOpen).sdiff hF.isClosed
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV x
    ⟨⟨singleton_subset_iff.1 hxU, hxΩ⟩, fun h => hx h.1⟩
  have hεΩ : ball x ε ⊆ Ω := fun y hy => (hεV hy).1.2
  refine ⟨ε, hε, hεΩ, ?_⟩
  rcases ball_subset_essentialInterior_or_essentialExterior hs
    (fun y hy hyE => (hεV hy).2 ⟨hyE, (hεV hy).1.1⟩) with h | h
  · exact Or.inl (subset_inter h hεΩ)
  · refine Or.inr (Disjoint.closure_right (disjoint_left.2 fun y hy hyW => ?_) isOpen_ball)
    exact disjoint_left.1 disjoint_essentialInterior_essentialExterior hyW.1 (h hy)

/-- **The points of density one form an open set.** If `s` has locally finite perimeter in `Ω`,
the points of `Ω` at which `s` has density one form an open set. -/
theorem isOpen_essentialInterior_inter_of_locallyFinite_perimeter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    IsOpen (essentialInterior volume s ∩ Ω) := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  obtain ⟨ε, hε, -, h | h⟩ :=
    exists_ball_subset_or_disjoint hs hfin hx.2 fun h => (mem_essentialBoundary.1 h).1 hx.1
  · exact ⟨ε, hε, h⟩
  · exact absurd (subset_closure hx) (disjoint_left.1 h (mem_ball_self hε))

/-- The regularization `interior (closure (∂ⁱs ∩ Ω))` adds to the points of `Ω` of density one
only points of the essential boundary. -/
private theorem interior_closure_inter_subset (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    interior (closure (essentialInterior volume s ∩ Ω)) ∩ Ω ⊆
      (essentialInterior volume s ∩ Ω) ∪ essentialBoundary volume s := by
  rintro x ⟨hxW, hxΩ⟩
  by_cases hxE : x ∈ essentialBoundary volume s
  · exact Or.inr hxE
  obtain ⟨ε, hε, -, h | h⟩ := exists_ball_subset_or_disjoint hs hfin hxΩ hxE
  · exact Or.inl (h (mem_ball_self hε))
  · exact absurd (interior_subset hxW) (disjoint_left.1 h (mem_ball_self hε))

/-- **The endpoints of the regularized intervals.** If `s` has locally finite perimeter in `Ω`,
the frontier in `Ω` of the regularization `interior (closure (∂ⁱs ∩ Ω))` of the points of `Ω` of
density one is the essential boundary `∂ᵉs ∩ Ω`. -/
theorem frontier_interior_closure_essentialInterior_inter_of_locallyFinite_perimeter
    (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    frontier (interior (closure (essentialInterior volume s ∩ Ω))) ∩ Ω =
      essentialBoundary volume s ∩ Ω := by
  set E := essentialBoundary volume s
  set W₀ := essentialInterior volume s ∩ Ω
  set W := interior (closure W₀)
  have hW₀W : W₀ ⊆ W :=
    (isOpen_essentialInterior_inter_of_locallyFinite_perimeter hs hfin).subset_interior_closure
  have hclW : closure W ⊆ closure W₀ := closure_minimal interior_subset isClosed_closure
  ext x
  rw [mem_inter_iff, isOpen_interior.frontier_eq]
  refine ⟨fun ⟨hxf, hxΩ⟩ => ⟨?_, hxΩ⟩, fun ⟨hxE, hxΩ⟩ => ⟨⟨?_, fun hxW => ?_⟩, hxΩ⟩⟩
  · by_contra hxE
    obtain ⟨ε, hε, -, h | h⟩ := exists_ball_subset_or_disjoint hs hfin hxΩ hxE
    · exact hxf.2 (hW₀W (h (mem_ball_self hε)))
    · exact disjoint_left.1 h (mem_ball_self hε) (hclW hxf.1)
  · refine by_contra fun hcl => (mem_essentialBoundary.1 hxE).2 ?_
    refine subset_essentialExterior_of_measure_inter_eq_zero
      (isClosed_closure.isOpen_compl.inter Ω.isOpen)
      (measure_mono_null ?_ (ae_eq_set.1 (essentialInterior_ae_eq hs)).2) ⟨hcl, hxΩ⟩
    rintro y ⟨hys, hycl, hyΩ⟩
    exact ⟨hys, fun hyI => hycl (subset_closure (hW₀W ⟨hyI, hyΩ⟩))⟩
  · refine (mem_essentialBoundary.1 hxE).1 (subset_essentialInterior_of_measure_sdiff_eq_zero
      (isOpen_interior.inter Ω.isOpen) (measure_mono_null ?_ (measure_union_null
        (ae_eq_set.1 (essentialInterior_ae_eq hs)).1 (measure_essentialBoundary hs))) ⟨hxW, hxΩ⟩)
    rintro y ⟨hyWΩ, hys⟩
    rcases interior_closure_inter_subset hs hfin hyWΩ with hy | hy
    · exact Or.inl ⟨hy.1, hys⟩
    · exact Or.inr hy

/-- **Sets of locally finite perimeter on the line are unions of intervals.** Let `s ⊆ ℝ` be
null-measurable with locally finite perimeter in the open set `Ω`. Then there is an open set
`W ⊆ ℝ` such that

* distinct connected components of `W` (open intervals) have disjoint closures;
* the frontier of `W` in `Ω`, the set of endpoints in `Ω` of these intervals, is the essential
  boundary `∂ᵉs ∩ Ω`;
* this set meets every compact subset of `Ω` in finitely many points;
* `s ∩ Ω` agrees almost everywhere with `W ∩ Ω`. -/
theorem exists_isOpen_ae_eq_inter_of_locallyFinite_perimeter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    ∃ W : Set ℝ, IsOpen W ∧
      (∀ x y, connectedComponentIn W x ≠ connectedComponentIn W y →
        Disjoint (closure (connectedComponentIn W x)) (closure (connectedComponentIn W y))) ∧
      frontier W ∩ Ω = essentialBoundary volume s ∩ Ω ∧
      (∀ K, IsCompact K → K ⊆ Ω → (frontier W ∩ K).Finite) ∧
      (s ∩ Ω : Set ℝ) =ᵐ[volume] (W ∩ Ω : Set ℝ) := by
  have hfr := frontier_interior_closure_essentialInterior_inter_of_locallyFinite_perimeter hs hfin
  refine ⟨_, isOpen_interior, fun x y hxy =>
    disjoint_closure_connectedComponentIn interior_closure_idem hxy, hfr, fun K hK hKΩ => ?_, ?_⟩
  · refine (finite_essentialBoundary_inter_of_locallyFinite_perimeter hs hfin hK hKΩ).subset
      fun x hx => ?_
    have : x ∈ frontier (interior (closure (essentialInterior volume s ∩ Ω))) ∩ Ω :=
      ⟨hx.1, hKΩ hx.2⟩
    rw [hfr] at this
    exact ⟨this.1, hx.2⟩
  · refine ((essentialInterior_ae_eq hs).symm.inter (EventuallyEqSet.rfl (s := (Ω : Set ℝ)))).trans
      (ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) measure_empty, measure_mono_null
        (fun y hy => (interior_closure_inter_subset hs hfin hy.1).resolve_left hy.2)
        (measure_essentialBoundary hs)⟩)
    exact absurd ⟨(isOpen_essentialInterior_inter_of_locallyFinite_perimeter hs
      hfin).subset_interior_closure hy.1, hy.1.2⟩ hy.2

end TauCeti.Real
