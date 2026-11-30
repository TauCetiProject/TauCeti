/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Sets of locally finite perimeter on the line are unions of intervals

Let `Ω ⊆ ℝ` be open and let `s ⊆ ℝ` be a null-measurable set of locally finite perimeter in `Ω`.
Then `s ∩ Ω` agrees almost everywhere with `W ∩ Ω` for an open set `W ⊆ ℝ` whose connected
components, open intervals, have pairwise disjoint closures, and whose frontier in `Ω`, the set of
endpoints of these intervals lying in `Ω`, is the essential boundary `∂ᵉs ∩ Ω`, a locally finite
subset of `Ω` (`TauCeti.Real.exists_isOpen_ae_eq_inter_of_perimeter_ne_top`). This is the
dimension-one structure statement of the geometric measure theory roadmap (§5.2).

## Proof

The essential boundary meets every compact subset of `Ω` in finitely many points
(`TauCeti.Real.finite_essentialBoundary_inter_of_perimeter_ne_top`), so every point of `Ω` off
`∂ᵉs` has a ball in `Ω` without essential boundary points, on which `s` is null or conull
(`TauCeti.Real.measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero`); such a ball lies in the
essential interior or in the essential exterior of `s`. Hence `W₀ = Ω ∩ ∂ⁱs`, the points of `Ω`
of density one, is open, and it agrees almost everywhere with `s ∩ Ω` by Lebesgue's density
theorem. Two intervals of `W₀` may share an endpoint outside `Ω`; the regularization
`W = interior (closure W₀)` merges them, adds to `W₀` only points of `∂ᵉs` inside `Ω`, and is a
regular open set, whose components have pairwise disjoint closures
(`TauCeti.Real.disjoint_closure_connectedComponentIn`).

## Main results

* `TauCeti.subset_essentialInterior_of_measure_sdiff_eq_zero`,
  `TauCeti.subset_essentialExterior_of_measure_inter_eq_zero`: an open set on which `s` is conull
  (null) lies in the essential interior (exterior) of `s`.
* `TauCeti.Real.ball_subset_essentialInterior_or_essentialExterior`: a ball without essential
  boundary points lies in the essential interior or in the essential exterior.
* `TauCeti.Real.disjoint_closure_connectedComponentIn`: distinct components of a regular open
  subset of `ℝ` have disjoint closures.
* `TauCeti.Real.finite_essentialBoundary_inter_of_isCompact`: the essential boundary of a set of
  locally finite perimeter in `Ω` meets each compact subset of `Ω` in a finite set.
* `TauCeti.Real.isOpen_essentialInterior_inter`: its points of density one in `Ω` form an open set.
* `TauCeti.Real.exists_isOpen_ae_eq_inter_of_perimeter_ne_top`: the structure statement.
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal

namespace TauCeti

section OpenPos

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α}
  [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {s U : Set α}

/-- An open set on which `s` is conull lies in the essential interior of `s`. -/
theorem subset_essentialInterior_of_measure_sdiff_eq_zero (hU : IsOpen U) (h : μ (U \ s) = 0) :
    U ⊆ essentialInterior μ s := by
  rw [← essentialInterior_congr_ae (union_ae_eq_left_iff_ae_subset.2 (ae_subset.2 h))]
  exact (hU.subset_interior_iff.2 subset_union_right).trans interior_subset_essentialInterior

end OpenPos

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] {μ : Measure α} {s U : Set α}

/-- An open set on which `s` is null lies in the essential exterior of `s`. -/
theorem subset_essentialExterior_of_measure_inter_eq_zero (hU : IsOpen U) (h : μ (s ∩ U) = 0) :
    U ⊆ essentialExterior μ s := by
  rw [← essentialExterior_congr_ae (sdiff_ae_eq_self.2 h)]
  refine fun x hx => compl_closure_subset_essentialExterior fun hcl => ?_
  exact closure_minimal (sdiff_subset_compl _ _) hU.isClosed_compl hcl hx

end TauCeti

namespace TauCeti.Real

variable {s : Set ℝ}

/-- **A ball without essential boundary points.** If no point of `B(x, ε)` lies in the essential
boundary of a null-measurable `s ⊆ ℝ`, the ball lies in the essential interior or in the essential
exterior of `s`. -/
theorem ball_subset_essentialInterior_or_essentialExterior (hs : NullMeasurableSet s) {x ε : ℝ}
    (h : ∀ y ∈ ball x ε, y ∉ essentialBoundary volume s) :
    ball x ε ⊆ essentialInterior volume s ∨ ball x ε ⊆ essentialExterior volume s := by
  rw [Real.ball_eq_Ioo] at h ⊢
  rcases measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero hs h with h0 | h0
  · exact Or.inr (subset_essentialExterior_of_measure_inter_eq_zero isOpen_Ioo h0)
  · exact Or.inl (subset_essentialInterior_of_measure_sdiff_eq_zero isOpen_Ioo h0)

/-! ### Regular open subsets of the line -/

/-- An order-connected set not containing `b` lies on one side of `b`. -/
private theorem subset_Iio_or_subset_Ioi {C : Set ℝ} (hC : C.OrdConnected) {b : ℝ} (hb : b ∉ C) :
    C ⊆ Iio b ∨ C ⊆ Ioi b := by
  by_contra h
  rw [not_or, not_subset, not_subset] at h
  obtain ⟨⟨p, hp, hpb⟩, ⟨q, hq, hqb⟩⟩ := h
  exact hb (hC.out hq hp ⟨not_lt.1 hqb, not_lt.1 hpb⟩)

/-- An order-connected set below `b` with `b` in its closure contains `(p, b)` for each of its
points `p`. -/
private theorem Ioo_subset_of_subset_Iio {C : Set ℝ} (hC : C.OrdConnected) {b p : ℝ}
    (hCb : C ⊆ Iio b) (hb : b ∈ closure C) (hp : p ∈ C) : Ioo p b ⊆ C := by
  intro w hw
  obtain ⟨z, hz, hbz⟩ := Metric.mem_closure_iff.1 hb (b - w) (by linarith [hw.2])
  have hzb : z < b := hCb hz
  rw [Real.dist_eq, abs_of_pos (by linarith)] at hbz
  exact hC.out hp hz ⟨hw.1.le, by linarith⟩

/-- An order-connected set above `b` with `b` in its closure contains `(b, p)` for each of its
points `p`. -/
private theorem Ioo_subset_of_subset_Ioi {C : Set ℝ} (hC : C.OrdConnected) {b p : ℝ}
    (hCb : C ⊆ Ioi b) (hb : b ∈ closure C) (hp : p ∈ C) : Ioo b p ⊆ C := by
  intro w hw
  obtain ⟨z, hz, hbz⟩ := Metric.mem_closure_iff.1 hb (w - b) (by linarith [hw.1])
  have hzb : b < z := hCb hz
  rw [Real.dist_eq, abs_of_neg (by linarith)] at hbz
  exact hC.out hz hp ⟨by linarith, hw.2.le⟩

/-- A regular open subset of `ℝ` containing punctured intervals on both sides of `b` contains
`b`. -/
private theorem mem_of_Ioo_subset {W : Set ℝ} (hW : interior (closure W) = W) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : Ioo a b ⊆ W) (hc : Ioo b c ⊆ W) : b ∈ W := by
  rw [← hW]
  refine interior_maximal (fun w hw => ?_) isOpen_Ioo ⟨hab, hbc⟩
  rcases lt_trichotomy w b with hwb | rfl | hwb
  · exact subset_closure (ha ⟨hw.1, hwb⟩)
  · exact closure_mono hc (by rw [closure_Ioo hbc.ne]; exact left_mem_Icc.2 hbc.le)
  · exact subset_closure (hc ⟨hwb, hw.2⟩)

/-- **Components of a regular open subset of the line.** Distinct connected components of a
regular open set `W ⊆ ℝ` (`interior (closure W) = W`) have disjoint closures: the intervals making
up `W` do not share endpoints. -/
theorem disjoint_closure_connectedComponentIn {W : Set ℝ} (hW : interior (closure W) = W)
    {x y : ℝ} (hxy : connectedComponentIn W x ≠ connectedComponentIn W y) :
    Disjoint (closure (connectedComponentIn W x)) (closure (connectedComponentIn W y)) := by
  have hWo : IsOpen W := hW ▸ isOpen_interior
  set C₁ := connectedComponentIn W x
  set C₂ := connectedComponentIn W y
  have hdisj : Disjoint C₁ C₂ := disjoint_left.2 fun z h₁ h₂ =>
    hxy ((connectedComponentIn_eq h₁).trans (connectedComponentIn_eq h₂).symm)
  have ho₁ : C₁.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  have ho₂ : C₂.OrdConnected := isPreconnected_connectedComponentIn.ordConnected
  refine disjoint_left.2 fun b hb₁ hb₂ => ?_
  have hbW : b ∉ W := by
    intro hbW
    have hopen : IsOpen (connectedComponentIn W b) := hWo.connectedComponentIn
    obtain ⟨z₁, hz₁, hz₁'⟩ := mem_closure_iff.1 hb₁ _ hopen (mem_connectedComponentIn hbW)
    obtain ⟨z₂, hz₂, hz₂'⟩ := mem_closure_iff.1 hb₂ _ hopen (mem_connectedComponentIn hbW)
    exact hxy ((connectedComponentIn_eq hz₁').trans ((connectedComponentIn_eq hz₁).symm.trans
      ((connectedComponentIn_eq hz₂).trans (connectedComponentIn_eq hz₂').symm)))
  have hb₁' : b ∉ C₁ := fun h => hbW (connectedComponentIn_subset _ _ h)
  have hb₂' : b ∉ C₂ := fun h => hbW (connectedComponentIn_subset _ _ h)
  obtain ⟨p₁, hp₁⟩ := (closure_nonempty_iff.1 ⟨b, hb₁⟩)
  obtain ⟨p₂, hp₂⟩ := (closure_nonempty_iff.1 ⟨b, hb₂⟩)
  rcases subset_Iio_or_subset_Ioi ho₁ hb₁' with h₁ | h₁ <;>
    rcases subset_Iio_or_subset_Ioi ho₂ hb₂' with h₂ | h₂
  · -- both components lie to the left of `b`, so they overlap near `b`
    obtain ⟨z, hz, hbz⟩ := Metric.mem_closure_iff.1 hb₁ (b - p₂)
      (by linarith [show p₂ < b from h₂ hp₂])
    have hzb : z < b := h₁ hz
    rw [Real.dist_eq, abs_of_pos (by linarith)] at hbz
    exact disjoint_left.1 hdisj hz (Ioo_subset_of_subset_Iio ho₂ h₂ hb₂ hp₂ ⟨by linarith, hzb⟩)
  · exact hbW (mem_of_Ioo_subset hW (h₁ hp₁) (h₂ hp₂)
      ((Ioo_subset_of_subset_Iio ho₁ h₁ hb₁ hp₁).trans (connectedComponentIn_subset _ _))
      ((Ioo_subset_of_subset_Ioi ho₂ h₂ hb₂ hp₂).trans (connectedComponentIn_subset _ _)))
  · exact hbW (mem_of_Ioo_subset hW (h₂ hp₂) (h₁ hp₁)
      ((Ioo_subset_of_subset_Iio ho₂ h₂ hb₂ hp₂).trans (connectedComponentIn_subset _ _))
      ((Ioo_subset_of_subset_Ioi ho₁ h₁ hb₁ hp₁).trans (connectedComponentIn_subset _ _)))
  · -- both components lie to the right of `b`, so they overlap near `b`
    obtain ⟨z, hz, hbz⟩ := Metric.mem_closure_iff.1 hb₁ (p₂ - b)
      (by linarith [show b < p₂ from h₂ hp₂])
    have hzb : b < z := h₁ hz
    rw [Real.dist_eq, abs_of_neg (by linarith)] at hbz
    exact disjoint_left.1 hdisj hz (Ioo_subset_of_subset_Ioi ho₂ h₂ hb₂ hp₂ ⟨hzb, by linarith⟩)

/-! ### The structure statement -/

section Structure

variable {Ω : Opens ℝ}

/-- **Locally finite essential boundary.** If `s` has locally finite perimeter in `Ω`, the
essential boundary of `s` meets every compact subset of `Ω` in finitely many points. -/
theorem finite_essentialBoundary_inter_of_isCompact (hs : NullMeasurableSet s)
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
theorem isOpen_essentialInterior_inter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    IsOpen (essentialInterior volume s ∩ Ω) := by
  refine Metric.isOpen_iff.2 fun x hx => ?_
  obtain ⟨ε, hε, -, h | h⟩ :=
    exists_ball_subset_or_disjoint hs hfin hx.2 fun h => (mem_essentialBoundary.1 h).1 hx.1
  · exact ⟨ε, hε, h⟩
  · exact absurd (subset_closure hx) (disjoint_left.1 h (mem_ball_self hε))

/-- **Sets of locally finite perimeter on the line are unions of intervals.** Let `s ⊆ ℝ` be
null-measurable with locally finite perimeter in the open set `Ω`. Then there is an open set
`W ⊆ ℝ` such that

* distinct connected components of `W` (open intervals) have disjoint closures;
* the frontier of `W` in `Ω`, the set of endpoints in `Ω` of these intervals, is the essential
  boundary `∂ᵉs ∩ Ω`;
* this set meets every compact subset of `Ω` in finitely many points;
* `s ∩ Ω` agrees almost everywhere with `W ∩ Ω`. -/
theorem exists_isOpen_ae_eq_inter_of_perimeter_ne_top (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧ perimeter volume U s ≠ ∞) :
    ∃ W : Set ℝ, IsOpen W ∧
      (∀ x y, connectedComponentIn W x ≠ connectedComponentIn W y →
        Disjoint (closure (connectedComponentIn W x)) (closure (connectedComponentIn W y))) ∧
      frontier W ∩ Ω = essentialBoundary volume s ∩ Ω ∧
      (∀ K, IsCompact K → K ⊆ Ω → (frontier W ∩ K).Finite) ∧
      (s ∩ Ω : Set ℝ) =ᵐ[volume] (W ∩ Ω : Set ℝ) := by
  set E := essentialBoundary volume s
  set W₀ := essentialInterior volume s ∩ Ω
  set W := interior (closure W₀)
  have hE : volume E = 0 := measure_essentialBoundary hs
  have hint : volume (essentialInterior volume s \ s) = 0 :=
    (ae_eq_set.1 (essentialInterior_ae_eq hs)).1
  have hext : volume (s \ essentialInterior volume s) = 0 :=
    (ae_eq_set.1 (essentialInterior_ae_eq hs)).2
  have hloc : ∀ x ∈ Ω, x ∉ E → ∃ ε > 0, ball x ε ⊆ Ω ∧
      (ball x ε ⊆ W₀ ∨ Disjoint (ball x ε) (closure W₀)) := fun x hxΩ hx =>
    exists_ball_subset_or_disjoint hs hfin hxΩ hx
  have hW₀ : IsOpen W₀ := isOpen_essentialInterior_inter hs hfin
  have hWo : IsOpen W := isOpen_interior
  have hW₀W : W₀ ⊆ W := hW₀.subset_interior_closure
  have hclW : closure W ⊆ closure W₀ := closure_minimal interior_subset isClosed_closure
  have hsub : W ∩ Ω ⊆ W₀ ∪ E := by
    rintro x ⟨hxW, hxΩ⟩
    by_cases hxE : x ∈ E
    · exact Or.inr hxE
    obtain ⟨ε, hε, -, h | h⟩ := hloc x hxΩ hxE
    · exact Or.inl (h (mem_ball_self hε))
    · exact absurd (interior_subset hxW) (disjoint_left.1 h (mem_ball_self hε))
  have hfr : frontier W ∩ Ω = E ∩ Ω := by
    ext x
    refine ⟨fun ⟨hxf, hxΩ⟩ => ⟨?_, hxΩ⟩, fun ⟨hxE, hxΩ⟩ => ⟨?_, hxΩ⟩⟩
    · rw [hWo.frontier_eq] at hxf
      by_contra hxE
      obtain ⟨ε, hε, -, h | h⟩ := hloc x hxΩ hxE
      · exact hxf.2 (hW₀W (h (mem_ball_self hε)))
      · exact disjoint_left.1 h (mem_ball_self hε) (hclW hxf.1)
    · rw [hWo.frontier_eq]
      refine ⟨by_contra fun hcl => (mem_essentialBoundary.1 hxE).2 ?_, fun hxW => ?_⟩
      · refine subset_essentialExterior_of_measure_inter_eq_zero
          (isClosed_closure.isOpen_compl.inter Ω.isOpen) (measure_mono_null ?_ hext) ⟨hcl, hxΩ⟩
        rintro y ⟨hys, hycl, hyΩ⟩
        exact ⟨hys, fun hyI => hycl (subset_closure (hW₀W ⟨hyI, hyΩ⟩))⟩
      · refine (mem_essentialBoundary.1 hxE).1 (subset_essentialInterior_of_measure_sdiff_eq_zero
          (hWo.inter Ω.isOpen) (measure_mono_null ?_ (measure_union_null hint hE)) ⟨hxW, hxΩ⟩)
        rintro y ⟨hyWΩ, hys⟩
        rcases hsub hyWΩ with hy | hy
        · exact Or.inl ⟨hy.1, hys⟩
        · exact Or.inr hy
  refine ⟨W, hWo, fun x y hxy => disjoint_closure_connectedComponentIn interior_closure_idem hxy,
    hfr, fun K hK hKΩ => ?_, ?_⟩
  · refine (finite_essentialBoundary_inter_of_isCompact hs hfin hK hKΩ).subset fun x hx => ?_
    have : x ∈ frontier W ∩ Ω := ⟨hx.1, hKΩ hx.2⟩
    rw [hfr] at this
    exact ⟨this.1, hx.2⟩
  · refine ((essentialInterior_ae_eq hs).symm.inter (EventuallyEqSet.rfl (s := (Ω : Set ℝ)))).trans
      (ae_eq_set.2 ⟨measure_mono_null (fun y hy => ?_) measure_empty,
        measure_mono_null (fun y hy => (hsub hy.1).resolve_left hy.2) hE⟩)
    exact absurd ⟨hW₀W hy.1, hy.1.2⟩ hy.2

end Structure

end TauCeti.Real
