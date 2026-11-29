/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# The reduced boundary on the line

In dimension one the reduced boundary and the essential boundary agree. Let `s ⊆ ℝ` be
null-measurable with locally finite perimeter in an open set `Ω`. Then
`∂*s = ∂ᵉs ∩ Ω` (`TauCeti.Real.reducedBoundary_eq_essentialBoundary_inter`): the points of the
reduced boundary are the essential boundary points of `s` in `Ω`, which are the endpoints of the
intervals making up `s`, and each carries a unit atom of the perimeter measure `|Dχ_s|`.

The inclusion `∂*s ⊆ ∂ᵉs` needs no finiteness
(`TauCeti.Real.reducedBoundary_subset_essentialBoundary`). In higher dimensions the comparison is
`TauCeti.reducedBoundary_subset_essentialBoundary` together with
`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`, an equality only up to an `Hⁿ⁻¹`-null
set.

## Proof

The perimeter of `s` in an open set `U` is the number of essential boundary points in `U`
(`TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter`), and on open subsets of `Ω` the
perimeter measure is the perimeter. So the essential boundary is locally finite in `Ω`, and a
small ball around a point of `Ω` meets it at most in its centre. If the centre is not an essential
boundary point, the perimeter measure of the ball vanishes, while every point of the reduced
boundary charges each closed ball around it
(`TauCeti.variationMeasure_preimage_closedBall_ne_zero`). If it is one, the ball has perimeter
measure `1` and the punctured ball `0`, so the centre is an atom of the perimeter measure; the
perimeter measure is concentrated on the reduced boundary (`TauCeti.ae_mem_reducedBoundary`), so
the atom lies in it.

## Main results

* `TauCeti.HasDensityAt.congr_inter_closedBall`: densities only depend on the set near the point.
* `TauCeti.Real.reducedBoundary_subset_essentialBoundary`: `∂*s ⊆ ∂ᵉs` on the line.
* `TauCeti.Real.variationMeasure_singleton_eq_one`: a point of `∂ᵉs ∩ Ω` is a unit atom of the
  perimeter measure.
* `TauCeti.Real.reducedBoundary_eq_essentialBoundary_inter`: `∂*s = ∂ᵉs ∩ Ω` for `s` of locally
  finite perimeter in `Ω`.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (sets of finite perimeter in one variable).
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace
open scoped Topology ENNReal

namespace TauCeti

/-- **Densities are local.** If `s` and `t` agree in a closed ball of positive radius around `x`,
they have the same densities at `x`. -/
theorem HasDensityAt.congr_inter_closedBall {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {μ : Measure α} {s t : Set α} {x : α} {d : ℝ≥0∞} {ε : ℝ} (hε : 0 < ε)
    (hst : s ∩ closedBall x ε = t ∩ closedBall x ε) (h : HasDensityAt μ s x d) :
    HasDensityAt μ t x d := by
  refine hasDensityAt_iff.mpr ((hasDensityAt_iff.mp h).congr' ?_)
  filter_upwards [Ioo_mem_nhdsGT hε] with r hr
  have hsub : closedBall x r ⊆ closedBall x ε := closedBall_subset_closedBall hr.2.le
  rw [← inter_eq_right.mpr hsub, ← inter_assoc, hst, inter_assoc]

/-- **Essential boundaries are local.** If `s` and `t` agree in a closed ball of positive radius
around `x`, then `x` is an essential boundary point of `s` exactly when it is one of `t`. -/
theorem mem_essentialBoundary_congr_inter_closedBall {α : Type*} [PseudoMetricSpace α]
    [MeasurableSpace α] {μ : Measure α} {s t : Set α} {x : α} {ε : ℝ} (hε : 0 < ε)
    (hst : s ∩ closedBall x ε = t ∩ closedBall x ε) :
    x ∈ essentialBoundary μ s ↔ x ∈ essentialBoundary μ t := by
  simp only [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
  exact ⟨fun ⟨h1, h0⟩ ↦ ⟨fun h ↦ h1 (h.congr_inter_closedBall hε hst.symm),
    fun h ↦ h0 (h.congr_inter_closedBall hε hst.symm)⟩,
    fun ⟨h1, h0⟩ ↦ ⟨fun h ↦ h1 (h.congr_inter_closedBall hε hst),
    fun h ↦ h0 (h.congr_inter_closedBall hε hst)⟩⟩

end TauCeti

namespace TauCeti.Real

variable {s : Set ℝ} {Ω : Opens ℝ} {x : ℝ}

/-- The locally finite perimeter hypothesis, stated with the perimeter, in the form of the
variation measure's definition. -/
private theorem totalVariationOn_ne_top_of_perimeter_ne_top
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      totalVariationOn volume U (s.indicator 1) ≠ ∞ :=
  fun K hK hKΩ ↦ (hfin K hK hKΩ).imp fun _ hU ↦ ⟨hU.1, by rw [← perimeter_def]; exact hU.2⟩

/-- Around a point `x` of an open set `U`, with `F` finite, some ball lies in `U` and meets `F`
at most in `x`. -/
private theorem exists_ball_subset_inter_subset_singleton {U : Set ℝ} (hU : IsOpen U) (hx : x ∈ U)
    {F : Set ℝ} (hF : F.Finite) :
    ∃ ρ > 0, ball x ρ ⊆ U ∧ F ∩ ball x ρ ⊆ {x} := by
  have hopen : IsOpen (U ∩ (F \ {x})ᶜ) := hU.inter (hF.sdiff.isClosed.isOpen_compl)
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hopen x ⟨hx, fun h ↦ h.2 rfl⟩
  refine ⟨ρ, hρ, fun y hy ↦ (hball hy).1, fun y ⟨hyF, hy⟩ ↦ ?_⟩
  by_contra hyx
  exact (hball hy).2 ⟨hyF, hyx⟩

/-- The perimeter measure of `s` in `Ω` gives an open set `U ⊆ Ω` the number of essential
boundary points of `s` in `U`. -/
private theorem variationMeasure_preimage_eq_encard (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      totalVariationOn volume U (s.indicator 1) ≠ ∞)
    {U : Opens ℝ} (hU : U ≤ Ω) :
    variationMeasure volume Ω (s.indicator 1) ((↑) ⁻¹' (U : Set ℝ)) =
      (essentialBoundary volume s ∩ U).encard := by
  rw [variationMeasure_preimage_coe (u := s.indicator (1 : ℝ → ℝ))
    (locallyIntegrableOn_indicator_const (hs.mono Measure.restrict_le_self) 1) hfin hU,
    ← perimeter_def, perimeter_eq_encard_essentialBoundary_inter hs]

/-- Near a point of `Ω`, a set of locally finite perimeter in `Ω` has a ball inside `Ω` meeting its
essential boundary at most in the centre. -/
private theorem exists_ball_essentialBoundary_inter_subset (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      totalVariationOn volume U (s.indicator 1) ≠ ∞)
    (hx : x ∈ Ω) :
    ∃ ρ > 0, ball x ρ ⊆ Ω ∧ essentialBoundary volume s ∩ ball x ρ ⊆ {x} := by
  obtain ⟨U, hxU, hU⟩ := hfin {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  obtain ⟨ρ, hρ, hball, hF⟩ := exists_ball_subset_inter_subset_singleton (U.isOpen.inter Ω.isOpen)
    ⟨singleton_subset_iff.mp hxU, hx⟩
    (finite_essentialBoundary_inter_of_perimeter_ne_top hs (by rwa [perimeter_def]))
  refine ⟨ρ, hρ, fun y hy ↦ (hball hy).2, fun y ⟨hy, hyb⟩ ↦ hF ⟨⟨hy, (hball hyb).1⟩, hyb⟩⟩

/-- **On the line the reduced boundary lies in the essential boundary.** Near a point of `Ω` off
the essential boundary, the perimeter measure vanishes, while every point of the reduced boundary
charges each closed ball around it. -/
theorem reducedBoundary_subset_essentialBoundary (hs : NullMeasurableSet s) :
    reducedBoundary volume Ω s ⊆ essentialBoundary volume s := by
  intro x hx
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  obtain ⟨ρ, hρ, hball, hF⟩ :=
    exists_ball_essentialBoundary_inter_subset hs hfin (reducedBoundary_subset hx)
  by_contra hxb
  let V : Opens ℝ := ⟨ball x ρ, isOpen_ball⟩
  have hV : variationMeasure volume Ω (s.indicator 1) ((↑) ⁻¹' (V : Set ℝ)) = 0 := by
    rw [variationMeasure_preimage_eq_encard hs hfin hball, ENat.toENNReal_eq_zero, encard_eq_zero]
    exact eq_empty_of_forall_notMem fun y hy ↦ hxb (by
      rw [show y = x from hF hy] at hy; exact hy.1)
  refine variationMeasure_preimage_closedBall_ne_zero hx (half_pos hρ) (measure_mono_null ?_ hV)
  exact preimage_mono (closedBall_subset_ball (half_lt_self hρ))

/-- **Essential boundary points are unit atoms of the perimeter measure.** For `s` of locally
finite perimeter in `Ω` and `x ∈ ∂ᵉs ∩ Ω`, the perimeter measure `|Dχ_s|` of `{x}` is `1`. -/
theorem variationMeasure_singleton_eq_one (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    (hx : x ∈ essentialBoundary volume s) (hxΩ : x ∈ Ω) :
    variationMeasure volume Ω (s.indicator 1) {⟨x, hxΩ⟩} = 1 := by
  replace hfin := totalVariationOn_ne_top_of_perimeter_ne_top hfin
  obtain ⟨ρ, hρ, hball, hF⟩ := exists_ball_essentialBoundary_inter_subset hs hfin hxΩ
  let V : Opens ℝ := ⟨ball x ρ, isOpen_ball⟩
  let W : Opens ℝ := ⟨ball x ρ ∩ {x}ᶜ, isOpen_ball.inter isOpen_compl_singleton⟩
  have hVeq : essentialBoundary volume s ∩ V = {x} :=
    Subset.antisymm hF (singleton_subset_iff.mpr ⟨hx, mem_ball_self hρ⟩)
  have hWeq : essentialBoundary volume s ∩ W = ∅ :=
    eq_empty_of_forall_notMem fun y ⟨hy, hyV, hyx⟩ ↦ hyx (hF ⟨hy, hyV⟩)
  have hWΩ : W ≤ Ω := fun y hy ↦ hball hy.1
  have hV := variationMeasure_preimage_eq_encard hs hfin (U := V) hball
  have hW := variationMeasure_preimage_eq_encard hs hfin (U := W) hWΩ
  rw [hVeq, encard_singleton, ENat.toENNReal_one] at hV
  rw [hWeq, encard_empty, ENat.toENNReal_zero] at hW
  -- the ball is the punctured ball together with its centre
  have hsplit : ((↑) : Ω → ℝ) ⁻¹' (V : Set ℝ) =
      ((↑) : Ω → ℝ) ⁻¹' (W : Set ℝ) ∪ {⟨x, hxΩ⟩} := by
    ext ⟨y, hy⟩
    by_cases hyx : y = x
    · subst hyx; simp [V, W, mem_ball_self hρ]
    · simp [V, W, hyx]
  have hdisj : Disjoint (((↑) : Ω → ℝ) ⁻¹' (W : Set ℝ)) {⟨x, hxΩ⟩} :=
    disjoint_singleton_right.mpr fun h ↦ h.2 rfl
  rwa [hsplit, measure_union hdisj (measurableSet_singleton _), hW, zero_add] at hV

/-- **Reduced and essential boundaries agree on the line.** For a null-measurable `s ⊆ ℝ` of
locally finite perimeter in the open set `Ω`, the reduced boundary of `s` in `Ω` is the set of its
essential boundary points in `Ω`. -/
theorem reducedBoundary_eq_essentialBoundary_inter (hs : NullMeasurableSet s)
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    reducedBoundary volume Ω s = essentialBoundary volume s ∩ Ω := by
  refine Subset.antisymm (fun x hx ↦ ⟨reducedBoundary_subset_essentialBoundary hs hx,
    reducedBoundary_subset hx⟩) fun x ⟨hx, hxΩ⟩ ↦ ?_
  by_contra hxr
  have hnull := ae_iff.mp (ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := s))
  have h0 : variationMeasure volume Ω (s.indicator 1) {⟨x, hxΩ⟩} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hxr) hnull
  rw [variationMeasure_singleton_eq_one hs hfin hx hxΩ] at h0
  exact one_ne_zero h0

end TauCeti.Real
