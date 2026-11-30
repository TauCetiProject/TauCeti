/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
import TauCeti.Analysis.BoundedVariation.Coarea

/-!
# The reduced boundary on the line

In dimension one the reduced boundary and the essential boundary agree. Let `s ⊆ ℝ` be
null-measurable with locally finite perimeter in an open set `Ω`. Then
`∂*s = ∂ᵉs ∩ Ω` (`TauCeti.Real.reducedBoundary_eq_essentialBoundary_inter`): the points of the
reduced boundary are the essential boundary points of `s` in `Ω`, and each carries a unit atom of
the perimeter measure `|Dχ_s|`. Null-measurability is only needed on `Ω`.

The inclusion `∂*s ⊆ ∂ᵉs` needs neither measurability nor finiteness
(`TauCeti.Real.reducedBoundary_subset_essentialBoundary`). In higher dimensions the comparison is
`TauCeti.reducedBoundary_subset_essentialBoundary` together with
`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`, an equality only up to an `Hⁿ⁻¹`-null
set.

## Proof

The perimeter of `s` in an open set `U` is the number of essential boundary points in `U`
(`TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter`), and on open subsets of `Ω` the
perimeter measure is the perimeter. Replacing `s` by `s ∩ Ω`, which changes neither the perimeter
in open subsets of `Ω` nor the essential boundary points in `Ω`, this holds when `s` is only
null-measurable on `Ω` (`TauCeti.Real.variationMeasure_preimage_eq_encard`). So the essential
boundary is locally finite in `Ω`, and a small ball around a point of `Ω` meets it at most in its
centre. If the centre is not an essential boundary point, the perimeter measure of the ball
vanishes, while every point of the reduced boundary charges each closed ball around it
(`TauCeti.variationMeasure_preimage_closedBall_ne_zero`). If it is one, the ball has perimeter
measure `1` and the punctured ball `0`, so the centre is an atom of the perimeter measure; the
perimeter measure is concentrated on the reduced boundary (`TauCeti.ae_mem_reducedBoundary`), so
the atom lies in it.

## Main results

* `TauCeti.Real.variationMeasure_preimage_eq_encard`: the perimeter measure of an open `U ⊆ Ω` is
  the number of essential boundary points in `U`.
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

namespace TauCeti.Real

variable {s : Set ℝ} {Ω : Opens ℝ} {x : ℝ}

/-- The perimeter of `s` in an open `U ⊆ Ω` is the number of essential boundary points of `s` in
`U`, for `s` null-measurable on `Ω`. -/
private theorem perimeter_eq_encard_of_le (hs : NullMeasurableSet s (volume.restrict Ω))
    {U : Opens ℝ} (hU : U ≤ Ω) :
    perimeter volume U s = (essentialBoundary volume s ∩ U).encard := by
  have hs' : NullMeasurableSet (s ∩ Ω) :=
    (nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).1 hs
  have hUΩ : (U : Set ℝ) ⊆ Ω := SetLike.coe_subset_coe.mpr hU
  rw [perimeter_congr_of_inter_eq (t := s ∩ Ω) (by rw [inter_assoc, inter_eq_right.mpr hUΩ]),
    perimeter_eq_encard_essentialBoundary_inter hs']
  congr 2
  ext y
  exact and_congr_left fun hy ↦
    mem_essentialBoundary_inter_iff_of_mem_nhds (Ω.isOpen.mem_nhds (hUΩ hy))

/-- **The perimeter measure counts essential boundary points.** For `s` null-measurable and of
locally finite perimeter in `Ω`, the perimeter measure of `s` in `Ω` gives an open set `U ⊆ Ω`
the number of essential boundary points of `s` in `U`. -/
theorem variationMeasure_preimage_eq_encard (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    {U : Opens ℝ} (hU : U ≤ Ω) :
    variationMeasure volume Ω (s.indicator 1) ((↑) ⁻¹' (U : Set ℝ)) =
      (essentialBoundary volume s ∩ U).encard := by
  rw [variationMeasure_indicator_preimage_coe hs hfin hU, perimeter_eq_encard_of_le hs hU]

/-- Near a point of `Ω`, a set of locally finite perimeter in `Ω` has a ball inside `Ω` meeting its
essential boundary at most in the centre. -/
private theorem exists_ball_essentialBoundary_inter_subset
    (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    (hx : x ∈ Ω) :
    ∃ ρ > 0, ball x ρ ⊆ Ω ∧ essentialBoundary volume s ∩ ball x ρ ⊆ {x} := by
  obtain ⟨U, hxU, hU⟩ := hfin {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  have hF : (essentialBoundary volume s ∩ ((U : Set ℝ) ∩ Ω)).Finite := by
    refine encard_lt_top_iff.mp (lt_top_iff_ne_top.mpr fun h ↦ hU (top_le_iff.mp ?_))
    rw [← ENat.toENNReal_top, ← h, ← Opens.coe_inf, ← perimeter_eq_encard_of_le hs inf_le_right]
    exact perimeter_mono inf_le_left
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp
    ((U.isOpen.inter Ω.isOpen).inter (hF.sdiff (t := {x})).isClosed.isOpen_compl) x
    ⟨⟨singleton_subset_iff.mp hxU, hx⟩, fun h ↦ h.2 (mem_singleton x)⟩
  refine ⟨ρ, hρ, fun y hy ↦ (hball hy).1.2, fun y ⟨hy, hyb⟩ ↦ ?_⟩
  by_contra hyx
  exact (hball hyb).2 ⟨⟨hy, (hball hyb).1⟩, hyx⟩

/-- **On the line the reduced boundary lies in the essential boundary**, for every set `s` and
open set `Ω`. -/
theorem reducedBoundary_subset_essentialBoundary :
    reducedBoundary volume Ω s ⊆ essentialBoundary volume s := by
  intro x hx
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  obtain ⟨ρ, hρ, hball, hF⟩ :=
    exists_ball_essentialBoundary_inter_subset hs hfin (reducedBoundary_subset hx)
  by_contra hxb
  have hVΩ : (⟨ball x ρ, isOpen_ball⟩ : Opens ℝ) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact hball
  have hF0 : essentialBoundary volume s ∩ ball x ρ = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hxb (by rw [← mem_singleton_iff.mp (hF hy)]; exact hy.1)
  have hV := variationMeasure_preimage_eq_encard hs hfin hVΩ
  rw [Opens.coe_mk, hF0, encard_empty, ENat.toENNReal_zero] at hV
  refine variationMeasure_preimage_closedBall_ne_zero hx (half_pos hρ) (measure_mono_null ?_ hV)
  exact preimage_mono (closedBall_subset_ball (half_lt_self hρ))

/-- **Essential boundary points are unit atoms of the perimeter measure.** For `s` null-measurable
and of locally finite perimeter in `Ω` and `x ∈ ∂ᵉs ∩ Ω`, the perimeter measure `|Dχ_s|` of `{x}`
is `1`. -/
theorem variationMeasure_singleton_eq_one (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞)
    (hx : x ∈ essentialBoundary volume s) (hxΩ : x ∈ Ω) :
    variationMeasure volume Ω (s.indicator 1) {⟨x, hxΩ⟩} = 1 := by
  obtain ⟨ρ, hρ, hball, hF⟩ := exists_ball_essentialBoundary_inter_subset hs hfin hxΩ
  have hVΩ : (⟨ball x ρ, isOpen_ball⟩ : Opens ℝ) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact hball
  have hWΩ : (⟨ball x ρ \ {x}, isOpen_ball.sdiff isClosed_singleton⟩ : Opens ℝ) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact sdiff_subset.trans hball
  have hV := variationMeasure_preimage_eq_encard hs hfin hVΩ
  have hW := variationMeasure_preimage_eq_encard hs hfin hWΩ
  rw [Opens.coe_mk, Subset.antisymm hF (singleton_subset_iff.mpr ⟨hx, mem_ball_self hρ⟩),
    encard_singleton, ENat.toENNReal_one] at hV
  rw [Opens.coe_mk, ← inter_sdiff_assoc, sdiff_eq_empty.mpr hF, encard_empty,
    ENat.toENNReal_zero] at hW
  -- the ball is the punctured ball together with its centre
  have hsplit : ((↑) : Ω → ℝ) ⁻¹' ball x ρ = ((↑) : Ω → ℝ) ⁻¹' (ball x ρ \ {x}) ∪ {⟨x, hxΩ⟩} := by
    ext ⟨y, hy⟩
    by_cases hyx : y = x
    · subst hyx; simp [mem_ball_self hρ]
    · simp [hyx]
  have hdisj : Disjoint (((↑) : Ω → ℝ) ⁻¹' (ball x ρ \ {x})) {⟨x, hxΩ⟩} :=
    disjoint_singleton_right.mpr fun h ↦ (mem_preimage.mp h).2 (mem_singleton x)
  rwa [hsplit, measure_union hdisj (measurableSet_singleton _), hW, zero_add] at hV

/-- **Reduced and essential boundaries agree on the line.** For `s ⊆ ℝ` null-measurable and of
locally finite perimeter in the open set `Ω`, the reduced boundary of `s` in `Ω` is the set of its
essential boundary points in `Ω`. -/
theorem reducedBoundary_eq_essentialBoundary_inter (hs : NullMeasurableSet s (volume.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens ℝ, K ⊆ (U : Set ℝ) ∧
      perimeter volume U s ≠ ∞) :
    reducedBoundary volume Ω s = essentialBoundary volume s ∩ Ω := by
  refine Subset.antisymm (fun x hx ↦ ⟨reducedBoundary_subset_essentialBoundary hx,
    reducedBoundary_subset hx⟩) fun x ⟨hx, hxΩ⟩ ↦ ?_
  by_contra hxr
  have hnull := ae_iff.mp (ae_mem_reducedBoundary (μ := volume) (Ω := Ω) (s := s))
  have h0 : variationMeasure volume Ω (s.indicator 1) {⟨x, hxΩ⟩} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hxr) hnull
  rw [variationMeasure_singleton_eq_one hs hfin hx hxΩ] at h0
  exact one_ne_zero h0

end TauCeti.Real
