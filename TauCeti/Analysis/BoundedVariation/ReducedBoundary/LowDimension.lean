/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.BoundedVariation.OneDimensional.EssentialBoundary
public import TauCeti.Analysis.BoundedVariation.ReducedBoundary.Basic
public import Mathlib.Geometry.Euclidean.Volume.Measure
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Isometry
import TauCeti.Analysis.BoundedVariation.Rectifiable
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.OfFinrankEq
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.MeasureTheory.Covering.EssentialBoundary.Map
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The reduced boundary in dimension at most one

Let `E` be a real inner product space of dimension `n ≤ 1` with an additive Haar measure
`μ = c • volume`, and let `s` be null-measurable and of locally finite perimeter in an open set `Ω`.
The structure theory of the reduced boundary, whose proofs in dimension at least two go through the
relative isoperimetric inequality, holds here without exceptional null sets:

* the reduced boundary is `∂*s = ∂ᵉs ∩ Ω`
  (`TauCeti.reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one`);
* at every point of `Ω`, `s` has density `0`, `1/2` or `1`, and density `1/2` exactly on `∂*s`
  (`TauCeti.exists_hasDensityAt_of_finrank_le_one`,
  `TauCeti.hasDensityAt_of_mem_reducedBoundary_of_finrank_le_one`);
* the perimeter measure of Lebesgue measure is `|Dχ_s| = Hⁿ⁻¹ ⌊ ∂*s`, with `H⁰` counting measure
  (`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary_of_finrank_le_one`), for every `s`.

In dimension one the perimeter in `U ⊆ Ω` is `c #(∂ᵉs ∩ U)`
(`TauCeti.perimeter_eq_mul_encard_essentialBoundary_inter_of_finrank_eq_one`) and `|Dχ_s|` is `c`
times counting measure on `∂ᵉs ∩ Ω`
(`TauCeti.variationMeasure_eq_smul_count_restrict_of_finrank_eq_one`). In dimension zero there are
no reduced or essential boundary points, and the perimeter measure vanishes.

## Proof

A linear isometry with `ℝ` (`LinearIsometryEquiv.ofFinrankEq`) transports the count of essential
boundary points (`TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter_of_le`) to `E`. So the
essential boundary is locally finite in `Ω`, and a small ball around a point `x` of `Ω` meets it at
most in `x`. On the line, `s` is then almost everywhere `∅`, everything, or a half-line ending at
`x` on the ball, which gives the density (`TauCeti.Real.exists_hasDensityAt_of_forall_mem_ball`).
If `x` is not an essential boundary point, the perimeter measure of the ball vanishes, while every
point of the reduced boundary charges each closed ball around it
(`TauCeti.variationMeasure_preimage_closedBall_ne_zero`). If it is one, the ball has perimeter
measure `c` and the punctured ball `0`, so `x` is an atom of the perimeter measure; the perimeter
measure is concentrated on the reduced boundary (`TauCeti.ae_mem_reducedBoundary`), so `x` lies in
it. The perimeter measure is the sum of these atoms, since the reduced boundary is countable
(`TauCeti.countable_reducedBoundary_of_finrank_le_one`).

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, §3.2 (sets of finite perimeter in one variable).
-/

public section

open Filter Set MeasureTheory Metric TopologicalSpace Module
open scoped Topology ENNReal NNReal

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {s : Set E} {x : E}

/-! ### Dimension one -/

/-- A linear isometry with the line carries the essential boundary for `μ` to the one for Lebesgue
measure. -/
private theorem essentialBoundary_preimage_linearIsometryEquiv (e : ℝ ≃ₗᵢ[ℝ] E) (s : Set E) :
    essentialBoundary volume (e ⁻¹' s) = e ⁻¹' essentialBoundary μ s := by
  have hc : μ.addHaarScalarFactor volume ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, essentialBoundary_smul_measure hc]
  simpa only [LinearIsometryEquiv.coe_toIsometryEquiv] using
    e.toIsometryEquiv.essentialBoundary_preimage (μ := volume) (ν := volume)
      (by simpa only [LinearIsometryEquiv.coe_toIsometryEquiv] using e.measurePreserving) s

/-- **The perimeter in dimension one counts essential boundary points.** Let `E` have dimension one
and let `μ = c • volume`. For `s` null-measurable on `Ω` and an open set `U ⊆ Ω`,
`P(s; U) = c #(∂ᵉs ∩ U)`. -/
theorem perimeter_eq_mul_encard_essentialBoundary_inter_of_finrank_eq_one (hn : finrank ℝ E = 1)
    (hs : NullMeasurableSet s (μ.restrict Ω)) {U : Opens E} (hU : U ≤ Ω) :
    perimeter μ U s =
      μ.addHaarScalarFactor volume * (essentialBoundary μ s ∩ U).encard := by
  let e : ℝ ≃ₗᵢ[ℝ] E := .ofFinrankEq (by rw [finrank_self, hn])
  rw [e.perimeter_eq_addHaarScalarFactor_mul_perimeter_comap,
    Real.perimeter_eq_encard_essentialBoundary_inter_of_le
      (e.nullMeasurableSet_preimage_restrict_comap hs) (Opens.comap_mono _ hU),
    Opens.coe_comap, ContinuousMap.coe_ofClass,
    essentialBoundary_preimage_linearIsometryEquiv (μ := μ), ← preimage_inter,
    encard_preimage_of_bijective e.bijective]

/-- **The perimeter measure in dimension one counts essential boundary points.** Let `E` have
dimension one and let `μ = c • volume`. For `s` null-measurable and of locally finite perimeter in
`Ω`, the perimeter measure of `s` in `Ω` gives an open set `U ⊆ Ω` the mass `c #(∂ᵉs ∩ U)`. -/
theorem variationMeasure_preimage_eq_mul_encard_of_finrank_eq_one (hn : finrank ℝ E = 1)
    (hs : NullMeasurableSet s (μ.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter μ U s ≠ ∞)
    {U : Opens E} (hU : U ≤ Ω) :
    variationMeasure μ Ω (s.indicator 1) ((↑) ⁻¹' (U : Set E)) =
      μ.addHaarScalarFactor volume * (essentialBoundary μ s ∩ U).encard := by
  rw [variationMeasure_indicator_preimage_coe hs hfin hU,
    perimeter_eq_mul_encard_essentialBoundary_inter_of_finrank_eq_one hn hs hU]

/-- In dimension one, near a point of `Ω`, a set of locally finite perimeter in `Ω` has a ball
inside `Ω` meeting its essential boundary at most in the centre. -/
private theorem exists_ball_essentialBoundary_inter_subset (hn : finrank ℝ E = 1)
    (hs : NullMeasurableSet s (μ.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter μ U s ≠ ∞)
    (hx : x ∈ Ω) :
    ∃ ρ > 0, ball x ρ ⊆ Ω ∧ essentialBoundary μ s ∩ ball x ρ ⊆ {x} := by
  obtain ⟨U, hxU, hU⟩ := hfin {x} isCompact_singleton (singleton_subset_iff.mpr hx)
  have hF : (essentialBoundary μ s ∩ ((U : Set E) ∩ Ω)).Finite := by
    refine encard_lt_top_iff.mp (lt_top_iff_ne_top.mpr fun h ↦ hU (top_le_iff.mp ?_))
    refine le_trans (le_of_eq ?_) (perimeter_mono (inf_le_left : U ⊓ Ω ≤ U))
    rw [perimeter_eq_mul_encard_essentialBoundary_inter_of_finrank_eq_one hn hs inf_le_right,
      Opens.coe_inf, h, ENat.toENNReal_top, ENNReal.mul_top]
    exact ENNReal.coe_ne_zero.2 (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp
    ((U.isOpen.inter Ω.isOpen).inter (hF.sdiff (t := {x})).isClosed.isOpen_compl) x
    ⟨⟨singleton_subset_iff.mp hxU, hx⟩, fun h ↦ h.2 (mem_singleton x)⟩
  refine ⟨ρ, hρ, fun y hy ↦ (hball hy).1.2, fun y ⟨hy, hyb⟩ ↦ ?_⟩
  by_contra hyx
  exact (hball hyb).2 ⟨⟨hy, (hball hyb).1⟩, hyx⟩

/-- In dimension one, a set of locally finite perimeter in `Ω` has density `0`, `1/2` or `1` at
every point of `Ω`. -/
private theorem exists_hasDensityAt_of_finrank_eq_one (hn : finrank ℝ E = 1)
    (hs : NullMeasurableSet s (μ.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter μ U s ≠ ∞)
    (hx : x ∈ Ω) : ∃ d : ℝ≥0∞, (d = 0 ∨ d = 1 / 2 ∨ d = 1) ∧ HasDensityAt μ s x d := by
  obtain ⟨ρ, hρ, hball, hF⟩ := exists_ball_essentialBoundary_inter_subset hn hs hfin hx
  have hc : μ.addHaarScalarFactor volume ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  have hvμ : volume ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure volume μ
  set e : ℝ ≃ₗᵢ[ℝ] E := .ofFinrankEq (by rw [finrank_self, hn])
  have he : MeasurePreserving e := e.measurePreserving
  have hs' : NullMeasurableSet (s ∩ Ω) volume :=
    ((nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).1 hs).mono_ac hvμ
  obtain ⟨d, hd, hdens⟩ := Real.exists_hasDensityAt_of_forall_mem_ball (x := e.symm x)
    (hs'.preimage he.quasiMeasurePreserving) hρ fun y hy hyb => by
      rw [essentialBoundary_preimage_linearIsometryEquiv (μ := μ), mem_preimage] at hyb
      have hyx : e y ∈ ball x ρ := by
        rwa [mem_ball, ← e.symm.dist_map, e.symm_apply_apply, ← mem_ball]
      have hyb' := (mem_essentialBoundary_inter_iff_of_mem_nhds
        (Ω.isOpen.mem_nhds (hball hyx))).1 hyb
      rw [← mem_singleton_iff.1 (hF ⟨hyb', hyx⟩), e.symm_apply_apply]
  refine ⟨d, hd, ?_⟩
  have h : HasDensityAt volume (s ∩ Ω) x d := by
    simpa only [LinearIsometryEquiv.coe_toIsometryEquiv, e.apply_symm_apply] using
      (e.toIsometryEquiv.hasDensityAt_preimage (μ := volume) (ν := volume)
        (by simpa only [LinearIsometryEquiv.coe_toIsometryEquiv] using he)).1 hdens
  rw [← hasDensityAt_smul_measure hc, ← Measure.isAddLeftInvariant_eq_smul μ volume] at h
  refine h.congr_of_eventuallyEq (eventuallyEqSet_iff.2 ?_)
  filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
  exact and_iff_left hy

/-- **In dimension one, essential boundary points are atoms of the perimeter measure.** Let `E`
have dimension one and let `μ = c • volume`. For `s` null-measurable and of locally finite perimeter
in `Ω` and `x ∈ ∂ᵉs ∩ Ω`, the perimeter measure `|Dχ_s|` of `{x}` is `c`. -/
theorem variationMeasure_singleton_of_finrank_eq_one (hn : finrank ℝ E = 1)
    (hs : NullMeasurableSet s (μ.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter μ U s ≠ ∞)
    (hx : x ∈ essentialBoundary μ s) (hxΩ : x ∈ Ω) :
    variationMeasure μ Ω (s.indicator 1) {⟨x, hxΩ⟩} = μ.addHaarScalarFactor volume := by
  obtain ⟨ρ, hρ, hball, hF⟩ := exists_ball_essentialBoundary_inter_subset hn hs hfin hxΩ
  have hVΩ : (⟨ball x ρ, isOpen_ball⟩ : Opens E) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact hball
  have hWΩ : (⟨ball x ρ \ {x}, isOpen_ball.sdiff isClosed_singleton⟩ : Opens E) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact sdiff_subset.trans hball
  have hV := variationMeasure_preimage_eq_mul_encard_of_finrank_eq_one hn hs hfin hVΩ
  have hW := variationMeasure_preimage_eq_mul_encard_of_finrank_eq_one hn hs hfin hWΩ
  rw [Opens.coe_mk, Subset.antisymm hF (singleton_subset_iff.mpr ⟨hx, mem_ball_self hρ⟩),
    encard_singleton, ENat.toENNReal_one, mul_one] at hV
  rw [Opens.coe_mk, ← inter_sdiff_assoc, sdiff_eq_empty.mpr hF, encard_empty,
    ENat.toENNReal_zero, mul_zero] at hW
  -- the ball is the punctured ball together with its centre
  have hsplit : ((↑) : Ω → E) ⁻¹' ball x ρ = ((↑) : Ω → E) ⁻¹' (ball x ρ \ {x}) ∪ {⟨x, hxΩ⟩} := by
    ext ⟨y, hy⟩
    by_cases hyx : y = x
    · subst hyx; simp [mem_ball_self hρ]
    · simp [hyx]
  have hdisj : Disjoint (((↑) : Ω → E) ⁻¹' (ball x ρ \ {x})) {⟨x, hxΩ⟩} :=
    disjoint_singleton_right.mpr fun h ↦ (mem_preimage.mp h).2 (mem_singleton x)
  rwa [hsplit, measure_union hdisj (measurableSet_singleton _), hW, zero_add] at hV

/-! ### Dimension at most one -/

/-- **In dimension at most one, the reduced boundary lies in the essential boundary**, for every
set `s` and open set `Ω`. For every dimension see
`TauCeti.reducedBoundary_subset_essentialBoundary`. -/
theorem reducedBoundary_subset_essentialBoundary_of_finrank_le_one (hn : finrank ℝ E ≤ 1) :
    reducedBoundary μ Ω s ⊆ essentialBoundary μ s := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with hn | hn
  · simp [reducedBoundary_eq_empty_of_finrank_eq_zero hn]
  intro x hx
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  obtain ⟨ρ, hρ, hball, hF⟩ :=
    exists_ball_essentialBoundary_inter_subset hn hs hfin (reducedBoundary_subset hx)
  by_contra hxb
  have hVΩ : (⟨ball x ρ, isOpen_ball⟩ : Opens E) ≤ Ω := by
    rw [← SetLike.coe_subset_coe, Opens.coe_mk]
    exact hball
  have hF0 : essentialBoundary μ s ∩ ball x ρ = ∅ :=
    eq_empty_of_forall_notMem fun y hy ↦ hxb (by rw [← mem_singleton_iff.mp (hF hy)]; exact hy.1)
  have hV := variationMeasure_preimage_eq_mul_encard_of_finrank_eq_one hn hs hfin hVΩ
  rw [Opens.coe_mk, hF0, encard_empty, ENat.toENNReal_zero, mul_zero] at hV
  refine variationMeasure_preimage_closedBall_ne_zero hx (half_pos hρ) (measure_mono_null ?_ hV)
  exact preimage_mono (closedBall_subset_ball (half_lt_self hρ))

/-- **In dimension at most one, the reduced and essential boundaries agree.** For `s`
null-measurable and of locally finite perimeter in the open set `Ω`, the reduced boundary of `s` in
`Ω` is the set of its essential boundary points in `Ω`. In dimension at least two they agree up to
an `Hⁿ⁻¹`-null set (`TauCeti.essentialBoundary_inter_ae_eq_reducedBoundary`). -/
theorem reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one (hn : finrank ℝ E ≤ 1)
    (hs : NullMeasurableSet s (μ.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter μ U s ≠ ∞) :
    reducedBoundary μ Ω s = essentialBoundary μ s ∩ Ω := by
  refine Subset.antisymm (fun x hx ↦ ⟨reducedBoundary_subset_essentialBoundary_of_finrank_le_one
    hn hx, reducedBoundary_subset hx⟩) fun x ⟨hx, hxΩ⟩ ↦ ?_
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with hn | hn
  · have := finrank_zero_iff.1 hn
    rw [mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior] at hx
    exact ((hasDensityAt_zero_or_one_of_subsingleton s x).elim hx.2 hx.1).elim
  by_contra hxr
  have hnull := ae_iff.mp (ae_mem_reducedBoundary (μ := μ) (Ω := Ω) (s := s))
  have h0 : variationMeasure μ Ω (s.indicator 1) {⟨x, hxΩ⟩} = 0 :=
    measure_mono_null (singleton_subset_iff.mpr hxr) hnull
  rw [variationMeasure_singleton_of_finrank_eq_one hn hs hfin hx hxΩ, ENNReal.coe_eq_zero] at h0
  exact (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne' h0

/-- **Densities in dimension at most one.** A set `s`, null-measurable and of locally finite
perimeter in the open set `Ω`, has density `0`, `1/2` or `1` at every point of `Ω`, and density
`1/2` exactly on its reduced boundary. In dimension at least two this holds off an `Hⁿ⁻¹`-null
set (`TauCeti.ae_forall_exists_hasDensityAt`). -/
theorem exists_hasDensityAt_of_finrank_le_one (hn : finrank ℝ E ≤ 1)
    (hs : NullMeasurableSet s (μ.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter μ U s ≠ ∞)
    (hx : x ∈ Ω) :
    ∃ d : ℝ≥0∞, (d = 0 ∨ d = 1 / 2 ∨ d = 1) ∧ HasDensityAt μ s x d ∧
      (d = 1 / 2 ↔ x ∈ reducedBoundary μ Ω s) := by
  have hne : (0 : ℝ≥0∞) ≠ 1 / 2 := (ENNReal.half_pos one_ne_zero).ne
  have hne1 : (1 : ℝ≥0∞) ≠ 1 / 2 :=
    (ENNReal.half_lt_self one_ne_zero ENNReal.one_ne_top).ne'
  obtain ⟨d, hd, hdens⟩ : ∃ d : ℝ≥0∞, (d = 0 ∨ d = 1 / 2 ∨ d = 1) ∧ HasDensityAt μ s x d := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hn with hn | hn
    · have := finrank_zero_iff.1 hn
      rcases hasDensityAt_zero_or_one_of_subsingleton (μ := μ) s x with h | h
      · exact ⟨0, Or.inl rfl, h⟩
      · exact ⟨1, Or.inr (Or.inr rfl), h⟩
    · exact exists_hasDensityAt_of_finrank_eq_one hn hs hfin hx
  refine ⟨d, hd, hdens, ?_⟩
  rw [reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one hn hs hfin, mem_inter_iff,
    mem_essentialBoundary, mem_essentialInterior, mem_essentialExterior]
  constructor
  · rintro rfl
    exact ⟨⟨fun h => hne1 (h.unique hdens), fun h => hne (h.unique hdens)⟩, hx⟩
  · rintro ⟨⟨h1, h0⟩, -⟩
    rcases hd with rfl | h | rfl
    · exact (h0 hdens).elim
    · exact h
    · exact (h1 hdens).elim

/-- **Points of the reduced boundary have density one half, in dimension at most one.** For every
dimension see `TauCeti.hasDensityAt_of_mem_reducedBoundary`. -/
theorem hasDensityAt_of_mem_reducedBoundary_of_finrank_le_one (hn : finrank ℝ E ≤ 1)
    (hx : x ∈ reducedBoundary μ Ω s) : HasDensityAt μ s x (1 / 2) := by
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  obtain ⟨d, -, hdens, hd⟩ := exists_hasDensityAt_of_finrank_le_one hn
    (nullMeasurableSet_restrict_of_mem_reducedBoundary hx) hfin (reducedBoundary_subset hx)
  exact hd.2 hx ▸ hdens

/-- **The perimeter measure in dimension one is a multiple of counting measure.** Let `E` have
dimension one and let `μ = c • volume`. For `s` null-measurable and of locally finite perimeter in
the open set `Ω`, the perimeter measure `|Dχ_s|` of `s` in `Ω` is `c` times counting measure on the
essential boundary points of `s` in `Ω`. -/
theorem variationMeasure_eq_smul_count_restrict_of_finrank_eq_one (hn : finrank ℝ E = 1)
    (hs : NullMeasurableSet s (μ.restrict Ω))
    (hfin : ∀ K, IsCompact K → K ⊆ Ω → ∃ U : Opens E, K ⊆ (U : Set E) ∧ perimeter μ U s ≠ ∞) :
    variationMeasure μ Ω (s.indicator 1) =
      μ.addHaarScalarFactor volume •
        Measure.count.restrict (((↑) : Ω → E) ⁻¹' essentialBoundary μ s) := by
  set B : Set Ω := ((↑) : Ω → E) ⁻¹' essentialBoundary μ s
  have hBr : B = ((↑) : Ω → E) ⁻¹' reducedBoundary μ Ω s := by
    rw [reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one hn.le hs hfin,
      preimage_inter, Subtype.coe_preimage_self, inter_univ]
  have hB : B.Countable := hBr ▸
    (countable_reducedBoundary_of_finrank_le_one hn.le).preimage Subtype.val_injective
  have hconc : variationMeasure μ Ω (s.indicator 1) Bᶜ = 0 :=
    hBr ▸ ae_iff.mp (ae_mem_reducedBoundary (μ := μ) (Ω := Ω) (s := s))
  ext A hA
  have hAB : (A ∩ B).Countable := hB.mono inter_subset_right
  rw [smul_apply, Measure.restrict_apply hA,
    ← measure_inter_add_sdiff₀ (t := B) A hB.measurableSet.nullMeasurableSet,
    measure_mono_null (sdiff_subset_compl A B) hconc, add_zero]
  have key : ∀ ν : Measure Ω, ν (A ∩ B) = ∑' b : ↥(A ∩ B), ν {(b : Ω)} := fun ν ↦ by
    simpa using (tsum_measure_preimage_singleton hAB (f := id)
      (fun y _ ↦ measurableSet_singleton y) (μ := ν)).symm
  rw [key, key, ENNReal.smul_def, smul_eq_mul, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun b ↦ ?_
  rw [Measure.count_singleton, mul_one]
  exact variationMeasure_singleton_of_finrank_eq_one hn hs hfin b.property.2 _

/-- **De Giorgi's structure theorem in dimension at most one.** In dimension `n ≤ 1`, for every set
`s` and open set `Ω`, the perimeter measure `|Dχ_s|` of `s` in `Ω` is the zero-dimensional Euclidean
Hausdorff measure, counting measure, restricted to the reduced boundary of `s` and transported to
the subtype `Ω`. For every dimension see
`TauCeti.variationMeasure_eq_comap_restrict_reducedBoundary`. -/
theorem variationMeasure_eq_comap_restrict_reducedBoundary_of_finrank_le_one
    (hn : finrank ℝ E ≤ 1) :
    variationMeasure volume Ω (s.indicator 1) =
      ((μHE[finrank ℝ E - 1] : Measure E).restrict (reducedBoundary volume Ω s)).comap
        ((↑) : Ω → E) := by
  rcases (reducedBoundary volume Ω s).eq_empty_or_nonempty with hR | ⟨x, hx⟩
  · -- the perimeter measure is concentrated on the empty reduced boundary
    have h0 : variationMeasure volume Ω (s.indicator 1)
        {y : Ω | (y : E) ∈ reducedBoundary volume Ω s}ᶜ = 0 := ae_mem_reducedBoundary
    simp only [hR, mem_empty_iff_false, ofPred_false, compl_empty,
      Measure.measure_univ_eq_zero] at h0
    rw [h0, hR, Measure.restrict_empty, Measure.comap_zero]
  have hn1 : finrank ℝ E = 1 := (Nat.le_one_iff_eq_zero_or_eq_one.1 hn).resolve_left fun h0 => by
    simp [reducedBoundary_eq_empty_of_finrank_eq_zero h0] at hx
  have hs := nullMeasurableSet_restrict_of_mem_reducedBoundary hx
  obtain ⟨-, hfin⟩ := locallyIntegrableOn_and_totalVariationOn_ne_top_of_mem_reducedBoundary hx
  simp only [← perimeter_def] at hfin
  have hemb : MeasurableEmbedding ((↑) : Ω → E) :=
    MeasurableEmbedding.subtypeVal Ω.isOpen.measurableSet
  have hBe : ((↑) : Ω → E) ⁻¹' essentialBoundary volume s =
      ((↑) : Ω → E) ⁻¹' reducedBoundary volume Ω s := by
    rw [reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one hn hs hfin, preimage_inter,
      Subtype.coe_preimage_self, inter_univ]
  set B : Set Ω := ((↑) : Ω → E) ⁻¹' reducedBoundary volume Ω s
  have hB : B.Countable :=
    (countable_reducedBoundary_of_finrank_le_one hn).preimage Subtype.val_injective
  ext A hA
  -- `|Dχ_s|` counts the reduced boundary points in `A`
  have hcount : variationMeasure volume Ω (s.indicator 1) A = (A ∩ B).encard := by
    rw [variationMeasure_eq_smul_count_restrict_of_finrank_eq_one hn1 hs hfin,
      Measure.addHaarScalarFactor_self, one_smul, hBe, Measure.restrict_apply hA,
      Measure.count_apply (hA.inter hB.measurableSet)]
  -- `H⁰` counts the reduced boundary points in the image of `A`
  have hH : (μHE[finrank ℝ E - 1] : Measure E).restrict (reducedBoundary volume Ω s) ((↑) '' A) =
      ((↑) '' A ∩ reducedBoundary volume Ω s).encard := by
    rw [Measure.restrict_apply (hemb.measurableSet_image' hA), hn1, Nat.sub_self,
      euclideanHausdorffMeasure_zero_apply]
  -- the reduced boundary points in the image of `A` are the image of those in `A`
  rw [hemb.comap_apply, hcount, hH, ← image_inter_preimage,
    Subtype.val_injective.injOn.encard_image]

end TauCeti
