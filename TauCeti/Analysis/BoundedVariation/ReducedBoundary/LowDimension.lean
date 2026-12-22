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

A linear isometry with `ℝ` transports the count of essential boundary points
(`TauCeti.Real.perimeter_eq_encard_essentialBoundary_inter_of_le`) to `E`. So the essential boundary
is locally finite in `Ω`, and a small ball around a point `x` of `Ω` meets it at most in `x`. On the
line, `s` is then almost everywhere `∅`, everything, or a half-line ending at `x` on the ball, which
gives the density (`TauCeti.Real.exists_hasDensityAt_of_forall_mem_ball`). If `x` is not an
essential boundary point, the perimeter measure of the ball vanishes, while every point of the
reduced boundary charges each closed ball around it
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

namespace Real

variable {s : Set ℝ} {x : ℝ}

/-- The half-line `(x, ∞)` has density `1/2` at its endpoint. -/
theorem hasDensityAt_Ioi (x : ℝ) : HasDensityAt volume (Ioi x) x (1 / 2) := by
  refine hasDensityAt_iff.2 (tendsto_const_nhds.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have hI : Ioi x ∩ closedBall x r = Ioc x (x + r) := by
    rw [Real.closedBall_eq_Icc]
    ext y
    simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
    constructor
    · rintro ⟨h1, -, h2⟩
      exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by linarith, h2⟩
  have hr2 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.2 hr).ne'
  rw [hI, Real.volume_Ioc, Real.volume_closedBall, add_sub_cancel_left,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  exact (ENNReal.mul_div_mul_right 1 2 hr2 ENNReal.ofReal_ne_top).symm.trans (by rw [one_mul])

/-- The half-line `(-∞, x)` has density `1/2` at its endpoint. -/
theorem hasDensityAt_Iio (x : ℝ) : HasDensityAt volume (Iio x) x (1 / 2) := by
  have h := (hasDensityAt_Ioi x).compl measurableSet_Ioi.nullMeasurableSet
    (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x)
  rw [one_div, ENNReal.one_sub_inv_two, ← one_div, compl_Ioi] at h
  exact h.congr_ae Iio_ae_eq_Iic.symm

/-- **Densities at an isolated essential boundary point.** If no point of `B(x, ε)` other than `x`
lies in the essential boundary of a null-measurable set `s ⊆ ℝ`, then `s` has density `0`, `1/2` or
`1` at `x`: on the ball, `s` is almost everywhere `∅`, everything, or a half-line ending at `x`. -/
theorem exists_hasDensityAt_of_forall_mem_ball (hs : NullMeasurableSet s) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ y ∈ ball x ε, y ∈ essentialBoundary volume s → y = x) :
    ∃ d : ℝ≥0∞, (d = 0 ∨ d = 1 / 2 ∨ d = 1) ∧ HasDensityAt volume s x d := by
  have hball : ∀ {y}, y ∈ ball x ε ↔ x - ε < y ∧ y < x + ε := by
    intro y; rw [Real.ball_eq_Ioo, mem_Ioo]
  -- a set agreeing with `s` almost everywhere on the ball has the densities of `s` at `x`
  have key {t : Set ℝ} {d : ℝ≥0∞} (hd : HasDensityAt volume t x d)
      (ht : ∀ᵐ y ∂(volume : Measure ℝ), y ∈ ball x ε → y ≠ x → (y ∈ s ↔ y ∈ t)) :
      HasDensityAt volume s x d := by
    have hloc (u : Set ℝ) : (u ∩ ball x ε : Set ℝ) =ᶠ[𝓝 x] u := by
      refine eventuallyEqSet_iff.2 ?_
      filter_upwards [ball_mem_nhds x hε] with y hy
      simp [hy]
    have hne : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by
      simpa using (measure_eq_zero_iff_ae_notMem.1 (measure_singleton x))
    refine ((hd.congr_of_eventuallyEq (hloc t).symm).congr_ae ?_).congr_of_eventuallyEq (hloc s)
    refine eventuallyEqSet_iff.2 ?_
    filter_upwards [ht, hne] with y hy hyx
    exact and_congr_left fun hyB => (hy hyB hyx).symm
  have hL := measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero hs
    (a := x - ε) (b := x) fun y hy hyb =>
      hy.2.ne (h y (hball.2 ⟨hy.1, by linarith [hy.1, hy.2]⟩) hyb)
  have hR := measure_inter_Ioo_eq_zero_or_measure_Ioo_sdiff_eq_zero hs
    (a := x) (b := x + ε) fun y hy hyb =>
      hy.1.ne' (h y (hball.2 ⟨by linarith [hy.1, hy.2], hy.2⟩) hyb)
  simp only [measure_eq_zero_iff_ae_notMem, mem_inter_iff, Set.mem_sdiff, mem_Ioo, not_and,
    not_not] at hL hR
  rcases hL with hL | hL <;> rcases hR with hR | hR
  · refine ⟨0, Or.inl rfl, key (t := ∅) (by simp [hasDensityAt_iff]) ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    refine iff_of_false (fun hys => ?_) (notMem_empty y)
    rcases hyx.lt_or_gt with hlt | hgt
    · exact hL hys (hball.1 hyB).1 hlt
    · exact hR hys hgt (hball.1 hyB).2
  · refine ⟨1 / 2, Or.inr (Or.inl rfl), key (hasDensityAt_Ioi x) ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    rcases hyx.lt_or_gt with hlt | hgt
    · exact iff_of_false (fun hys => hL hys (hball.1 hyB).1 hlt) (by simpa using hlt.le)
    · exact iff_of_true (hR ⟨hgt, (hball.1 hyB).2⟩) hgt
  · refine ⟨1 / 2, Or.inr (Or.inl rfl), key (hasDensityAt_Iio x) ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    rcases hyx.lt_or_gt with hlt | hgt
    · exact iff_of_true (hL ⟨(hball.1 hyB).1, hlt⟩) hlt
    · exact iff_of_false (fun hys => hR hys hgt (hball.1 hyB).2) (by simpa using hgt.le)
  · refine ⟨1, Or.inr (Or.inr rfl), key (t := univ) (hasDensityAt_one_of_measure_compl_eq_zero
      (Metric.eventually_measure_closedBall_ne_zero_ne_top volume x) (by simp)) ?_⟩
    filter_upwards [hL, hR] with y hL hR hyB hyx
    simp only [mem_univ, iff_true]
    rcases hyx.lt_or_gt with hlt | hgt
    · exact hL ⟨(hball.1 hyB).1, hlt⟩
    · exact hR ⟨hgt, (hball.1 hyB).2⟩

end Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Opens E}
  {s : Set E} {x : E}

/-! ### Dimension one -/

/-- A one-dimensional inner product space is linearly isometric to the line. -/
private noncomputable def lineEquiv (hn : finrank ℝ E = 1) : ℝ ≃ₗᵢ[ℝ] E :=
  (OrthonormalBasis.singleton (Fin 1) ℝ).equiv (stdOrthonormalBasis ℝ E) (finCongr hn.symm)

/-- The isometry with the line carries the essential boundary for `μ` to the one for Lebesgue
measure. -/
private theorem essentialBoundary_preimage_lineEquiv (hn : finrank ℝ E = 1) (s : Set E) :
    essentialBoundary volume (lineEquiv hn ⁻¹' s) = lineEquiv hn ⁻¹' essentialBoundary μ s := by
  have hc : μ.addHaarScalarFactor volume ≠ 0 :=
    (Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure μ volume).ne'
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, essentialBoundary_smul_measure hc]
  exact essentialBoundary_preimage_isometryEquiv (lineEquiv hn).toIsometryEquiv
    (lineEquiv hn).measurePreserving s

/-- **The perimeter in dimension one counts essential boundary points.** Let `E` have dimension one
and let `μ = c • volume`. For `s` null-measurable on `Ω` and an open set `U ⊆ Ω`,
`P(s; U) = c #(∂ᵉs ∩ U)`. -/
theorem perimeter_eq_mul_encard_essentialBoundary_inter_of_finrank_eq_one (hn : finrank ℝ E = 1)
    (hs : NullMeasurableSet s (μ.restrict Ω)) {U : Opens E} (hU : U ≤ Ω) :
    perimeter μ U s =
      μ.addHaarScalarFactor volume * (essentialBoundary μ s ∩ U).encard := by
  have hvμ : volume ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure volume μ
  set e := lineEquiv hn
  have he : MeasurePreserving e := e.measurePreserving
  have hcoe (V : Opens E) : ((Opens.comap (ContinuousMap.ofClass e) V : Opens ℝ) : Set ℝ) =
      e ⁻¹' V := Opens.coe_comap _ _
  conv_lhs => rw [Measure.isAddLeftInvariant_eq_smul μ volume]
  rw [perimeter_def, totalVariationOn_smul_measure, ← perimeter_def,
    ← e.perimeter_comap he e.symm.continuous.measurable,
    Real.perimeter_eq_encard_essentialBoundary_inter_of_le
      (Ω := Opens.comap (ContinuousMap.ofClass e) Ω) ?_ (Opens.comap_mono _ hU),
    hcoe, essentialBoundary_preimage_lineEquiv (μ := μ) hn, ← preimage_inter,
    encard_preimage_of_injective_subset_range e.injective (by simp [e.surjective.range_eq])]
  rw [hcoe]
  exact (hs.mono_ac (hvμ.restrict _)).preimage
    (he.restrict_preimage Ω.isOpen.measurableSet).quasiMeasurePreserving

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
  set e := lineEquiv hn with he_def
  have he : MeasurePreserving e := e.measurePreserving
  have hs' : NullMeasurableSet (s ∩ Ω) volume :=
    ((nullMeasurableSet_restrict Ω.isOpen.measurableSet.nullMeasurableSet).1 hs).mono_ac hvμ
  obtain ⟨d, hd, hdens⟩ := Real.exists_hasDensityAt_of_forall_mem_ball (x := e.symm x)
    (hs'.preimage he.quasiMeasurePreserving) hρ fun y hy hyb => by
      rw [essentialBoundary_preimage_lineEquiv (μ := μ) hn, mem_preimage, ← he_def] at hyb
      have hyx : e y ∈ ball x ρ := by
        rwa [mem_ball, ← e.symm.dist_map, e.symm_apply_apply, ← mem_ball]
      have hyb' := (mem_essentialBoundary_inter_iff_of_mem_nhds
        (Ω.isOpen.mem_nhds (hball hyx))).1 hyb
      rw [← mem_singleton_iff.1 (hF ⟨hyb', hyx⟩), e.symm_apply_apply]
  refine ⟨d, hd, ?_⟩
  have h := (hasDensityAt_preimage_isometryEquiv e.toIsometryEquiv he).1 hdens
  rw [← hasDensityAt_smul_measure hc, ← Measure.isAddLeftInvariant_eq_smul μ volume] at h
  have hxe : e.toIsometryEquiv (e.symm x) = x := e.apply_symm_apply x
  rw [hxe] at h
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

omit [μ.IsAddHaarMeasure] in
/-- In dimension zero there are no reduced boundary points, since there are no unit vectors. -/
private theorem reducedBoundary_eq_empty_of_finrank_eq_zero (hn : finrank ℝ E = 0) :
    reducedBoundary μ Ω s = ∅ := by
  have := finrank_zero_iff.1 hn
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨-, ν, hν, -⟩ := mem_reducedBoundary.1 hx
  rw [Subsingleton.elim ν 0, norm_zero] at hν
  exact zero_ne_one hν

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- On a one-point space every set is open, so it has density `0` or `1` at the point. -/
private theorem hasDensityAt_zero_or_one_of_subsingleton [Subsingleton E]
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] (s : Set E) (x : E) :
    HasDensityAt μ s x 0 ∨ HasDensityAt μ s x 1 := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact Or.inl (by simp [hasDensityAt_iff])
  · rw [Subsingleton.eq_univ_of_nonempty hs]
    exact Or.inr (hasDensityAt_one_of_measure_compl_eq_zero
      (Metric.eventually_measure_closedBall_ne_zero_ne_top μ x) (by simp))

/-- **In dimension at most one, the reduced boundary lies in the essential boundary**, for every
set `s` and open set `Ω`. For dimension at least two see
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

/-- **Points of the reduced boundary have density one half, in dimension at most one.** For
dimension at least two see `TauCeti.hasDensityAt_of_mem_reducedBoundary`. -/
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
the subtype `Ω`. The case of dimension at least two is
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
  have hR := reducedBoundary_eq_essentialBoundary_inter_of_finrank_le_one hn hs hfin
  have hRc := countable_reducedBoundary_of_finrank_le_one (μ := volume) (Ω := Ω) (s := s) hn
  ext A hA
  have hpre : ((↑) : Ω → E) ⁻¹' essentialBoundary volume s =
      ((↑) : Ω → E) ⁻¹' reducedBoundary volume Ω s := by
    rw [hR, preimage_inter, Subtype.coe_preimage_self, inter_univ]
  rw [hemb.comap_apply, Measure.restrict_apply (hemb.measurableSet_image' hA), hn1, Nat.sub_self,
    euclideanHausdorffMeasure_zero_apply,
    variationMeasure_eq_smul_count_restrict_of_finrank_eq_one hn1 hs hfin,
    Measure.addHaarScalarFactor_self, one_smul, Measure.restrict_apply hA, hpre,
    Measure.count_apply (hA.inter (hRc.preimage Subtype.val_injective).measurableSet),
    ← image_inter_preimage, Subtype.val_injective.injOn.encard_image]

end TauCeti
