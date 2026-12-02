/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.BoundedVariation.Perimeter.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.BoundedVariation.Coarea
import TauCeti.Analysis.BoundedVariation.Convex
import TauCeti.Analysis.BoundedVariation.Dilation
import TauCeti.Analysis.BoundedVariation.Translation
import TauCeti.Analysis.Calculus.FDeriv.InfDist
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Module
import TauCeti.Analysis.Convex.Parallel
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.Normed.Module.Ball
import TauCeti.Geometry.Euclidean.Volume.SurfaceArea
import TauCeti.Topology.MetricSpace.Thickening

/-!
# The volume of parallel sets as an integral of perimeters

Let `μ` be an additive Haar measure on a finite-dimensional real inner product space `E`. For every
set `s` and every radius `r`, the volume of the open shell around the closure of `s` is the
integral of the perimeters of the closed parallel sets of `s`:

`μ(s_r \ closure s) = ∫_0^r P(cthickening t s) dt`,

where `s_r = Metric.thickening r s` is the open `r`-neighbourhood of `s`
(`TauCeti.measure_thickening_sdiff_closure_eq_setLIntegral_perimeter`). For bounded `s` the closed
neighbourhood has the same shell volume
(`TauCeti.measure_cthickening_sdiff_closure_eq_setLIntegral_perimeter`). No measurability, finite
perimeter or regularity hypothesis on `s` is needed.

For a compact set `K` the closed neighbourhoods are the outer parallel sets
`K + t • closedBall 0 1`. If the perimeters of these parallel sets are upper semicontinuous at
`t = 0`, that is `limsup_{t → 0⁺} P(K + t • closedBall 0 1) ≤ P(K) < ∞`, then the volume of the
parallel sets has right derivative `P(K)` at `t = 0`
(`IsCompact.hasDerivWithinAt_measureReal_add_smul_closedBall`). This complements
`IsCompact.perimeter_le_of_hasDerivWithinAt`, which bounds `P(K)` by that derivative for every
compact set. Some hypothesis of this kind is needed: a segment in the plane has perimeter zero,
while its parallel perimeters tend to twice its length.

Compact convex sets with nonempty interior satisfy this hypothesis, so their parallel volume has
right derivative `P(K)` at `t = 0` (`Convex.hasDerivWithinAt_measureReal_add_smul_closedBall`).
If the closed ball of radius `ρ` about `x₀` lies in `K`, then convexity puts
`K + t • closedBall 0 1` inside the image of `K` under the homothety with centre `x₀` and ratio
`1 + t / ρ`. Perimeter is monotone under inclusion of convex sets
(`Convex.perimeter_le_of_subset`) and scales by `(1 + t / ρ)^(n - 1)` under this homothety.

When `μ` is the Euclidean `volume`, the same right derivative is the surface area
`Hⁿ⁻¹(frontier K)` of `K`, measured by the normalized Euclidean Hausdorff measure
(`Convex.hasDerivWithinAt_volume_real_add_smul_closedBall`). Comparing the two derivatives
identifies the perimeter of a convex body with respect to `volume` with its surface area,
`P(K) = Hⁿ⁻¹(frontier K)` (`Convex.perimeter_eq_euclideanHausdorffMeasure_frontier`).

The shell formula is the coarea formula
`LocallyLipschitzOn.lintegral_perimeter_eq_setLIntegral_enorm_fderiv` for the truncated distance
`x ↦ min (infDist x s) r`. Its superlevel sets at levels `0 ≤ t < r` are the complements of the
closed parallel sets, and its derivative has norm one almost everywhere on the shell
(`TauCeti.norm_fderiv_infDist_ae_eq_indicator`) and vanishes almost everywhere off it. The
derivative statement is then the fundamental theorem of calculus at a point of continuity.

## Main results

* `TauCeti.measure_thickening_sdiff_closure_eq_setLIntegral_perimeter`: the open shell volume is
  the integral of the perimeters of the closed parallel sets.
* `TauCeti.measure_cthickening_sdiff_closure_eq_setLIntegral_perimeter`: the same for the closed
  shell around a bounded set.
* `IsCompact.hasDerivWithinAt_measureReal_add_smul_closedBall`: the right derivative at zero of
  the parallel volume of a compact set is its perimeter, when the parallel perimeters are upper
  semicontinuous at zero.
* `Convex.hasDerivWithinAt_measureReal_add_smul_closedBall`: the right derivative at zero of the
  parallel volume of a compact convex set with nonempty interior is its perimeter.
* `Convex.perimeter_eq_euclideanHausdorffMeasure_frontier`: the perimeter with respect to
  `volume` of a bounded convex set with nonempty interior is the Hausdorff measure of its frontier.

## References

* L. Ambrosio, N. Fusco, D. Pallara, *Functions of Bounded Variation and Free Discontinuity
  Problems*, Section 2.13, for Minkowski content.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §5.5.
-/

public section

noncomputable section

open MeasureTheory Metric Filter Set TopologicalSpace
open scoped ENNReal Pointwise Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The perimeter of the closed `t`-neighbourhood of a set is measurable in `t`. -/
private theorem measurable_perimeter_cthickening (s : Set E) :
    Measurable fun t => perimeter μ ⊤ (cthickening t s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp only [cthickening_empty, perimeter_empty, measurable_const]
  have hfun : (fun t => perimeter μ ⊤ (cthickening t s)) =
      (Iio 0).piecewise (fun _ => perimeter μ ⊤ (closure s))
        (fun t => perimeter μ ⊤ {x | t < infDist x s}) := by
    ext t
    by_cases ht : t < 0
    · rw [piecewise_eq_of_mem _ _ _ ht, cthickening_of_nonpos ht.le]
    · rw [piecewise_eq_of_notMem _ _ _ ht, ← perimeter_compl (s := cthickening t s),
        compl_cthickening_eq_setOf_lt_infDist hs (not_lt.1 ht)]
  rw [hfun]
  exact measurable_const.piecewise measurableSet_Iio
    (measurable_perimeter_setOf_lt (continuous_infDist_pt s).aemeasurable)

/-- Almost everywhere, the derivative of the truncated distance `x ↦ min (infDist x s) r` has norm
one on the open shell `thickening r s \ closure s` and vanishes off it. -/
private theorem enorm_fderiv_min_infDist_ae_eq {s : Set E} (hs : s.Nonempty) {r : ℝ} :
    (fun x => ‖fderiv ℝ (fun y => min (infDist y s) r) x‖ₑ) =ᵐ[μ]
      (thickening r s \ closure s).indicator 1 := by
  filter_upwards [norm_fderiv_infDist_ae_eq_indicator (μ := μ) hs] with x hx
  by_cases hcl : x ∈ closure s
  · -- On the closure the truncated distance attains its minimum.
    have hmin : IsLocalMin (fun y => min (infDist y s) r) x := by
      refine Eventually.of_forall fun y => ?_
      simp only [(mem_closure_iff_infDist_zero hs).1 hcl]
      exact min_le_min_right r infDist_nonneg
    rw [hmin.fderiv_eq_zero, indicator_of_notMem
      (fun h : x ∈ thickening r s \ closure s => h.2 hcl)]
    -- The `ENorm` instance on the derivative is reached through a different instance path than
    -- the one `eNorm_zero` is stated for, so the lemma is applied at the explicit type.
    exact (eNorm_eq_zero (a := (0 : E →L[ℝ] ℝ))).2 rfl
  by_cases hr : r ≤ infDist x s
  · -- Far from `s` the truncated distance attains its maximum.
    have hmax : IsLocalMax (fun y => min (infDist y s) r) x :=
      Eventually.of_forall fun y => by simp [min_eq_right hr]
    have hth : x ∉ thickening r s := by
      rw [mem_thickening_iff_infDist_lt hs]
      exact not_lt.2 hr
    rw [hmax.fderiv_eq_zero, indicator_of_notMem
      (fun h : x ∈ thickening r s \ closure s => hth h.1)]
    exact (eNorm_eq_zero (a := (0 : E →L[ℝ] ℝ))).2 rfl
  -- On the shell the truncated distance is the distance near `x`.
  replace hr := not_le.1 hr
  have hloc : (fun y => min (infDist y s) r) =ᶠ[𝓝 x] (infDist · s) := by
    filter_upwards [(continuous_infDist_pt s).continuousAt.eventually_lt continuousAt_const hr]
      with y hy using min_eq_left hy.le
  have hmem : x ∈ thickening r s \ closure s := ⟨(mem_thickening_iff_infDist_lt hs).2 hr, hcl⟩
  rw [hloc.fderiv_eq, indicator_of_mem hmem, ← ofReal_norm, hx, indicator_of_mem hcl]
  simp

/-- **The volume of a parallel shell is the integral of the parallel perimeters.** Against an
additive Haar measure, for every set `s` and every `r`, the volume of the open shell
`thickening r s \ closure s` is the integral over `0 < t < r` of the perimeters of the closed
`t`-neighbourhoods of `s`. -/
theorem measure_thickening_sdiff_closure_eq_setLIntegral_perimeter (s : Set E) (r : ℝ) :
    μ (thickening r s \ closure s) = ∫⁻ t in Ioo 0 r, perimeter μ ⊤ (cthickening t s) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [thickening_of_nonpos hr, Ioo_eq_empty_of_le hr]
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [perimeter_empty]
  set u : E → ℝ := fun y => min (infDist y s) r
  have hlip : LipschitzWith 1 u := (lipschitz_infDist_pt (s := s)).min_const r
  have hcoarea := (hlip.locallyLipschitz.locallyLipschitzOn (s := ((⊤ : Opens E) : Set E))
    ).lintegral_perimeter_eq_setLIntegral_enorm_fderiv (μ := μ)
  -- The superlevel sets of `u` at levels `0 ≤ t < r` are complements of closed parallel sets;
  -- the other levels give the whole space or the empty set.
  have hlevel : (fun t => perimeter μ ⊤ {x | t < u x}) =
      (Ico 0 r).indicator fun t => perimeter μ ⊤ (cthickening t s) := by
    ext t
    by_cases ht : t ∈ Ico 0 r
    · rw [indicator_of_mem ht, ← perimeter_compl (s := cthickening t s),
        compl_cthickening_eq_setOf_lt_infDist hs ht.1]
      congr 1
      ext x
      simp [u, lt_min_iff, ht.2]
    rw [indicator_of_notMem ht]
    rcases not_and_or.1 ht with ht | ht
    · have : {x | t < u x} = univ :=
        eq_univ_of_forall fun x => (not_le.1 ht).trans_le (le_min infDist_nonneg hr.le)
      rw [this, perimeter_univ]
    · have : {x | t < u x} = ∅ :=
        eq_empty_of_forall_notMem fun x hx => ht ((hx : t < u x).trans_le (min_le_right _ _))
      rw [this, perimeter_empty]
  rw [hlevel, lintegral_indicator measurableSet_Ico, Opens.coe_top, Measure.restrict_univ,
    lintegral_congr_ae (enorm_fderiv_min_infDist_ae_eq hs),
    lintegral_indicator_one (isOpen_thickening.measurableSet.diff
      isClosed_closure.measurableSet)] at hcoarea
  rw [← hcoarea]
  exact setLIntegral_congr Ioo_ae_eq_Ico.symm

/-- **The volume of a closed parallel shell is the integral of the parallel perimeters.** Against
an additive Haar measure, for every bounded set `s` and every `r`, the volume of the closed shell
`cthickening r s \ closure s` is the integral over `0 < t < r` of the perimeters of the closed
`t`-neighbourhoods of `s`. -/
theorem measure_cthickening_sdiff_closure_eq_setLIntegral_perimeter {s : Set E}
    (hs : Bornology.IsBounded s) (r : ℝ) :
    μ (cthickening r s \ closure s) = ∫⁻ t in Ioo 0 r, perimeter μ ⊤ (cthickening t s) := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [cthickening_of_nonpos hr.le, Ioo_eq_empty_of_le hr.le]
  set f : ℝ → ℝ≥0∞ := fun t => perimeter μ ⊤ (cthickening t s)
  set ν : Measure ℝ := volume.withDensity f
  -- Both sides are limits from the right of the corresponding open-shell quantities.
  have hμ : Tendsto (fun ρ => μ (thickening ρ s \ closure s)) (𝓝[>] r)
      (𝓝 (μ (cthickening r s \ closure s))) := by
    have h := tendsto_measure_biInter_gt (μ := μ) (s := fun ρ => thickening ρ s \ closure s)
      (a := r) (fun ρ _ => (isOpen_thickening.measurableSet.diff
        isClosed_closure.measurableSet).nullMeasurableSet)
      (fun i j _ hij => sdiff_subset_sdiff_left (thickening_mono hij s))
      ⟨r + 1, by linarith, ((hs.thickening).measure_lt_top.trans_le' (measure_mono
        sdiff_subset)).ne⟩
    have hinter : (⋂ ρ > r, thickening ρ s \ closure s) = cthickening r s \ closure s := by
      rw [cthickening_eq_iInter_thickening hr]
      ext x
      simp only [mem_iInter, Set.mem_sdiff]
      exact ⟨fun h => ⟨fun ρ hρ => (h ρ hρ).1, (h (r + 1) (by linarith)).2⟩,
        fun h ρ hρ => ⟨h.1 ρ hρ, h.2⟩⟩
    rwa [hinter] at h
  have hν : Tendsto (fun ρ => ν (Ioo 0 ρ)) (𝓝[>] r) (𝓝 (ν (Ioo 0 r))) := by
    have h := tendsto_measure_biInter_gt (μ := ν) (s := fun ρ => Ioo 0 ρ) (a := r)
      (fun ρ _ => measurableSet_Ioo.nullMeasurableSet)
      (fun i j _ hij => Ioo_subset_Ioo_right hij)
      ⟨r + 1, by linarith, by
        rw [withDensity_apply _ measurableSet_Ioo,
          ← measure_thickening_sdiff_closure_eq_setLIntegral_perimeter]
        exact ((hs.thickening).measure_lt_top.trans_le' (measure_mono sdiff_subset)).ne⟩
    have hinter : (⋂ ρ > r, Ioo (0 : ℝ) ρ) = Ioc 0 r := by
      ext t
      simp only [mem_iInter, mem_Ioo, mem_Ioc]
      refine ⟨fun h => ⟨(h (r + 1) (by linarith)).1, le_of_forall_gt fun ρ hρ => (h ρ hρ).2⟩,
        fun h ρ hρ => ⟨h.1, h.2.trans_lt hρ⟩⟩
    rwa [hinter, measure_congr (Ioo_ae_eq_Ioc (μ := ν)).symm] at h
  have heq : (fun ρ => μ (thickening ρ s \ closure s)) = fun ρ => ν (Ioo 0 ρ) := by
    ext ρ
    rw [withDensity_apply _ measurableSet_Ioo,
      measure_thickening_sdiff_closure_eq_setLIntegral_perimeter]
  rw [heq] at hμ
  rw [tendsto_nhds_unique hμ hν, withDensity_apply _ measurableSet_Ioo]

/-- The closed parallel sets of a compact set converge to it in measure, so lower semicontinuity
of the perimeter turns upper semicontinuity of the parallel perimeters at `0` into convergence. -/
private theorem tendsto_perimeter_cthickening {K : Set E} (hK : IsCompact K)
    (hlim : limsup (fun t => perimeter μ ⊤ (cthickening t K)) (𝓝[>] 0) ≤ perimeter μ ⊤ K) :
    Tendsto (fun t => perimeter μ ⊤ (cthickening t K)) (𝓝[>] 0) (𝓝 (perimeter μ ⊤ K)) := by
  have hshell : Tendsto (fun t => μ (cthickening t K \ K)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun t => μ (cthickening t K) - μ K) (𝓝[>] 0) (𝓝 (μ K - μ K)) :=
      ENNReal.Tendsto.sub ((tendsto_measure_cthickening_of_isCompact hK).mono_left
        nhdsWithin_le_nhds) tendsto_const_nhds (Or.inr hK.measure_lt_top.ne)
    rw [tsub_self] at h
    refine h.congr fun t => ?_
    rw [measure_sdiff (self_subset_cthickening K) hK.isClosed.measurableSet.nullMeasurableSet
      hK.measure_lt_top.ne]
  refine tendsto_of_le_liminf_of_limsup_le ?_ hlim
  refine perimeter_le_liminf (Eventually.of_forall fun t =>
    isClosed_cthickening.measurableSet.nullMeasurableSet)
    hK.isClosed.measurableSet.nullMeasurableSet fun C _ _ =>
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hshell (fun _ => zero_le)
        fun t => measure_mono ?_
  rw [symmDiff_of_ge (self_subset_cthickening K)]
  exact inter_subset_left

/-- The real volume of a closed parallel set of a compact set is the volume of the set plus the
integral of the parallel perimeters. -/
private theorem measureReal_cthickening_eq_add_integral_perimeter {K : Set E} (hK : IsCompact K)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real (cthickening t K) =
      μ.real K + ∫ τ in 0..t, (perimeter μ ⊤ (cthickening τ K)).toReal := by
  have hf := measurable_perimeter_cthickening (μ := μ) K
  have hfin : μ (cthickening t K) ≠ ∞ := (hK.cthickening (r := t)).measure_lt_top.ne
  have hint : μ (cthickening t K \ K) = ∫⁻ τ in Ioo 0 t, perimeter μ ⊤ (cthickening τ K) := by
    simpa [hK.isClosed.closure_eq] using
      measure_cthickening_sdiff_closure_eq_setLIntegral_perimeter (μ := μ) hK.isBounded t
  have hlt : ∫⁻ τ in Ioo 0 t, perimeter μ ⊤ (cthickening τ K) ≠ ∞ :=
    hint ▸ measure_ne_top_of_subset sdiff_subset hfin
  rw [intervalIntegral.integral_of_le ht, integral_Ioc_eq_integral_Ioo,
    integral_toReal hf.aemeasurable (ae_lt_top' hf.aemeasurable hlt), ← hint,
    measureReal_def, measureReal_def, measure_sdiff (self_subset_cthickening K)
      hK.isClosed.measurableSet.nullMeasurableSet
      (measure_ne_top_of_subset (self_subset_cthickening K) hfin),
    ENNReal.toReal_sub_of_le (measure_mono (self_subset_cthickening K)) hfin]
  ring

/-- **The first variation of parallel volume is the perimeter.** Against an additive Haar
measure, let `K` be a compact set of finite perimeter whose outer parallel sets
`K + t • closedBall 0 1` have perimeters upper semicontinuous at `t = 0`:
`limsup_{t → 0⁺} P(K + t • closedBall 0 1) ≤ P(K)`. Then the volume of the outer parallel sets has
right derivative `P(K)` at `t = 0`. -/
theorem _root_.IsCompact.hasDerivWithinAt_measureReal_add_smul_closedBall {K : Set E}
    (hK : IsCompact K) (hP : perimeter μ ⊤ K ≠ ∞)
    (hlim : limsup (fun t : ℝ => perimeter μ ⊤ (K + t • closedBall (0 : E) 1)) (𝓝[>] 0) ≤
      perimeter μ ⊤ K) :
    HasDerivWithinAt (fun t : ℝ => μ.real (K + t • closedBall (0 : E) 1))
      (perimeter μ ⊤ K).toReal (Ici 0) 0 := by
  set f : ℝ → ℝ≥0∞ := fun t => perimeter μ ⊤ (cthickening t K)
  have hf0 : f 0 = perimeter μ ⊤ K := by simp [f, hK.isClosed.closure_eq]
  have hlimf : Tendsto f (𝓝[>] 0) (𝓝 (perimeter μ ⊤ K)) := by
    refine tendsto_perimeter_cthickening hK ((limsup_congr ?_).trans_le hlim)
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [hK.add_smul_closedBall_eq_cthickening ht.le]
  have hg : ContinuousWithinAt (fun t => (f t).toReal) (Ioi 0) 0 := by
    simpa [ContinuousWithinAt, hf0, Function.comp_def] using (ENNReal.tendsto_toReal hP).comp hlimf
  -- By the fundamental theorem of calculus, the integral of the parallel perimeters has right
  -- derivative `P(K)` at `0`.
  have hmeas : StronglyMeasurableAtFilter (fun t => (f t).toReal) (𝓝[>] 0) :=
    (measurable_perimeter_cthickening K).ennreal_toReal.stronglyMeasurable
      |>.stronglyMeasurableAtFilter
  have hderiv := (intervalIntegral.integral_hasDerivWithinAt_right (a := 0) (b := 0)
    (s := Ici 0) (t := Ioi 0) IntervalIntegrable.refl hmeas hg).const_add (μ.real K)
  have hvol {t : ℝ} (ht : t ∈ Ici 0) :
      μ.real (K + t • closedBall (0 : E) 1) = μ.real K + ∫ τ in 0..t, (f τ).toReal := by
    rw [hK.add_smul_closedBall_eq_cthickening ht]
    exact measureReal_cthickening_eq_add_integral_perimeter hK ht
  exact (hderiv.congr (fun t ht => hvol ht) (hvol self_mem_Ici)).congr_deriv
    (congrArg ENNReal.toReal hf0)

/-- If a convex set `K` contains the closed ball of radius `ρ > 0` about `x₀`, then for `t ≥ 0`
the parallel set `K + t • closedBall 0 1` lies in the image of `K` under the homothety with centre
`x₀` and ratio `(ρ + t) / ρ`, so its perimeter is at most `(ρ + t) / ρ` to the power `n - 1` times
that of `K`. The factor is written as `a / a ^ n` for the inverse ratio `a = ρ / (ρ + t)`. -/
private theorem _root_.Convex.perimeter_add_smul_closedBall_le {K : Set E} (hKc : Convex ℝ K)
    (hK : IsCompact K) {x₀ : E} {ρ t : ℝ} (hρ : 0 < ρ) (hρK : closedBall x₀ ρ ⊆ K) (ht : 0 ≤ t) :
    perimeter μ ⊤ (K + t • closedBall (0 : E) 1) ≤
      ENNReal.ofReal (ρ / (ρ + t) / (ρ / (ρ + t)) ^ Module.finrank ℝ E) * perimeter μ ⊤ K := by
  set a := ρ / (ρ + t)
  have ha : 0 < a := div_pos hρ (by positivity)
  -- `L` is the preimage of `K` under the inverse homothety `y ↦ a • (y - x₀) + x₀`.
  set L : Set E := (· + -x₀) ⁻¹' ((a • ·) ⁻¹' ((· + x₀) ⁻¹' K))
  have hsub : K + t • closedBall (0 : E) 1 ⊆ L := by
    refine (hKc.add_smul_closedBall_subset_image_homothety hρ hρK ht).trans ?_
    rintro _ ⟨k, hk, rfl⟩
    simp only [L, mem_preimage, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add]
    convert hk using 1
    match_scalars <;> simp only [a] <;> field_simp
    ring
  have hLc : IsClosed L :=
    ((hK.isClosed.preimage (by fun_prop : Continuous (· + x₀))).preimage
      (by fun_prop : Continuous (a • ·))).preimage (by fun_prop : Continuous (· + -x₀))
  have hLμ : μ L ≠ ∞ := by
    rw [measure_preimage_add_right, Measure.addHaar_preimage_smul μ ha.ne',
      measure_preimage_add_right]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hK.measure_lt_top.ne
  have htop {f : E → E} : MapsTo f (⊤ : Opens E) (⊤ : Opens E) := fun _ _ => Opens.mem_top _
  calc perimeter μ ⊤ (K + t • closedBall (0 : E) 1) ≤ perimeter μ ⊤ L :=
        (hKc.add ((convex_closedBall 0 1).smul t)).perimeter_le_of_subset hsub
          hLc.measurableSet.nullMeasurableSet hLμ
    _ = _ := by
        rw [perimeter_preimage_add_right htop htop, perimeter_preimage_smul htop htop,
          abs_of_pos ha, perimeter_preimage_add_right htop htop]

/-- **The first variation of the parallel volume of a convex body is its perimeter.** Against an
additive Haar measure, a compact convex set `K` with nonempty interior has outer parallel volume
`t ↦ μ (K + t • closedBall 0 1)` with right derivative `P(K)` at `t = 0`. The interior hypothesis
cannot be dropped: a segment in the plane has perimeter zero, while the right derivative of its
parallel area is twice its length. -/
theorem _root_.Convex.hasDerivWithinAt_measureReal_add_smul_closedBall {K : Set E}
    (hKc : Convex ℝ K) (hK : IsCompact K) (hKi : (interior K).Nonempty) :
    HasDerivWithinAt (fun t : ℝ => μ.real (K + t • closedBall (0 : E) 1))
      (perimeter μ ⊤ K).toReal (Ici 0) 0 := by
  obtain ⟨x₀, hx₀⟩ := hKi
  obtain ⟨ρ, hρ, hρK⟩ := nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx₀)
  have hP : perimeter μ ⊤ K ≠ ∞ := (hKc.perimeter_lt_top hK.isBounded).ne
  refine hK.hasDerivWithinAt_measureReal_add_smul_closedBall hP ?_
  -- The homothety factor bounding the parallel perimeters tends to `1` as `t → 0⁺`.
  set c : ℝ → ℝ := fun t => ρ / (ρ + t) / (ρ / (ρ + t)) ^ Module.finrank ℝ E
  have hc : Tendsto (fun t => ENNReal.ofReal (c t)) (𝓝[>] 0) (𝓝 1) := by
    have hcont : ContinuousAt c 0 := by
      simp only [c]
      fun_prop (disch := simp [hρ.ne'])
    simpa [c, hρ.ne'] using
      (ENNReal.tendsto_ofReal hcont.tendsto).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      perimeter μ ⊤ (K + t • closedBall (0 : E) 1) ≤ ENNReal.ofReal (c t) * perimeter μ ⊤ K := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hKc.perimeter_add_smul_closedBall_le hK hρ hρK ht.le
  exact (limsup_le_limsup hle).trans
    (by simpa using (ENNReal.Tendsto.mul_const hc (Or.inr hP)).limsup_eq.le)

/-- **The perimeter of a convex body is its surface area.** A bounded convex set `K` with nonempty
interior has perimeter `P(K)` with respect to the Euclidean `volume` equal to the
`(n - 1)`-dimensional Euclidean Hausdorff measure of its frontier. The interior hypothesis cannot
be dropped: a segment in the plane has perimeter zero and surface area equal to its length. -/
theorem _root_.Convex.perimeter_eq_euclideanHausdorffMeasure_frontier {K : Set E}
    (hKc : Convex ℝ K) (hK : Bornology.IsBounded K) (hKi : (interior K).Nonempty) :
    perimeter volume ⊤ K = μHE[Module.finrank ℝ E - 1] (frontier K) := by
  -- Both sides are unchanged when `K` is replaced by its compact closure.
  have hK' := hK.isCompact_closure
  have hKi' := hKi.mono (interior_mono subset_closure)
  rw [perimeter_congr_ae (ae_restrict_of_ae
    (closure_ae_eq_of_null_frontier (hKc.addHaar_frontier volume)).symm), ← hKc.frontier_closure]
  exact (ENNReal.toReal_eq_toReal_iff' (hKc.closure.perimeter_lt_top hK'.isBounded).ne
    (hKc.closure.euclideanHausdorffMeasure_frontier_lt_top hK'.isBounded).ne).1 <|
    (uniqueDiffWithinAt_Ici 0).eq_deriv _
      (hKc.closure.hasDerivWithinAt_measureReal_add_smul_closedBall hK' hKi')
      (hKc.closure.hasDerivWithinAt_volume_real_add_smul_closedBall hK'.isBounded hKi')

end TauCeti
