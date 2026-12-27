/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Covering.OneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Topology.Algebra.Order.Group

/-!
# Lebesgue differentiation on the line for extended nonnegative densities

Mathlib's `IntervalIntegrable.ae_hasDerivAt_integral` differentiates the primitive of an
interval-integrable Bochner integrand. This file records the companion statement for an extended
nonnegative density and the lower Lebesgue integral: if `f : ℝ → ℝ≥0∞` is almost everywhere
measurable on `Ι a b` with finite lower integral there, then at almost every point `t` of `[a, b]`
the averages `(∫⁻ r in Ι t s, f r) / edist s t` tend to `f t` as `s → t` with `s ≠ t`, from either
side.

Stating it for `ℝ≥0∞`-valued densities avoids choosing a real representative of `f` and the
`ENNReal.toReal` bookkeeping that comes with it, which is the convenient form when the density
bounds a distance from above, as for the metric derivative of a curve.

The Bochner form also shows that a locally integrable function on the line whose integrals over all
bounded intervals vanish is zero almost everywhere. The same holds on every order-connected set `I`,
bounded or not, for the integrals between two points of `I`, and in particular on a half-line for
integrals from its endpoint.

## Main results

* `TauCeti.ae_tendsto_setLIntegral_uIoc_div`: the one-dimensional Lebesgue differentiation theorem
  for an extended nonnegative density which is almost everywhere measurable with finite lower
  integral on an interval.
* `TauCeti.ae_tendsto_inv_mul_measureReal_Ioc_of_mutuallySingular`: a locally finite measure on
  the line that is singular with respect to Lebesgue measure has right difference quotients
  `ρ (t, t + δ] / δ` tending to zero at almost every `t`.
* `MeasureTheory.LocallyIntegrable.ae_eq_zero_of_forall_intervalIntegral_eq_zero`: a locally
  integrable function with vanishing interval integrals is zero almost everywhere.
* `Set.OrdConnected.ae_eq_zero_of_forall_intervalIntegral_eq_zero`: a function whose integrals
  between any two points of an order-connected set `I` exist and vanish is zero almost everywhere
  on `I`.
* `MeasureTheory.ae_eq_zero_Ioi_of_forall_intervalIntegral_eq_zero`: a function that is
  interval integrable on `[a, T]` for every `T ≥ a` and whose integrals `∫ t in a..T, f t` all
  vanish is zero almost everywhere on `(a, ∞)`.
-/

public section

open Filter IsUnifLocDoublingMeasure MeasureTheory Set Topology
open scoped ENNReal Interval

namespace TauCeti

/-- The *Lebesgue differentiation theorem* on the line for an extended nonnegative density: if
`f : ℝ → ℝ≥0∞` is almost everywhere measurable on `Ι a b` with finite lower integral there, then
for almost every `t ∈ [a, b]` the averages `(∫⁻ r in Ι t s, f r) / edist s t` over the intervals
between `t` and `s` tend to `f t` as `s` tends to `t` from either side. -/
theorem ae_tendsto_setLIntegral_uIoc_div {f : ℝ → ℝ≥0∞} {a b : ℝ}
    (hf : AEMeasurable f (volume.restrict (Ι a b))) (hfin : ∫⁻ r in Ι a b, f r ≠ ∞) :
    ∀ᵐ t, t ∈ uIcc a b →
      Tendsto (fun s ↦ (∫⁻ r in Ι t s, f r) / edist s t) (𝓝[≠] t) (𝓝 (f t)) := by
  wlog hab : a ≤ b generalizing a b
  · rw [uIoc_comm] at hf hfin
    exact uIcc_comm b a ▸ this hf hfin (le_of_not_ge hab)
  rw [uIoc_of_le hab] at hf hfin
  rw [uIcc_of_le hab]
  set g := (Ioc a b).indicator f
  have hg : AEMeasurable g := (aemeasurable_indicator_iff measurableSet_Ioc).2 hf
  have hgfin : ∫⁻ r, g r ≠ ∞ := by rwa [lintegral_indicator measurableSet_Ioc]
  filter_upwards [(vitaliFamily (volume : Measure ℝ) 1).ae_tendsto_lintegral_div hg hgfin,
    volume.ae_ne a, volume.ae_ne b] with t ht hta htb htab
  -- `t` is an interior point of `[a, b]`, so `Ioc a b` contains every short interval around it.
  have hmem : t ∈ Ioo a b := ⟨htab.1.lt_of_ne' hta, htab.2.lt_of_ne htb⟩
  have hg_eq {u v : ℝ} (hu : a ≤ u) (hv : v ≤ b) :
      ∫⁻ r in Icc u v, g r = ∫⁻ r in Ioc u v, f r := by
    rw [setLIntegral_congr Ioc_ae_eq_Icc.symm, setLIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 (Ioc_subset_Ioc hu hv)]
  have hgt : g t = f t := indicator_of_mem (Ioo_subset_Ioc_self hmem) f
  rw [hgt] at ht
  rw [← nhdsLT_sup_nhdsGT]
  refine Tendsto.sup ((ht.comp (Real.tendsto_Icc_vitaliFamily_left t)).congr' ?_)
    ((ht.comp (Real.tendsto_Icc_vitaliFamily_right t)).congr' ?_)
  · filter_upwards [Ioo_mem_nhdsLT hmem.1] with s hs
    rw [Function.comp_apply, hg_eq hs.1.le hmem.2.le, Real.volume_Icc, uIoc_of_ge hs.2.le,
      edist_dist, Real.dist_eq, abs_of_neg (sub_neg.2 hs.2), neg_sub]
  · filter_upwards [Ioo_mem_nhdsGT hmem.2] with s hs
    rw [Function.comp_apply, hg_eq hmem.1.le hs.2.le, Real.volume_Icc, uIoc_of_le hs.1.le,
      edist_dist, Real.dist_eq, abs_of_pos (sub_pos.2 hs.1)]

/-- A locally finite measure on `ℝ` that is singular with respect to Lebesgue measure has right
difference quotients `ρ (t, t + δ] / δ` tending to zero at almost every `t`. -/
theorem ae_tendsto_inv_mul_measureReal_Ioc_of_mutuallySingular {ρ : Measure ℝ}
    [IsLocallyFiniteMeasure ρ] (hρ : ρ ⟂ₘ volume) :
    ∀ᵐ t, Tendsto (fun δ : ℝ ↦ δ⁻¹ * ρ.real (Ioc t (t + δ))) (𝓝[>] 0) (𝓝 0) := by
  set v := IsUnifLocDoublingMeasure.vitaliFamily (volume : Measure ℝ) 1
  filter_upwards [v.ae_eventually_measure_zero_of_singular hρ] with t ht
  have hshift : Tendsto (fun δ : ℝ ↦ t + δ) (𝓝[>] 0) (𝓝[>] t) :=
    tendsto_const_add_nhdsGT_zero t
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ by positivity)
    (eventually_nhdsWithin_of_forall fun δ (hδ : 0 < δ) ↦ ?_)
    ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (ht.comp ((Real.tendsto_Icc_vitaliFamily_right t).comp hshift)))
  calc δ⁻¹ * ρ.real (Ioc t (t + δ)) ≤ δ⁻¹ * ρ.real (Icc t (t + δ)) := by
        gcongr
        exacts [measure_Icc_lt_top.ne, Ioc_subset_Icc_self]
    _ = (ρ (Icc t (t + δ)) / volume (Icc t (t + δ))).toReal := by
        simp [ENNReal.toReal_div, measureReal_def, hδ.le, inv_mul_eq_div]

/-- A locally integrable function `f : ℝ → E` with `∫ s in a..b, f s = 0` for all `a` and `b` is
zero almost everywhere. -/
theorem _root_.MeasureTheory.LocallyIntegrable.ae_eq_zero_of_forall_intervalIntegral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E}
    (hf : LocallyIntegrable f volume) (h : ∀ a b, ∫ s in a..b, f s = 0) : f =ᵐ[volume] 0 := by
  filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hf] with t ht
  have h0 := ht 0
  simp only [h] at h0
  exact h0.unique (hasDerivAt_const t 0)

/-- Let `I ⊆ ℝ` be order-connected and let `f : ℝ → E` be interval integrable between any two points
of `I`. If `∫ s in u..t, f s = 0` for all `u, t ∈ I`, then `f` is zero almost everywhere on `I`. -/
theorem _root_.Set.OrdConnected.ae_eq_zero_of_forall_intervalIntegral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ}
    (hI : I.OrdConnected) {f : ℝ → E} (hf : ∀ u ∈ I, ∀ t ∈ I, IntervalIntegrable f volume u t)
    (h : ∀ u ∈ I, ∀ t ∈ I, ∫ s in u..t, f s = 0) : ∀ᵐ t ∂volume.restrict I, f t = 0 := by
  rw [ae_restrict_iff' hI.measurableSet]
  -- Differentiate the primitives based at the countably many rational points of `I`.
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 (hI.convex.addHaar_frontier volume),
    ae_all_iff.2 fun a : {a : ℚ // (a : ℝ) ∈ I} ↦ ae_all_iff.2 fun b : {b : ℚ // (b : ℝ) ∈ I} ↦
      (hf a a.property b b.property).ae_hasDerivAt_integral] with t htI ht hat
  have hnhds : I ∈ 𝓝 t := by
    rw [← mem_interior_iff_mem_nhds]
    by_contra hint
    exact htI ⟨subset_closure hat, hint⟩
  obtain ⟨l, r, ⟨hl, hr⟩, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.1 hnhds
  obtain ⟨a, hla, hat'⟩ := exists_rat_btwn hl
  obtain ⟨b, htb, hbr⟩ := exists_rat_btwn hr
  have ha : (a : ℝ) ∈ I := hsub ⟨hla, hat'.trans hr⟩
  have hb : (b : ℝ) ∈ I := hsub ⟨hl.trans htb, hbr⟩
  refine (ht ⟨a, ha⟩ ⟨b, hb⟩ (Icc_subset_uIcc ⟨hat'.le, htb.le⟩) a left_mem_uIcc).unique
    ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ?_)
  filter_upwards [hnhds] with s hs using h a ha s hs

/-- If `f : ℝ → E` is interval integrable on `[a, T]` and `∫ t in a..T, f t = 0` for every `T ≥ a`,
then `f` is zero almost everywhere on `(a, ∞)`. -/
theorem _root_.MeasureTheory.ae_eq_zero_Ioi_of_forall_intervalIntegral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a : ℝ}
    (hf : ∀ T, a ≤ T → IntervalIntegrable f volume a T)
    (h : ∀ T, a ≤ T → ∫ t in a..T, f t = 0) : ∀ᵐ t ∂volume.restrict (Ioi a), f t = 0 := by
  refine ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
    (ordConnected_Ici.ae_eq_zero_of_forall_intervalIntegral_eq_zero
      (fun u hu t ht ↦ (hf u hu).symm.trans (hf t ht)) fun u hu t ht ↦ ?_)
  rw [← intervalIntegral.integral_interval_sub_left (hf t ht) (hf u hu), h t ht, h u hu, sub_zero]

end TauCeti
