/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Covering.OneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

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

It also records the pointwise form: at a Lebesgue point of an interval-integrable function the
primitive is differentiable.

## Main results

* `TauCeti.hasDerivAt_integral_of_tendsto_inv_mul_integral_norm_sub`: if the averages of `‖f - y‖`
  over the intervals between `t` and `t + h` tend to zero, then `x ↦ ∫ u in a..x, f u` has
  derivative `y` at `t`.
* `TauCeti.ae_tendsto_setLIntegral_uIoc_div`: the one-dimensional Lebesgue differentiation theorem
  for an extended nonnegative density which is almost everywhere measurable with finite lower
  integral on an interval.
* `TauCeti.ae_tendsto_inv_mul_measureReal_Ioc_of_mutuallySingular`: a locally finite measure on
  the line that is singular with respect to Lebesgue measure has right difference quotients
  `ρ (t, t + δ] / δ` tending to zero at almost every `t`.
* `MeasureTheory.LocallyIntegrable.ae_eq_zero_of_forall_intervalIntegral_eq_zero`: a locally
  integrable function with vanishing interval integrals is zero almost everywhere.
* `Set.OrdConnected.ae_hasDerivAt_integral`: if `f` is interval integrable between any two points of
  an order-connected set `I`, then at almost every `t ∈ I` every primitive `x ↦ ∫ u in c..x, f u`
  with `c ∈ I` has derivative `f t`.
* `MeasureTheory.ae_hasDerivAt_integral_Ioi`: if `f` is interval integrable on `[a, T]` for every
  `T ≥ a`, then `x ↦ ∫ u in a..x, f u` has derivative `f t` at almost every `t > a`.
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

/-- **The primitive is differentiable at a Lebesgue point.** If `f` is integrable between `a` and
every point near `t`, and the averages of `‖f - y‖` over the intervals between `t` and `t + h` tend
to `0` as `h → 0`, then `x ↦ ∫ u in a..x, f u` has derivative `y` at `t`. -/
theorem hasDerivAt_integral_of_tendsto_inv_mul_integral_norm_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a t : ℝ} {y : E}
    (hf : ∀ᶠ u in 𝓝 t, IntervalIntegrable f volume a u)
    (h : Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ u in t..t + h, ‖f u - y‖) (𝓝[≠] 0) (𝓝 0)) :
    HasDerivAt (fun x ↦ ∫ u in a..x, f u) y t := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_iff_norm_sub_tendsto_zero]
  have h' := h.norm
  rw [norm_zero] at h'
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ h'
  have hshift : Tendsto (fun h : ℝ ↦ t + h) (𝓝[≠] 0) (𝓝 t) := by
    simpa using ((continuous_const_add t).tendsto 0).mono_left nhdsWithin_le_nhds
  filter_upwards [hshift.eventually hf, self_mem_nhdsWithin] with h hh h0
  have hint : IntervalIntegrable f volume t (t + h) := hf.self_of_nhds.symm.trans hh
  have hy : h⁻¹ • (∫ u in t..t + h, f u) - y = h⁻¹ • ∫ u in t..t + h, (f u - y) := by
    rw [intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const, add_sub_cancel_left, smul_sub, inv_smul_smul₀ h0]
  rw [intervalIntegral.integral_interval_sub_left hh hf.self_of_nhds, hy, norm_smul, norm_mul]
  gcongr
  exact intervalIntegral.norm_integral_le_abs_integral_norm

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

/-- **Lebesgue differentiation on an order-connected set.** Let `I ⊆ ℝ` be order-connected and let
`f : ℝ → E` be interval integrable between any two points of `I`. Then at almost every `t ∈ I`, for
every `c ∈ I`, the primitive `x ↦ ∫ u in c..x, f u` has derivative `f t` at `t`. -/
theorem _root_.Set.OrdConnected.ae_hasDerivAt_integral
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ}
    (hI : I.OrdConnected) {f : ℝ → E} (hf : ∀ u ∈ I, ∀ t ∈ I, IntervalIntegrable f volume u t) :
    ∀ᵐ t ∂volume.restrict I, ∀ c ∈ I, HasDerivAt (fun x ↦ ∫ u in c..x, f u) (f t) t := by
  refine ae_restrict_of_ae_restrict_inter_Ioo fun a b ha hb _ ↦ ?_
  rw [ae_restrict_iff' (hI.measurableSet.inter measurableSet_Ioo)]
  filter_upwards [(hf a ha b hb).ae_hasDerivAt_integral] with t ht hat c hc
  -- Near `t` the primitives based at `c` and at `a` differ by the constant `∫ u in c..a, f u`.
  refine ((ht (Icc_subset_uIcc (Ioo_subset_Icc_self hat.2)) a left_mem_uIcc).const_add
    (∫ u in c..a, f u)).congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hat.2.1 hat.2.2] with s hs
  exact (intervalIntegral.integral_add_adjacent_intervals (hf c hc a ha)
    (hf a ha s (hI.out ha hb (Ioo_subset_Icc_self hs)))).symm

/-- **Lebesgue differentiation on a half-line.** If `f : ℝ → E` is interval integrable on `[a, T]`
for every `T ≥ a`, then the primitive `x ↦ ∫ u in a..x, f u` has derivative `f t` at almost every
`t > a`. -/
theorem _root_.MeasureTheory.ae_hasDerivAt_integral_Ioi
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {f : ℝ → E} {a : ℝ}
    (hf : ∀ T, a ≤ T → IntervalIntegrable f volume a T) :
    ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt (fun x ↦ ∫ u in a..x, f u) (f t) t := by
  filter_upwards [ae_restrict_of_ae_restrict_of_subset Ioi_subset_Ici_self
    (ordConnected_Ici.ae_hasDerivAt_integral fun u hu t ht ↦ (hf u hu).symm.trans (hf t ht))]
    with t ht using ht a self_mem_Ici

/-- Let `I ⊆ ℝ` be order-connected and let `f : ℝ → E` be interval integrable between any two points
of `I`. If `∫ s in u..t, f s = 0` for all `u, t ∈ I`, then `f` is zero almost everywhere on `I`. -/
theorem _root_.Set.OrdConnected.ae_eq_zero_of_forall_intervalIntegral_eq_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {I : Set ℝ}
    (hI : I.OrdConnected) {f : ℝ → E} (hf : ∀ u ∈ I, ∀ t ∈ I, IntervalIntegrable f volume u t)
    (h : ∀ u ∈ I, ∀ t ∈ I, ∫ s in u..t, f s = 0) : ∀ᵐ t ∂volume.restrict I, f t = 0 := by
  refine ae_restrict_of_ae_restrict_inter_Ioo fun a b ha hb _ ↦ ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left
    (hI.ae_hasDerivAt_integral hf), ae_restrict_mem (hI.measurableSet.inter measurableSet_Ioo)]
    with t ht hat
  refine (ht a ha).unique ((hasDerivAt_const t (0 : E)).congr_of_eventuallyEq ?_)
  filter_upwards [Ioo_mem_nhds hat.2.1 hat.2.2] with s hs
    using h a ha s (hI.out ha hb (Ioo_subset_Icc_self hs))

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
