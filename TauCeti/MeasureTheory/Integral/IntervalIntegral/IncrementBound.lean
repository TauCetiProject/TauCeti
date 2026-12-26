/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive.Basic

/-!
# Regularity of curves with increments close to an integral

Let `x : ℝ → E` be a curve in a normed space, `J` a set of times, and suppose that
`‖x t - x s - ∫ r in s..t, v r‖ ≤ ∫ r in s..t, c r` for all `s ≤ t` in `J`. This is the integrated
form of the differential inequality `‖x' - v‖ ≤ c`, with a drift `v` and a speed `c`. It bounds the
regularity of `x`:

* `TauCeti.intervalIntegral.continuousOn_of_norm_sub_sub_integral_le`: `x` is continuous on `J`,
  for arbitrary functions `v` and `c`;
* `TauCeti.intervalIntegral.lipschitzOnWith_of_norm_sub_sub_integral_le`: `x` is Lipschitz on `J`
  if `J` is an interval on which `v` and `c` are bounded;
* `TauCeti.intervalIntegral.norm_deriv_sub_le_of_norm_sub_sub_integral_le`: if `E` is
  complete and `v` and `c` are continuous on `J`, then `‖x' t - v t‖ ≤ c t` wherever `x` is
  differentiable in the interior of `J`.
-/

public section

open Set Filter Topology MeasureTheory

namespace TauCeti.intervalIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Set ℝ} {x v : ℝ → E} {c : ℝ → ℝ}

/-- A curve whose increments differ from the integrals of `v` by at most the integrals of `c` is
continuous. The functions `v` and `c` are arbitrary. -/
theorem continuousOn_of_norm_sub_sub_integral_le {μ : Measure ℝ} [NullSingletonClass μ]
    (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ‖x t - x s - ∫ r in s..t, v r ∂μ‖ ≤ ∫ r in s..t, c r ∂μ) :
    ContinuousOn x J := by
  intro t ht
  have hc := (tendsto_integral_right_nhds_zero c (measure_singleton (μ := μ) t)).norm.mono_left
    (nhdsWithin_le_nhds (s := J))
  have hv := (tendsto_integral_right_nhds_zero v (measure_singleton (μ := μ) t)).norm.mono_left
    (nhdsWithin_le_nhds (s := J))
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa using hc.add hv))
  filter_upwards [self_mem_nhdsWithin] with s hs
  rcases le_total t s with hts | hts
  · have h₁ := norm_le_insert' (x s - x t) (∫ r in t..s, v r ∂μ)
    linarith [h t ht s hs hts, le_abs_self (∫ r in t..s, c r ∂μ)]
  · have h₁ := norm_le_insert' (x t - x s) (∫ r in s..t, v r ∂μ)
    rw [norm_sub_rev, _root_.intervalIntegral.integral_symm s t,
      _root_.intervalIntegral.integral_symm s t, abs_neg, norm_neg]
    linarith [h s hs t ht hts, le_abs_self (∫ r in s..t, c r ∂μ)]

/-- A curve over an interval whose increments differ from the integrals of `v` by at most the
integrals of `c` is Lipschitz with constant `M₁ + M₂`, if `‖v‖ ≤ M₁` and `‖c‖ ≤ M₂` on the
interval. -/
theorem lipschitzOnWith_of_norm_sub_sub_integral_le (hJ : J.OrdConnected) {M₁ M₂ : ℝ}
    (hv : ∀ t ∈ J, ‖v t‖ ≤ M₁) (hc : ∀ t ∈ J, ‖c t‖ ≤ M₂)
    (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ‖x t - x s - ∫ r in s..t, v r‖ ≤ ∫ r in s..t, c r) :
    LipschitzOnWith (M₁ + M₂).toNNReal x J := by
  refine LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ ?_
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, dist_comm t]
    exact this s hs t ht (le_of_not_ge hst)
  have hsub : uIoc s t ⊆ J := uIoc_subset_uIcc.trans (uIcc_of_le hst ▸ hJ.out hs ht)
  have h₁ := _root_.intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
    fun r hr ↦ hv r (hsub hr)
  have h₂ := (Real.le_norm_self _).trans
    (_root_.intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      fun r hr ↦ hc r (hsub hr))
  have h₃ := norm_le_insert' (x t - x s) (∫ r in s..t, v r)
  rw [dist_eq_norm, Real.dist_eq]
  calc ‖x t - x s‖ ≤ (M₁ + M₂) * |t - s| := by linarith [h s hs t ht hst]
    _ ≤ (M₁ + M₂).toNNReal * |t - s| := by gcongr; exact Real.le_coe_toNNReal _

/-- Let `E` be a Banach space, and let the increments of the curve `x` over the times in `J` differ
from the integrals of `v` by at most the integrals of `c`, where `v` and `c` are continuous on `J`.
If `J` is a neighbourhood of `t` and `x` is differentiable at `t`, then `‖x' t - v t‖ ≤ c t`. -/
theorem norm_deriv_sub_le_of_norm_sub_sub_integral_le [CompleteSpace E] (hv : ContinuousOn v J)
    (hc : ContinuousOn c J)
    (h : ∀ s ∈ J, ∀ t ∈ J, s ≤ t → ‖x t - x s - ∫ r in s..t, v r‖ ≤ ∫ r in s..t, c r) {t : ℝ}
    (ht : J ∈ 𝓝 t) (hd : DifferentiableAt ℝ x t) : ‖deriv x t - v t‖ ≤ c t := by
  have hti : t ∈ interior J := mem_interior_iff_mem_nhds.2 ht
  have hc' : HasDerivAt (fun s ↦ ∫ r in t..s, c r) (c t) t :=
    _root_.intervalIntegral.integral_hasDerivAt_right .refl
      ((hc.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t hti)
      (hc.continuousAt ht)
  have hv' : HasDerivAt (fun s ↦ ∫ r in t..s, v r) (v t) t :=
    _root_.intervalIntegral.integral_hasDerivAt_right .refl
      ((hv.mono interior_subset).stronglyMeasurableAtFilter isOpen_interior t hti)
      (hv.continuousAt ht)
  -- Compare the slopes at `t` from the right.
  have hy := ((hd.hasDerivAt.sub_const (x t)).sub hv').hasDerivWithinAt (s := Ioi t)
  refine le_of_tendsto_of_tendsto
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 hy).norm
    ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).1 (hc'.hasDerivWithinAt (s := Ioi t))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ht] with s hts hsJ
  have hts' : 0 < s - t := sub_pos.2 hts
  simp only [slope_def_module, Pi.sub_apply, _root_.intervalIntegral.integral_same,
    sub_self, sub_zero, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hts']
  rw [smul_eq_mul]
  gcongr
  exact h t (mem_of_mem_nhds ht) s hsJ (le_of_lt hts)

end TauCeti.intervalIntegral
