/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.MeasureTheory.Measure.Tilted
public import TauCeti.Analysis.CompletelyMonotone.Laplace.MassFunction
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine
import TauCeti.Analysis.CompletelyMonotone.Limits
import TauCeti.MeasureTheory.Measure.Portmanteau
import TauCeti.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.Measure.Tight.Basic
import TauCeti.Probability.Moments.Tilted.Basic

/-!
# The continuity theorem for Laplace transforms

Laplace transforms detect convergence of measures on `ℝ≥0`. For finite measures this is weak
convergence: a sequence of finite measures converges weakly exactly when its Laplace transforms
converge at every parameter `t ≥ 0`. For measures that may have infinite mass, with only the
transforms at positive parameters available, it is convergence of the mass functions
`U x = μ [0, x]` at every point the limit measure does not charge.

The finite-measure statement is proved by Prokhorov's theorem. Convergence of the transforms near
`t = 0` makes the sequence tight, through the Markov bound
`TauCeti.measure_compl_closedBall_le_sub_laplaceTransform_div`, and every weak cluster point has
the limiting transform at the natural numbers, which determines a finite measure
(`TauCeti.Measure.ext_of_forall_laplaceTransform_natCast_eq`).

For the general statement the limit of the transforms is completely monotone on `(0, ∞)`, so it
is the transform of a measure `ν` by the Hausdorff–Bernstein–Widder theorem on the open
half-line. Tilting by `e^{-ap}` turns `μ k` and `ν` into finite measures whose transforms converge
on `[0, ∞)`; the tilted measures therefore converge weakly, and the portmanteau theorem gives
convergence of `∫_{[0, v]} e^{-ap} dμ k`. Since `e^{-ap}` lies between `e^{-av}` and `1` on
`[0, v]`, letting `a ↓ 0` squeezes the mass functions.

The mass functions are the input of Karamata's Tauberian theorem, which applies the continuity
theorem to the rescaled measures `μ (x ·)`.

## Main results

* `TauCeti.isTightMeasureSet_range_of_tendsto_laplaceTransform`: finite measures whose transforms
  converge on `[0, ∞)` to a limit continuous at `0` form a tight set.
* `TauCeti.tendsto_iff_tendsto_laplaceTransform`: finite measures on `ℝ≥0` converge weakly iff
  their Laplace transforms converge at every `t ≥ 0`.
* `TauCeti.laplaceTransform_tilted`: the transform of the tilted measure `μ.tilted (-a ·)` is
  `t ↦ laplaceTransform μ (a + t) / laplaceTransform μ a`.
* `TauCeti.RepresentsLaplaceOnIoi.tendsto_massFunction`: if the transforms of `μ k` converge on
  `(0, ∞)` to the transform of `ν`, the mass functions converge at every point `ν` does not
  charge.
* `TauCeti.tendsto_massFunction_of_tendsto_laplaceTransform`: the continuity theorem; a pointwise
  limit of transforms on `(0, ∞)` is the transform of a measure `ν`, and the mass functions
  converge to that of `ν` at every point `ν` does not charge.

## References

* J. Korevaar, *Tauberian Theory: A Century of Developments*, Grundlehren der mathematischen
  Wissenschaften 329, Springer, 2004, Theorem IV.7.1, p. 192.
* W. Feller, *An Introduction to Probability Theory and Its Applications*, Vol. II, 2nd ed.,
  Wiley, 1971, §XIII.1, Theorem 2.
-/

public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti

/-! ## Finite measures -/

/-- **Tightness from Laplace transforms.** Finite measures on `ℝ≥0` whose Laplace transforms
converge at every `t ≥ 0` to a function continuous at `0` from the right form a tight set.

This is the Laplace-transform counterpart of Mathlib's `isTightMeasureSet_of_tendsto_charFun`. -/
theorem isTightMeasureSet_range_of_tendsto_laplaceTransform {θ : ℕ → Measure ℝ≥0}
    [∀ k, IsFiniteMeasure (θ k)] {G : ℝ → ℝ} (hG : ContinuousWithinAt G (Ici 0) 0)
    (h : ∀ t, 0 ≤ t → Tendsto (fun k ↦ laplaceTransform (θ k) t) atTop (𝓝 (G t))) :
    IsTightMeasureSet (range θ) := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  obtain ⟨η, -, hη, hηε⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
  rw [ENNReal.ofReal_pos] at hη
  -- A positive parameter `x` at which `G` is within `η / 4` of `G 0`.
  obtain ⟨x, hxG, hx⟩ : ∃ x, dist (G x) (G 0) < η / 4 ∧ 0 < x :=
    (((hG.mono_left (nhdsWithin_mono _ Ioi_subset_Ici_self)).eventually
      (Metric.ball_mem_nhds _ (by positivity))).and self_mem_nhdsWithin).exists
  rw [Real.dist_eq, abs_lt] at hxG
  -- Eventually the Laplace gap at `x` is below `η / 2`.
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| ((h 0 le_rfl).sub (h x hx.le)).eventually
    (gt_mem_nhds (show G 0 - G x < η / 2 by linarith))
  -- The first `N` measures form a finite, hence tight, set.
  obtain ⟨K, hK, hKθ⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
    (isTightMeasureSet_range_of_finite fun k : Fin N ↦ θ k) ε hε
  -- Beyond `N`, the Markov bound at the radius `R` where `1 - e^{-xR} = 1 / 2` applies.
  set R := Real.log 2 / x with hR_def
  have hR : 1 - Real.exp (-(x * R)) = 1 / 2 := by
    rw [hR_def, mul_div_cancel₀ _ hx.ne', Real.exp_neg, Real.exp_log two_pos]
    norm_num
  refine ⟨K ∪ Metric.closedBall 0 R, hK.union (isCompact_closedBall _ _), ?_⟩
  rintro _ ⟨k, rfl⟩
  rcases lt_or_ge k N with hk | hk
  · exact (measure_mono (compl_subset_compl.mpr subset_union_left)).trans
      (hKθ _ ⟨⟨k, hk⟩, rfl⟩)
  · refine (measure_mono (compl_subset_compl.mpr subset_union_right)).trans <|
      (measure_compl_closedBall_le_sub_laplaceTransform_div (θ k) hx
        (div_pos (Real.log_pos one_lt_two) hx)).trans <| le_trans ?_ hηε.le
    rw [hR, ← laplaceTransform_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have := hN k hk
    rw [div_le_iff₀ (by norm_num)]
    linarith

/-- **The continuity theorem for finite measures on `ℝ≥0`.** A sequence of finite measures on
`ℝ≥0` converges weakly to a finite measure `θ₀` iff its Laplace transforms converge to that of
`θ₀` at every parameter `t ≥ 0`. -/
theorem tendsto_iff_tendsto_laplaceTransform {θ : ℕ → FiniteMeasure ℝ≥0}
    {θ₀ : FiniteMeasure ℝ≥0} :
    Tendsto θ atTop (𝓝 θ₀) ↔
      ∀ t, 0 ≤ t → Tendsto (fun k ↦ laplaceTransform (θ k) t) atTop
        (𝓝 (laplaceTransform θ₀ t)) := by
  refine ⟨fun h t ht ↦ ?_, fun h ↦ ?_⟩
  · simpa only [laplaceKernelBoundedContinuous_apply, ← laplaceTransform_apply] using
      FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp h (laplaceKernelBoundedContinuous ht)
  -- The masses are the transforms at `0`, so they converge and are bounded.
  have hmass : Tendsto (fun k ↦ (θ k).mass) atTop (𝓝 θ₀.mass) := by
    have hcoe (μ : FiniteMeasure ℝ≥0) : (μ.mass : ℝ) = laplaceTransform μ 0 := by
      rw [laplaceTransform_zero, measureReal_def, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
    rw [← NNReal.tendsto_coe]
    simpa only [hcoe] using h 0 le_rfl
  obtain ⟨C, hC⟩ := hmass.bddAbove_range
  -- By tightness and Prokhorov's theorem the sequence lies in a compact set.
  have htight : IsTightMeasureSet {(μ : Measure ℝ≥0) | μ ∈ range θ} := by
    refine (isTightMeasureSet_range_of_tendsto_laplaceTransform
      (continuousOn_Ici_laplaceTransform θ₀ 0 (mem_Ici.mpr le_rfl)) h).subset ?_
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact mem_range_self k
  have hcompact := isCompact_closure_of_isTightMeasureSet_of_mass_le htight
    (by rintro _ ⟨k, rfl⟩; exact hC (mem_range_self k))
  -- Every cluster point has the transform of `θ₀` at the natural numbers, so it is `θ₀`.
  refine hcompact.tendsto_nhds_of_unique_mapClusterPt
    (.of_forall fun k ↦ subset_closure (mem_range_self k)) fun ν _ hν ↦ ?_
  refine FiniteMeasure.toMeasure_injective
    (Measure.ext_of_forall_laplaceTransform_natCast_eq fun n ↦ ?_)
  have hint := FiniteMeasure.continuous_integral (laplaceKernelBoundedContinuous n.cast_nonneg)
  have hcl : MapClusterPt (laplaceTransform ν n) atTop
      (fun k ↦ laplaceTransform (θ k) n) := by
    simpa only [Function.comp_def, laplaceKernelBoundedContinuous_apply,
      ← laplaceTransform_apply] using hν.continuousAt_comp hint.continuousAt
  exact eq_of_nhds_neBot (ClusterPt.mono hcl (h n n.cast_nonneg))

/-! ## Exponential tilts -/

/-- Tilting by `e^{-ap}` shifts the Laplace transform by `a` and normalizes it at `0`. This is
`TauCeti.mgf_tilted_mul` through `TauCeti.laplaceTransform_eq_mgf`. -/
@[simp]
theorem laplaceTransform_tilted (μ : Measure ℝ≥0) (a t : ℝ) :
    laplaceTransform (μ.tilted fun p ↦ -(a * p)) t =
      laplaceTransform μ (a + t) / laplaceTransform μ a := by
  have h : (fun p : ℝ≥0 ↦ -(a * p)) = (a * (fun p : ℝ≥0 ↦ -(p : ℝ)) ·) := by
    ext p
    ring
  rw [h, laplaceTransform_eq_mgf, laplaceTransform_eq_mgf, mgf_tilted_mul]

/-- The integral of `e^{-ap}` over a measurable set is the mass of the set under the tilted
measure, times the normalizing transform. -/
private theorem setIntegral_exp_neg_mul_eq_mul_measureReal_tilted {μ : Measure ℝ≥0} {a : ℝ}
    {s : Set ℝ≥0} (hs : MeasurableSet s) (ha : laplaceTransform μ a ≠ 0) :
    ∫ p in s, Real.exp (-(a * p)) ∂μ =
      laplaceTransform μ a * (μ.tilted fun p ↦ -(a * p)).real s := by
  have h := setIntegral_tilted' (μ := μ) (fun p : ℝ≥0 ↦ -(a * p)) (fun _ ↦ (1 : ℝ)) hs
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [smul_eq_mul, mul_one] at h
  rw [laplaceTransform_apply] at ha ⊢
  rw [h, integral_div, mul_div_cancel₀ _ ha]

/-- On `{p ≤ v}` the kernel `e^{-ap}` lies between `e^{-av}` and `1`, so its integral there lies
between `e^{-av} U v` and `U v`, for the mass function `U` of `μ`. -/
private theorem setIntegral_exp_neg_mul_mem_Icc {μ : Measure ℝ≥0} {a : ℝ} (ha : 0 ≤ a)
    (hμ : Integrable (fun p : ℝ≥0 ↦ Real.exp (-(a * p))) μ) (v : ℝ) :
    ∫ p in {p : ℝ≥0 | (p : ℝ) ≤ v}, Real.exp (-(a * p)) ∂μ ∈
      Icc (Real.exp (-(a * v)) * massFunction μ v) (massFunction μ v) := by
  set S : Set ℝ≥0 := {p | (p : ℝ) ≤ v}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hle : ∀ p ∈ S, Real.exp (-(a * v)) ≤ Real.exp (-(a * p)) := fun p hp ↦
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hp ha))
  have hsub : S ⊆ {p | Real.exp (-(a * v)) ≤ Real.exp (-(a * p))} := fun p hp ↦ hle p hp
  have hfin : μ S ≠ ∞ :=
    ((measure_mono hsub).trans_lt (hμ.measure_ge_lt_top (Real.exp_pos _))).ne
  constructor
  · calc Real.exp (-(a * v)) * massFunction μ v
        = ∫ _ in S, Real.exp (-(a * v)) ∂μ := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, massFunction_def]
      _ ≤ ∫ p in S, Real.exp (-(a * p)) ∂μ :=
          setIntegral_mono_on (integrableOn_const hfin) hμ.integrableOn hS hle
  · calc ∫ p in S, Real.exp (-(a * p)) ∂μ
        ≤ ∫ _ in S, (1 : ℝ) ∂μ :=
          setIntegral_mono_on hμ.integrableOn (integrableOn_const hfin) hS
            fun p _ ↦ exp_neg_mul_le_one ha p
      _ = massFunction μ v := by rw [setIntegral_const, smul_eq_mul, mul_one, massFunction_def]

/-- If the transforms of `μ k` converge on `(0, ∞)` to the transform of `ν ≠ 0`, then for every
`a > 0` the integrals of `e^{-ap}` over `[0, v]` converge, provided `ν` does not charge `v`. The
tilted measures `(μ k).tilted (-a ·)` converge weakly by the finite-measure continuity theorem,
and the portmanteau theorem applies to `[0, v]`. -/
private theorem tendsto_setIntegral_exp_neg_mul {μ : ℕ → Measure ℝ≥0} {F : ℝ → ℝ}
    {ν : Measure ℝ≥0} (hν : RepresentsLaplaceOnIoi ν F) (hν₀ : ν ≠ 0)
    (hF : ∀ t > (0 : ℝ), Tendsto (fun k ↦ laplaceTransform (μ k) t) atTop (𝓝 (F t)))
    {v : ℝ} (hv : ν {p : ℝ≥0 | (p : ℝ) = v} = 0) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k ↦ ∫ p in {p : ℝ≥0 | (p : ℝ) ≤ v}, Real.exp (-(a * p)) ∂μ k) atTop
      (𝓝 (∫ p in {p : ℝ≥0 | (p : ℝ) ≤ v}, Real.exp (-(a * p)) ∂ν)) := by
  have : NeZero ν := ⟨hν₀⟩
  set S : Set ℝ≥0 := {p | (p : ℝ) ≤ v}
  have hS : MeasurableSet S := measurableSet_le (by fun_prop) measurable_const
  have hFa : F a = laplaceTransform ν a := hν.eq_laplaceTransform ha
  have hFa₀ : F a ≠ 0 := by
    rw [hFa, laplaceTransform_apply]
    exact (integral_exp_pos (by simpa only [neg_mul] using hν.integrable ha)).ne'
  -- The tilted measures, as finite measures.
  let P : ℕ → FiniteMeasure ℝ≥0 := fun k ↦ ⟨(μ k).tilted fun p ↦ -(a * p), inferInstance⟩
  let P₀ : FiniteMeasure ℝ≥0 := ⟨ν.tilted fun p ↦ -(a * p), inferInstance⟩
  have hP : Tendsto P atTop (𝓝 P₀) := by
    refine tendsto_iff_tendsto_laplaceTransform.mpr fun t ht ↦ ?_
    simp only [P, P₀, FiniteMeasure.toMeasure_mk, laplaceTransform_tilted]
    rw [← hν.eq_laplaceTransform (by linarith), ← hFa]
    exact (hF _ (by linarith)).div (hF a ha) hFa₀
  -- The boundary of `[0, v]` is the point `v`, which the tilted limit does not charge.
  have hfr : (P₀ : Measure ℝ≥0) (frontier S) = 0 :=
    tilted_absolutelyContinuous ν _ <|
      measure_mono_null (frontier_le_subset_eq (by fun_prop) continuous_const) hv
  have hPS : Tendsto (fun k ↦ (P k : Measure ℝ≥0).real S) atTop
      (𝓝 ((P₀ : Measure ℝ≥0).real S)) :=
    (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp
      (FiniteMeasure.tendsto_measure_of_null_frontier_of_tendsto hP hfr)
  rw [setIntegral_exp_neg_mul_eq_mul_measureReal_tilted hS (hFa ▸ hFa₀), ← hFa]
  refine ((hF a ha).mul hPS).congr' ?_
  filter_upwards [(hF a ha).eventually_ne hFa₀] with k hk
  exact (setIntegral_exp_neg_mul_eq_mul_measureReal_tilted hS hk).symm

/-! ## Measures with infinite mass -/

/-- **Convergence of mass functions.** If measures `μ k` on `ℝ≥0` have integrable exponential
kernels at every positive parameter, and their Laplace transforms converge on `(0, ∞)` to a
function `F` that the measure `ν` represents there, then the mass functions of `μ k` converge to
that of `ν` at every point `v` that `ν` does not charge. -/
theorem RepresentsLaplaceOnIoi.tendsto_massFunction {μ : ℕ → Measure ℝ≥0} {F : ℝ → ℝ}
    {ν : Measure ℝ≥0} (hν : RepresentsLaplaceOnIoi ν F)
    (hμ : ∀ k, ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * p))) (μ k))
    (hF : ∀ t > (0 : ℝ), Tendsto (fun k ↦ laplaceTransform (μ k) t) atTop (𝓝 (F t)))
    {v : ℝ} (hv : ν {p : ℝ≥0 | (p : ℝ) = v} = 0) :
    Tendsto (fun k ↦ massFunction (μ k) v) atTop (𝓝 (massFunction ν v)) := by
  rcases eq_or_ne ν 0 with rfl | hν₀
  · -- If `ν = 0`, then `U v ≤ e^{v} ∫ e^{-p} dμ k → 0`.
    have hlim := (hF 1 one_pos).const_mul (Real.exp (1 * v))
    rw [hν.eq_laplaceTransform one_pos, laplaceTransform_zero_measure, mul_zero] at hlim
    rw [massFunction_zero_measure]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun k ↦ massFunction_nonneg _ _)
      fun k ↦ massFunction_le_exp_mul_laplaceTransform zero_le_one (hμ k 1 one_pos) v
  -- Otherwise squeeze `U v` between `∫_{[0, v]} e^{-ap} dμ k` and `e^{av}` times it, as `a ↓ 0`.
  have hexp (C : ℝ) : Tendsto (fun a ↦ Real.exp (-(a * v)) * C) (𝓝[>] 0) (𝓝 C) := by
    have : Continuous fun a : ℝ ↦ Real.exp (-(a * v)) * C := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  rw [tendsto_order]
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨a, hab, ha⟩ := (((hexp _).eventually (lt_mem_nhds hb)).and
      self_mem_nhdsWithin).exists
    have ha : 0 < a := ha
    have hlow := (setIntegral_exp_neg_mul_mem_Icc ha.le (hν.integrable ha) v).1
    filter_upwards [(tendsto_setIntegral_exp_neg_mul hν hν₀ hF hv ha).eventually
      (lt_mem_nhds (hab.trans_le hlow))] with k hk
    exact hk.trans_le (setIntegral_exp_neg_mul_mem_Icc ha.le (hμ k a ha) v).2
  · obtain ⟨a, hab, ha⟩ := (((hexp _).eventually (lt_mem_nhds hb)).and
      self_mem_nhdsWithin).exists
    have ha : 0 < a := ha
    have hup := (setIntegral_exp_neg_mul_mem_Icc ha.le (hν.integrable ha) v).2
    filter_upwards [(tendsto_setIntegral_exp_neg_mul hν hν₀ hF hv ha).eventually
      (gt_mem_nhds (hup.trans_lt hab))] with k hk
    exact lt_of_mul_lt_mul_left
      ((setIntegral_exp_neg_mul_mem_Icc ha.le (hμ k a ha) v).1.trans_lt hk)
      (Real.exp_pos _).le

/-- **The continuity theorem for Laplace transforms.** If measures `μ k` on `ℝ≥0` have integrable
exponential kernels at every positive parameter, and their Laplace transforms converge to `F t`
at every `t > 0`, then `F` is the Laplace transform on `(0, ∞)` of a measure `ν` on `ℝ≥0`, and the
mass functions of `μ k` converge to that of `ν` at every point `v` that `ν` does not charge.

The measure `ν` is unique (`TauCeti.RepresentsLaplaceOnIoi.unique`) and may have infinite mass. -/
theorem tendsto_massFunction_of_tendsto_laplaceTransform {μ : ℕ → Measure ℝ≥0} {F : ℝ → ℝ}
    (hμ : ∀ k, ∀ t > (0 : ℝ), Integrable (fun p : ℝ≥0 ↦ Real.exp (-(t * p))) (μ k))
    (hF : ∀ t > (0 : ℝ), Tendsto (fun k ↦ laplaceTransform (μ k) t) atTop (𝓝 (F t))) :
    ∃ ν : Measure ℝ≥0, RepresentsLaplaceOnIoi ν F ∧
      ∀ v : ℝ, ν {p : ℝ≥0 | (p : ℝ) = v} = 0 →
        Tendsto (fun k ↦ massFunction (μ k) v) atTop (𝓝 (massFunction ν v)) := by
  have hcm : IsCompletelyMonotoneOnIoi F :=
    isCompletelyMonotoneOnIoi_of_tendsto (F := fun k ↦ laplaceTransform (μ k))
      (.of_forall fun k ↦ RepresentsLaplaceOnIoi.isCompletelyMonotoneOnIoi
        (f := laplaceTransform (μ k)) (representsLaplaceOnIoi_iff.mpr ⟨hμ k, fun _ _ ↦ rfl⟩)) hF
  obtain ⟨ν, hν⟩ := exists_representsLaplaceOnIoi_of_isCompletelyMonotoneOnIoi hcm
  exact ⟨ν, hν, fun v hv ↦ hν.tendsto_massFunction hμ hF hv⟩

end TauCeti
