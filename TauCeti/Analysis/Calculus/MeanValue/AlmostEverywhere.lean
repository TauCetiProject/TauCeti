/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Measure.Haar.Disintegration
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Convex.Topology

/-!
# Mean value inequalities with an almost everywhere bound

A Lipschitz function on a segment is absolutely continuous there, so an upper bound for its
derivative along the segment at almost every point bounds its increment. For a locally Lipschitz
function on an open convex subset of a finite-dimensional space, a bound at almost every point of
the set is enough, although a given segment is a null set in dimension at least two: by Fubini's
theorem almost every translate of the segment meets the exceptional set in a null set, and the
increment is continuous in the translation.

## Main results

* `LipschitzOnWith.sub_le_of_ae_segment_fderiv_le`: the inequality along one segment.
* `LocallyLipschitzOn.sub_le_of_ae_fderiv_le`: the inequality on an open convex set, from a bound
  at almost every point for an additive Haar measure.

The proof is adapted from B. Braams, `lean-CKMA` (<https://github.com/bjbraams/lean-CKMA>).
-/

public section

open Filter Topology Set MeasureTheory
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ}

/-- If `f` is Lipschitz on the segment from `y` to `y + v` and, at almost every point of it,
differentiable with derivative at most `c` in the direction `v`, then `f (y + v) - f y ≤ c`. -/
theorem LipschitzOnWith.sub_le_of_ae_segment_fderiv_le {K : ℝ≥0} {y v : E} {c : ℝ}
    (hf : LipschitzOnWith K f (segment ℝ y (y + v)))
    (hd : ∀ᵐ t : ℝ, t ∈ Icc (0 : ℝ) 1 →
      DifferentiableAt ℝ f (y + t • v) ∧ fderiv ℝ f (y + t • v) v ≤ c) :
    f (y + v) - f y ≤ c := by
  have hline : LipschitzWith ‖v‖₊ fun t : ℝ ↦ y + t • v :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [dist_add_left, dist_eq_norm, ← sub_smul, norm_smul, mul_comm, dist_eq_norm, coe_nnNorm]
  have hmaps : MapsTo (fun t : ℝ ↦ y + t • v) (uIcc 0 1) (segment ℝ y (y + v)) := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [segment_eq_image', add_sub_cancel_left]
    exact mem_image_of_mem _ ht
  have hac := (hf.comp hline.lipschitzOnWith hmaps).absolutelyContinuousOnInterval
  have hle : ∫ t in (0 : ℝ)..1, deriv (f ∘ fun t : ℝ ↦ y + t • v) t ≤ ∫ _ in (0 : ℝ)..1, c := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hac.intervalIntegrable_deriv
      intervalIntegrable_const ((ae_restrict_iff' measurableSet_Icc).2 ?_)
    filter_upwards [hd] with t ht htI
    have hpath : HasDerivAt (fun t : ℝ ↦ y + t • v) v t := by
      simpa only [id, one_smul] using ((hasDerivAt_id t).smul_const v).const_add y
    rw [((ht htI).1.hasFDerivAt.comp_hasDerivAt t hpath).deriv]
    exact (ht htI).2
  rw [hac.integral_deriv_eq_sub] at hle
  simpa using hle

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure]

/-- **A mean value inequality with an almost everywhere bound.** If `f` is locally Lipschitz on an
open convex set `V` of a finite-dimensional space and `fderiv ℝ f w (z - y) ≤ c` for almost every
`w ∈ V`, where `y, z ∈ V`, then `f z - f y ≤ c`. -/
theorem LocallyLipschitzOn.sub_le_of_ae_fderiv_le {V : Set E} (hf : LocallyLipschitzOn V f)
    (hVo : IsOpen V) (hV : Convex ℝ V) {y z : E} (hy : y ∈ V) (hz : z ∈ V) {c : ℝ}
    (hc : ∀ᵐ w ∂μ, w ∈ V → fderiv ℝ f w (z - y) ≤ c) : f z - f y ≤ c := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  obtain ⟨v, rfl⟩ : ∃ v, z = y + v := ⟨z - y, (add_sub_cancel y z).symm⟩
  rw [add_sub_cancel_left] at hc
  -- The points `w` for which the translate `w + v` stays in `V`.
  have hW : IsOpen (V ∩ (· + v) ⁻¹' V) := hVo.inter (hVo.preimage (by fun_prop))
  -- The inequality holds for almost every base point, by Fubini's theorem.
  have hae : ∀ᵐ w ∂μ, w ∈ V ∩ (· + v) ⁻¹' V → f (w + v) - f w ≤ c := by
    have hgood : ∀ᵐ w ∂μ, w ∈ V → DifferentiableAt ℝ f w ∧ fderiv ℝ f w v ≤ c := by
      filter_upwards [hf.ae_differentiableAt_of_mem (μ := μ) hVo, hc] with w h₁ h₂ hw
      exact ⟨h₁ hw, h₂ hw⟩
    obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
    filter_upwards [(ae_ae_add_linearMap_mem_iff (LinearMap.toSpanSingleton ℝ E v) volume μ
      hNm.compl).2 (measure_eq_zero_iff_ae_notMem.1 hN0)] with w hw hwV
    have hseg : segment ℝ w (w + v) ⊆ V := hV.segment_subset hwV.1 hwV.2
    obtain ⟨K, hK⟩ := (hf.mono hseg).exists_lipschitzOnWith_of_compact
      (TauCeti.isCompact_segment ℝ w (w + v))
    refine hK.sub_le_of_ae_segment_fderiv_le ?_
    filter_upwards [hw] with t ht htI
    by_contra hnot
    refine ht (hN fun h ↦ hnot (h (hseg ?_)))
    rw [segment_eq_image', add_sub_cancel_left]
    exact mem_image_of_mem _ htI
  -- The increment is continuous in the base point, and a conull set is dense.
  have hcont : ContinuousAt (fun w ↦ f (w + v) - f w) y :=
    (ContinuousAt.comp (f := (· + v)) (hf.continuousOn.continuousAt (hVo.mem_nhds hz))
      (by fun_prop)).sub (hf.continuousOn.continuousAt (hVo.mem_nhds hy))
  by_contra! hlt
  obtain ⟨w, hw, hwW, hlt'⟩ :=
    ((mem_closure_iff_frequently.1 (Measure.dense_of_ae hae y)).and_eventually
      ((hW.eventually_mem ⟨hy, hz⟩).and (hcont.eventually (lt_mem_nhds hlt)))).exists
  exact (hw hwW).not_gt hlt'
