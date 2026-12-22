/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import TauCeti.Geometry.MeasureTheory.Varifold.FirstVariation.Jacobian
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# First variation under affine test deformations on an open domain

For a compactly supported continuously differentiable vector field on an open set, the derivative
of the compensated Jacobian integral under its affine displacement equals weak first variation.
An estimate from the least and greatest stretching of a linear map bounds the difference
quotients on the support of the field.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, §39.

Adapted from Riccardo Brasca's
[ColdingMinicozziTheory](https://github.com/riccardobrasca/ColdingMinicozziTheory)
formalization, commits
`2decfffcae50e5accd553d9ae986520ab2437a1a`,
`c796522d2e5923ab88447ab34cccab03995f048e`, and
`c6842a2473492459cd0b601de59a96c63c76f998`.
-/

public noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Distributions Topology

namespace Euclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {k : ℕ}

private def displacementJacobian (t : ℝ) (A : E →L[ℝ] E) (P : grassmannian ℝ E k) : ℝ :=
  ((((1 : E →L[ℝ] E) + t • A).toLinearMap.domRestrict P.val.range).normDet - 1)

private theorem displacementJacobian_zero (A : E →L[ℝ] E) (P : grassmannian ℝ E k) :
    displacementJacobian 0 A P = 0 := by
  simp only [displacementJacobian, zero_smul, add_zero]
  simp [ContinuousLinearMap.toLinearMap_one, LinearMap.domRestrict, Module.End.one_eq_id]

private theorem hasDerivAt_displacementJacobian (A : E →L[ℝ] E) (P : grassmannian ℝ E k) :
    HasDerivAt (fun t ↦ displacementJacobian t A P) (LinearMap.trace ℝ E (P.val.comp A)) 0 := by
  have hA : HasDerivAt (fun t : ℝ ↦ (1 : E →L[ℝ] E) + t • A) A 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const A).const_add (1 : E →L[ℝ] E)
  have h := (ContinuousLinearMap.hasDerivAt_normDet_domRestrict_of_eq_one P.val.range hA
    (by simp)).sub_const 1
  obtain ⟨_, hp⟩ := grassmannian.eq_starProjection_range P.property
  exact h.congr_deriv (congrArg (fun Q : E →L[ℝ] E ↦ LinearMap.trace ℝ E (Q.comp A)) hp.symm)

private theorem norm_inv_mul_displacementJacobian_le (t : ℝ) (A : E →L[ℝ] E)
    (P : grassmannian ℝ E k) {M : ℝ} (hA : ‖A‖ ≤ M) (htM : |t| * M ≤ 1) :
    ‖t⁻¹ * displacementJacobian t A P‖ ≤ M * k * 2 ^ (k - 1) := by
  by_cases ht : t = 0
  · subst t
    simp only [inv_zero, zero_mul, norm_zero]
    positivity [le_trans (norm_nonneg A) hA]
  have htA : ‖t • A‖ ≤ |t| * M := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hA (abs_nonneg _)
  have h := (t • A).abs_normDet_domRestrict_one_add_sub_one_le P.val.range (htA.trans htM)
  rw [grassmannian.finrank_range P.property] at h
  rw [Real.norm_eq_abs, abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr ht)]
  unfold displacementJacobian
  calc
    _ ≤ ‖t • A‖ * k * 2 ^ (k - 1) := h
    _ ≤ (|t| * M) * k * 2 ^ (k - 1) := by gcongr
    _ = _ := by ring

variable [MeasurableSpace E] [BorelSpace E] {W : Opens E}
local notation "Q" => W × grassmannian ℝ E k

private theorem hasDerivAt_integral_displacementJacobian
    (V : Measure Q) [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E)) :
    HasDerivAt (fun t ↦ ∫ q : Q, displacementJacobian t (fderiv ℝ X q.1) q.2 ∂V)
      (firstVariation V X) 0 := by
  let A (q : Q) := fderiv ℝ X q.1
  let F (t : ℝ) (q : Q) := t⁻¹ * displacementJacobian t (A q) q.2
  have hDX := X.contDiff.continuous_fderiv one_ne_zero
  have hA : Continuous A := hDX.comp (continuous_subtypeVal.comp continuous_fst)
  let K : Set Q := {q | (q.1 : E) ∈ tsupport X}
  have hK : IsCompact K := isProperMap_fst_of_compactSpace.isCompact_preimage
    (Topology.IsInducing.subtypeVal.isCompact_preimage' X.hasCompactSupport
      (by simpa using X.tsupport_subset))
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  let M := max C 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  let D := K.indicator fun _ ↦ M * k * 2 ^ (k - 1)
  have hD : Integrable D V := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator
    hK.measurableSet
  have hbound : ∀ᶠ t in 𝓝[≠] (0 : ℝ), ∀ᵐ q ∂V, ‖F t q‖ ≤ D q := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 (inv_pos.mpr hM))]
      with t ht
    have htM : |t| * M ≤ 1 := by
      have ht_inv : |t| ≤ M⁻¹ := by simpa [Real.dist_eq] using (Metric.mem_ball.mp ht).le
      exact (le_div_iff₀ hM).mp (by simpa only [one_div] using ht_inv)
    refine .of_forall fun q ↦ ?_
    by_cases hq : q ∈ K
    · rw [show D q = _ from indicator_of_mem hq _]
      exact norm_inv_mul_displacementJacobian_le t (A q) q.2
        ((hC q hq).trans (le_max_left _ _)) htM
    · rw [show D q = _ from indicator_of_notMem hq _]
      have hzero : A q = 0 := fderiv_of_notMem_tsupport (𝕜 := ℝ) hq
      simp only [F, hzero, displacementJacobian, smul_zero, add_zero]
      simp [ContinuousLinearMap.toLinearMap_one, LinearMap.domRestrict, Module.End.one_eq_id]
  have hmeas (t : ℝ) : AEStronglyMeasurable (F t) V := by
    have hcont : Continuous fun q : Q ↦ ((1 : E →L[ℝ] E) + t • A q, q.2) :=
      (continuous_const.add (hA.const_smul t)).prodMk continuous_snd
    exact (continuous_const.mul
      ((grassmannian.continuous_normDet_domRestrict.comp hcont).sub
        continuous_const)).aestronglyMeasurable
  have hlim (q : Q) : Tendsto (fun t ↦ F t q) (𝓝[≠] 0) (𝓝 (tangentialDivergence X q.1 q.2)) := by
    simpa only [F, zero_add, displacementJacobian_zero, sub_zero, smul_eq_mul,
      tangentialDivergence_def, A] using
      (hasDerivAt_displacementJacobian (A q) q.2).tendsto_slope_zero
  have h := tendsto_integral_filter_of_dominated_convergence D (.of_forall hmeas) hbound hD
    (.of_forall hlim)
  rw [hasDerivAt_iff_tendsto_slope_zero, firstVariation_apply]
  simpa only [F, A, zero_add, displacementJacobian_zero, integral_zero, sub_zero,
    smul_eq_mul, integral_const_mul] using h

/-- For a compactly supported continuously differentiable vector field on an open Euclidean
domain, the derivative of the compensated area Jacobian integral under its affine displacement
at `t = 0` equals the varifold first variation `firstVariation V X`. -/
theorem hasDerivAt_integral_normDet_id_add_smul_sub_one
    (V : Measure Q) [IsFiniteMeasureOnCompacts V] (X : 𝓓^{1}(W, E)) :
    HasDerivAt (fun t : ℝ ↦ ∫ q : Q,
      ((fderiv ℝ (fun y : E ↦ y + t • X y) (q.1 : E)).toLinearMap.domRestrict
        q.2.val.range).normDet - 1 ∂V) (firstVariation V X) 0 := by
  have hDX (t : ℝ) (x : E) : fderiv ℝ (fun y ↦ y + t • X y) x = 1 + t • fderiv ℝ X x := by
    exact ((hasFDerivAt_id x).add
      ((X.contDiff.differentiable one_ne_zero x).hasFDerivAt.const_smul t)).fderiv
  simp only [hDX]
  exact hasDerivAt_integral_displacementJacobian V X

end Euclidean
