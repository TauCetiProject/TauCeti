/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.MeasureTheory.ApproximateTangentSpace
import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.Analysis.Distribution.OrderZero

/-!
# Dilation invariant measures

Let `μ` be a measure on a finite-dimensional real inner product space `E` that is finite on compact
sets, let `x ∈ E` and `k : ℕ`. The measure is invariant under the dilations about `x`, that is,
`μ(x + r A) = r ^ k μ(x + A)` for every `r > 0`, as soon as it satisfies the infinitesimal
condition

`k ∫ φ dμ + ∫ Dφ(y)(y - x) dμ(y) = 0`

for every smooth compactly supported `φ : E → ℝ`
(`MeasureTheory.Measure.blowUp_eq_map_sub_of_forall_integral_fderiv`). Indeed the condition for
`y ↦ φ(r⁻¹ (y - x))` says that `r ↦ r ^ (-k) ∫ φ(r⁻¹ (y - x)) dμ(y)` has derivative `0`.

The test functions must be allowed to depend on the direction of `y - x`: radial test functions only
determine the masses of the balls about `x`, and a measure with `μ(B_r(x)) = r ^ k μ(B_1(x))` for
every `r > 0` need not be invariant under dilations.

For the weight of a stationary varifold whose planes contain the position vector, the condition is
the vanishing of the first variation on the fields `φ(y) (y - x)`; this is how the weights of
varifold tangents are shown to be conical.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, 19.3.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology ContDiff

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

variable {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {k : ℕ} {x : E} {r : ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The radial derivative `z ↦ Dφ(z) z` of a compactly supported `C¹` function vanishes far from `0`
and is bounded. -/
private theorem exists_forall_abs_fderiv_apply_self_le {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) : ∃ R M : ℝ, 0 < R ∧ 0 ≤ M ∧
      ∀ z, |fderiv ℝ φ z z| ≤ (closedBall 0 R).indicator (fun _ ↦ M) z := by
  have hcont : Continuous fun z ↦ fderiv ℝ φ z z :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hc : HasCompactSupport fun z ↦ fderiv ℝ φ z z :=
    HasCompactSupport.intro hφc fun z hz ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hz (tsupport_fderiv_subset ℝ h), zero_apply]
  obtain ⟨M, hM⟩ := hcont.bounded_above_of_compact_support hc
  obtain ⟨R, hR, hsub⟩ := hφc.isBounded.subset_closedBall_lt 0 0
  refine ⟨R, M, hR, (norm_nonneg _).trans (hM 0), fun z ↦ ?_⟩
  by_cases hz : z ∈ closedBall 0 R
  · rw [indicator_of_mem hz]
    exact hM z
  · rw [indicator_of_notMem hz, image_eq_zero_of_notMem_tsupport fun h ↦
      hz (hsub (tsupport_fderiv_subset ℝ h)), zero_apply, abs_zero]

/-- The integrals of the dilated functions `y ↦ φ(r⁻¹ (y - x))` are differentiable in `r`. -/
private theorem hasDerivAt_integral_comp_inv_smul_sub {φ : E → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ ↦ ∫ y, φ (s⁻¹ • (y - x)) ∂μ)
      (∫ y, -(r⁻¹ * fderiv ℝ φ (r⁻¹ • (y - x)) (r⁻¹ • (y - x))) ∂μ) r := by
  obtain ⟨R, M, hR, hM, hbound⟩ := exists_forall_abs_fderiv_apply_self_le hφ hφc
  have hcont : Continuous fun z ↦ fderiv ℝ φ z z :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_id
  have hdil (s : ℝ) : Continuous fun y : E ↦ s⁻¹ • (y - x) := by fun_prop
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (r / 2) (2 * r))
    (F := fun s y ↦ φ (s⁻¹ • (y - x)))
    (F' := fun s y ↦ -(s⁻¹ * fderiv ℝ φ (s⁻¹ • (y - x)) (s⁻¹ • (y - x))))
    (bound := (closedBall x (2 * r * R)).indicator fun _ ↦ 2 / r * M)
    (Ioo_mem_nhds (by linarith) (by linarith))
    (.of_forall fun s ↦ (hφ.continuous.comp (hdil s)).aestronglyMeasurable) ?_
    ((hcont.comp (hdil r)).const_mul r⁻¹).neg.aestronglyMeasurable ?_ ?_ ?_).2
  · have hc := hφc.comp_homeomorph (blowUpDilation x hr.ne')
    simp only [Function.comp_def, coe_blowUpDilation] at hc
    exact (hφ.continuous.comp (hdil r)).integrable_of_hasCompactSupport hc
  · refine ae_of_all _ fun y s hs ↦ ?_
    have hs₀ : 0 < s := (half_pos hr).trans hs.1
    have hsr : s⁻¹ ≤ 2 / r := by
      rw [inv_le_comm₀ hs₀ (by positivity), inv_div]
      exact hs.1.le
    rw [norm_neg, norm_mul, Real.norm_of_nonneg (inv_nonneg.2 hs₀.le), Real.norm_eq_abs]
    by_cases hy : y ∈ closedBall x (2 * r * R)
    · rw [indicator_of_mem hy]
      gcongr
      exact (hbound _).trans (indicator_le_self' (fun _ _ ↦ hM) _)
    · have hy' : s⁻¹ • (y - x) ∉ closedBall 0 R := fun h ↦ hy <| by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hs₀.le),
          inv_mul_le_iff₀ hs₀] at h
        rw [mem_closedBall_iff_norm]
        exact h.trans (by gcongr; exact hs.2.le)
      have := hbound (s⁻¹ • (y - x))
      rw [indicator_of_notMem hy'] at this
      rw [indicator_of_notMem hy, le_antisymm this (abs_nonneg _), mul_zero]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (isCompact_closedBall x _).measure_lt_top.ne)
  · refine ae_of_all _ fun y s hs ↦ ?_
    have hs₀ : s ≠ 0 := ((half_pos hr).trans hs.1).ne'
    have h := ((hφ.differentiable one_ne_zero) (s⁻¹ • (y - x))).hasFDerivAt.comp_hasDerivAt s
      ((hasDerivAt_inv hs₀).smul_const (y - x))
    refine h.congr_deriv ?_
    simp only [map_smul, smul_eq_mul]
    field_simp

/-- **The infinitesimal criterion for dilation invariance.** Let `μ` be finite on compact sets. If
`k ∫ φ dμ + ∫ Dφ(y)(y - x) dμ(y) = 0` for every smooth compactly supported `φ`, then all the
`k`-dimensional blow-ups of `μ` at `x` agree with the translate of `μ` that takes `x` to `0`. -/
theorem blowUp_eq_map_sub_of_forall_integral_fderiv
    (h : ∀ φ : E → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      k * ∫ y, φ y ∂μ + ∫ y, fderiv ℝ φ y (y - x) ∂μ = 0) (hr : 0 < r) :
    μ.blowUp k x r = μ.map (· - x) := by
  have hone : μ.blowUp k x 1 = μ.map (· - x) := by simp [blowUp_def]
  have := isLocallyFiniteMeasure_blowUp (μ := μ) (k := k) (x := x) hr
  have := isLocallyFiniteMeasure_blowUp (μ := μ) (k := k) (x := x) one_pos
  rw [← hone]
  refine ext_of_forall_integral_eq_of_contDiff fun φ hφ hφc ↦ ?_
  rw [integral_blowUp hr, integral_blowUp one_pos]
  have hderiv {s : ℝ} (hs : 0 < s) :
      HasDerivAt (fun s : ℝ ↦ (s ^ k)⁻¹ • ∫ y, φ (s⁻¹ • (y - x)) ∂μ) 0 s := by
    -- The hypothesis for `y ↦ φ(s⁻¹ (y - x))` evaluates the derivative of the integral.
    have hd := h (fun y ↦ φ (s⁻¹ • (y - x))) (by fun_prop) (by
      simpa [Function.comp_def] using hφc.comp_homeomorph (blowUpDilation x hs.ne'))
    have hfd (y : E) : fderiv ℝ (fun y ↦ φ (s⁻¹ • (y - x))) y (y - x) =
        fderiv ℝ φ (s⁻¹ • (y - x)) (s⁻¹ • (y - x)) := by
      rw [fderiv_comp_sub (f := fun z ↦ φ (s⁻¹ • z)), fderiv_comp_smul]
      simp
    simp only [hfd] at hd
    have hi := hasDerivAt_integral_comp_inv_smul_sub (μ := μ) (x := x) (hφ.of_le (by simp)) hφc hs
    rw [integral_neg, integral_const_mul] at hi
    refine (((hasDerivAt_pow k s).inv (pow_ne_zero k hs.ne')).smul hi).congr_deriv ?_
    rw [eq_neg_of_add_eq_zero_right hd]
    rcases k with _ | k
    · simp
    · simp only [smul_eq_mul, Nat.add_sub_cancel, Pi.inv_apply]
      field_simp
      ring
  exact isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs ↦ (hderiv hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ (hderiv hs).deriv) (mem_Ioi.2 hr) (mem_Ioi.2 one_pos)

end MeasureTheory.Measure
