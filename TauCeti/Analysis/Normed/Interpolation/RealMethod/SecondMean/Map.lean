/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Map

/-!
# Exact interpolation for the Lions–Peetre second mean

Compatible bounded endpoint maps send mean representations to mean representations.
The product formula for the second mean then gives the interpolation bound
`M₀ ^ (1 - θ) * M₁ ^ θ`. The representation exponents may differ and may be infinite.

Contractive endpoint maps decrease the second mean. Consequently a contractive retract of
couples preserves the second mean exactly. This allows one to compute interpolation norms
in a complemented subcouple, for example on the range of a common averaging projection.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Appendix C.3.
-/

public noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V Y₀ Y₁ W : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W]
  (C : CompatibleCouple 𝕜 X₀ X₁ V) {D : CompatibleCouple 𝕜 Y₀ Y₁ W}
  (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
  (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))
  {θ : ℝ} {p₀ p₁ : ℝ≥0∞}

omit [ContinuousAdd V] in
/-- The first weighted norm is multiplied by at most the first endpoint bound. -/
theorem meanENormFst_interMap_le {M₀ : ℝ}
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) {u : ℝ → C.inter}
    (hu : AEStronglyMeasurable u multHaar) :
    D.meanENormFst θ p₀ (fun t => C.interMap T₀ T₁ h (u t)) ≤
      ENNReal.ofReal M₀ * C.meanENormFst θ p₀ u := by
  rw [meanENormFst_def, meanENormFst_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (D.aestronglyMeasurable_rpow_mul_norm_interFst
      ((C.interMap T₀ T₁ h).continuous.comp_aestronglyMeasurable hu) _) ?_ _
  filter_upwards [ae_pos_multHaar] with t ht
  simp only [interFst_apply, coe_interMap_fst, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))]
  nlinarith [mul_le_mul_of_nonneg_left (h₀ (u t).val.1)
    (Real.rpow_nonneg ht.le (-θ))]

omit [ContinuousAdd V] in
/-- The second weighted norm is multiplied by at most the second endpoint bound. -/
theorem meanENormSnd_interMap_le {M₁ : ℝ}
    (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) {u : ℝ → C.inter}
    (hu : AEStronglyMeasurable u multHaar) :
    D.meanENormSnd θ p₁ (fun t => C.interMap T₀ T₁ h (u t)) ≤
      ENNReal.ofReal M₁ * C.meanENormSnd θ p₁ u := by
  rw [meanENormSnd_def, meanENormSnd_def]
  refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
    (D.aestronglyMeasurable_rpow_mul_norm_interSnd
      ((C.interMap T₀ T₁ h).continuous.comp_aestronglyMeasurable hu) _) ?_ _
  filter_upwards [ae_pos_multHaar] with t ht
  simp only [interSnd_apply, coe_interMap_snd, Real.norm_of_nonneg
    (mul_nonneg (Real.rpow_nonneg ht.le _) (norm_nonneg _))]
  nlinarith [mul_le_mul_of_nonneg_left (h₁ (u t).val.2)
    (Real.rpow_nonneg ht.le (1 - θ))]

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [NormedSpace ℝ Y₀] [IsScalarTower ℝ 𝕜 Y₀]
  [NormedSpace ℝ Y₁] [IsScalarTower ℝ 𝕜 Y₁] [T1Space V] [T1Space W]
  [CompleteSpace C.SumSpace] [CompleteSpace D.SumSpace]

/-- Compatible endpoint maps transport integral representations through their induced sum map. -/
theorem IsMeanRepresentation.interMap {u : ℝ → C.inter} {x : C.SumSpace}
    (hu : C.IsMeanRepresentation u x) :
    D.IsMeanRepresentation (fun t => C.interMap T₀ T₁ h (u t))
      (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h x) := by
  let T := C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h
  have heq (t : ℝ) : D.fstToSum (D.interFst (C.interMap T₀ T₁ h (u t))) =
      T (C.fstToSum (C.interFst (u t))) := by
    rw [interFst_apply, coe_interMap_fst]
    simpa only [interFst_apply, ContinuousLinearMap.comp_apply] using
      (C.sumLift_fstToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (C.interFst (u t))).symm
  rw [isMeanRepresentation_iff]
  refine ⟨(C.interMap T₀ T₁ h).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable,
    ?_, ?_⟩
  · simp_rw [heq]
    exact (T.restrictScalars ℝ).integrable_comp hu.integrable
  · simp_rw [heq]
    simpa only [ContinuousLinearMap.coe_restrictScalars', hu.integral_eq] using
      (T.restrictScalars ℝ).integral_comp_comm hu.integrable

/-- Endpoint contractions decrease the second mean, for every parameter and exponents. -/
theorem secondMean_sumLift_le_of_norm_le
    (h₀ : ∀ x, ‖T₀ x‖ ≤ ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ ‖x‖) (x : C.SumSpace) :
    D.secondMean θ p₀ p₁ (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h x) ≤
      C.secondMean θ p₀ p₁ x := by
  refine le_secondMean fun u hu =>
    (secondMean_le (IsMeanRepresentation.interMap C T₀ T₁ h hu)).trans ?_
  exact max_le_max
    (by
      simpa using meanENormFst_interMap_le C T₀ T₁ h (M₀ := 1) (by simpa using h₀)
        hu.aestronglyMeasurable)
    (by
      simpa using meanENormSnd_interMap_le C T₀ T₁ h (M₁ := 1) (by simpa using h₁)
        hu.aestronglyMeasurable)

/-- **Exact interpolation for the second mean.** Positive endpoint bounds `M₀, M₁` give
the bound `M₀ ^ (1 - θ) * M₁ ^ θ`, including infinite representation exponents and infinite
second means. -/
theorem secondMean_sumLift_le (hθ : θ ∈ Set.Ioo 0 1) (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0)
    {M₀ M₁ : ℝ} (hM₀ : 0 < M₀) (hM₁ : 0 < M₁)
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖)
    (x : C.SumSpace) :
    D.secondMean θ p₀ p₁ (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h x) ≤
      ENNReal.ofReal M₀ ^ (1 - θ) * ENNReal.ofReal M₁ ^ θ * C.secondMean θ p₀ p₁ x := by
  have hc₀ : ENNReal.ofReal M₀ ^ (1 - θ) * ENNReal.ofReal M₁ ^ θ ≠ 0 := by positivity
  have hc₁ : ENNReal.ofReal M₀ ^ (1 - θ) * ENNReal.ofReal M₁ ^ θ ≠ ⊤ := by finiteness
  rw [C.secondMean_eq_iInf_mul hθ hp₀ hp₁,
    ENNReal.mul_iInf_of_ne hc₀ hc₁]
  refine le_iInf fun u => ?_
  rw [ENNReal.mul_iInf_of_ne hc₀ hc₁]
  refine le_iInf fun hu => ?_
  calc D.secondMean θ p₀ p₁ _ ≤
        D.meanENormFst θ p₀ (fun t => C.interMap T₀ T₁ h (u t)) ^ (1 - θ) *
          D.meanENormSnd θ p₁ (fun t => C.interMap T₀ T₁ h (u t)) ^ θ :=
      secondMean_le_rpow_mul_rpow hθ hp₀ hp₁ (IsMeanRepresentation.interMap C T₀ T₁ h hu)
    _ ≤ (ENNReal.ofReal M₀ * C.meanENormFst θ p₀ u) ^ (1 - θ) *
        (ENNReal.ofReal M₁ * C.meanENormSnd θ p₁ u) ^ θ := by
      gcongr
      · linarith [hθ.2]
      · exact meanENormFst_interMap_le C T₀ T₁ h h₀ hu.aestronglyMeasurable
      · exact hθ.1.le
      · exact meanENormSnd_interMap_le C T₀ T₁ h h₁ hu.aestronglyMeasurable
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith [hθ.2]),
        ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le]
      ring

/-- On the finite domain the geometric-mean estimate also allows zero endpoint bounds.
If one bound vanishes, the sum map vanishes on every element admitting a mean representation. -/
theorem secondMean_sumLift_le_of_lt_top (hθ : θ ∈ Set.Ioo 0 1)
    (hp₀ : p₀ ≠ 0) (hp₁ : p₁ ≠ 0) {M₀ M₁ : ℝ}
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖)
    {x : C.SumSpace} (hx : C.secondMean θ p₀ p₁ x < ⊤) :
    D.secondMean θ p₀ p₁ (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h x) ≤
      ENNReal.ofReal M₀ ^ (1 - θ) * ENNReal.ofReal M₁ ^ θ * C.secondMean θ p₀ p₁ x := by
  have hrepr : ∃ u, C.IsMeanRepresentation u x := by
    rw [secondMean_def] at hx
    obtain ⟨u, hu⟩ := iInf_lt_iff.1 hx
    obtain ⟨hu, -⟩ := iInf_lt_iff.1 hu
    exact ⟨u, hu⟩
  obtain ⟨u, hu⟩ := hrepr
  have hv := IsMeanRepresentation.interMap C T₀ T₁ h hu
  by_cases hM₀ : 0 < M₀
  · by_cases hM₁ : 0 < M₁
    · exact secondMean_sumLift_le C T₀ T₁ h hθ hp₀ hp₁ hM₀ hM₁ h₀ h₁ x
    · have hzero : D.meanENormSnd θ p₁ (fun t => C.interMap T₀ T₁ h (u t)) = 0 := by
        apply le_antisymm _ zero_le
        simpa [ENNReal.ofReal_of_nonpos (le_of_not_gt hM₁)] using
          meanENormSnd_interMap_le C T₀ T₁ h (θ := θ) (p₁ := p₁) h₁ hu.aestronglyMeasurable
      rw [hv.eq_zero_of_ae_eq_zero ((meanENormSnd_eq_zero_iff hp₁).1 hzero), secondMean_zero]
      exact zero_le
  · have hzero : D.meanENormFst θ p₀ (fun t => C.interMap T₀ T₁ h (u t)) = 0 := by
      apply le_antisymm _ zero_le
      simpa [ENNReal.ofReal_of_nonpos (le_of_not_gt hM₀)] using
        meanENormFst_interMap_le C T₀ T₁ h (θ := θ) (p₀ := p₀) h₀ hu.aestronglyMeasurable
    rw [hv.eq_zero_of_ae_eq_zero ((meanENormFst_eq_zero_iff hp₀).1 hzero), secondMean_zero]
    exact zero_le

/-- **Contractive retracts preserve the second mean.** If the inclusion and projection are
contractions at both endpoints and their composite is the identity, the inclusion is isometric
for the second mean, also outside its finite domain. -/
theorem secondMean_sumLift_eq_of_leftInverse
    (P₀ : Y₀ →L[𝕜] X₀) (P₁ : Y₁ →L[𝕜] X₁)
    (hP : ∀ y : D.inter, C.fstToSum (P₀ (D.interFst y)) = C.sndToSum (P₁ (D.interSnd y)))
    (hPI₀ : Function.LeftInverse P₀ T₀) (hPI₁ : Function.LeftInverse P₁ T₁)
    (hT₀ : ∀ x, ‖T₀ x‖ ≤ ‖x‖) (hT₁ : ∀ x, ‖T₁ x‖ ≤ ‖x‖)
    (hP₀ : ∀ y, ‖P₀ y‖ ≤ ‖y‖) (hP₁ : ∀ y, ‖P₁ y‖ ≤ ‖y‖) (x : C.SumSpace) :
    D.secondMean θ p₀ p₁ (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h x) =
      C.secondMean θ p₀ p₁ x := by
  apply le_antisymm (secondMean_sumLift_le_of_norm_le C T₀ T₁ h hT₀ hT₁ x)
  have hp := secondMean_sumLift_le_of_norm_le D (θ := θ) (p₀ := p₀) (p₁ := p₁)
    P₀ P₁ hP hP₀ hP₁ (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h x)
  rwa [leftInverse_sumLift T₀ T₁ h P₀ P₁ hP hPI₀ hPI₁ x] at hp

end TauCeti.CompatibleCouple
