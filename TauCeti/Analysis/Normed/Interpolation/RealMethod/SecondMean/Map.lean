/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.CompatibleCouple.Map
import TauCeti.Analysis.Normed.Group.Basic

/-!
# Exact interpolation for the Lions–Peetre second mean

Compatible bounded endpoint maps send mean representations to mean representations.
The product formula for the second mean then gives the interpolation bound
`M₀ ^ (1 - θ) * M₁ ^ θ`. The representation exponents may differ and may be infinite.

Contractive endpoint maps decrease the second mean. Consequently a contractive retract of
couples preserves the second mean exactly. This allows one to compute interpolation norms
in a complemented subcouple, for example on the range of a common averaging projection.

For `0 < θ < 1` and `1 ≤ p₀, p₁` the finite domain of the second mean is the normed space
`TauCeti.CompatibleCouple.MeanSpace`. Compatible endpoint maps induce the continuous linear map
`TauCeti.CompatibleCouple.MeanSpace.map` of these spaces. It lies over the map of sum spaces
(`TauCeti.CompatibleCouple.MeanSpace.toSumₗ_map`), respects identities, composition and the
inclusions of the intersections (`TauCeti.CompatibleCouple.MeanSpace.map_ofInter`), and has norm at
most `M₀ ^ (1 - θ) * M₁ ^ θ` for endpoint bounds `M₀, M₁`
(`TauCeti.CompatibleCouple.MeanSpace.norm_map_le`).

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
  rw [isMeanRepresentation_iff]
  refine ⟨(C.interMap T₀ T₁ h).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable,
    ?_, ?_⟩
  · simp_rw [← C.sumLift_fstToSum_interFst_interMap T₀ T₁ h]
    exact (T.restrictScalars ℝ).integrable_comp hu.integrable
  · simp_rw [← C.sumLift_fstToSum_interFst_interMap T₀ T₁ h]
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

/-! ### The induced map of second mean spaces -/

namespace TauCeti.CompatibleCouple.MeanSpace

variable {𝕜 X₀ X₁ V Y₀ Y₁ W : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁] [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  [NormedAddCommGroup Y₀] [NormedSpace 𝕜 Y₀] [NormedSpace ℝ Y₀] [IsScalarTower ℝ 𝕜 Y₀]
  [NormedAddCommGroup Y₁] [NormedSpace 𝕜 Y₁] [NormedSpace ℝ Y₁] [IsScalarTower ℝ 𝕜 Y₁]
  [AddCommGroup W] [Module 𝕜 W] [TopologicalSpace W] [ContinuousAdd W] [T1Space W]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {D : CompatibleCouple 𝕜 Y₀ Y₁ W}
  {θ : ℝ} {p₀ p₁ : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [hθ : Fact (θ ∈ Set.Ioo 0 1)]
  (T₀ : X₀ →L[𝕜] Y₀) (T₁ : X₁ →L[𝕜] Y₁)
  (h : ∀ x : C.inter, D.fstToSum (T₀ (C.interFst x)) = D.sndToSum (T₁ (C.interSnd x)))

section Map

variable [CompleteSpace C.SumSpace] [CompleteSpace D.SumSpace]

private theorem secondMean_sumLift_toSumₗ_le {M₀ M₁ : ℝ} (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖)
    (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) (u : C.MeanSpace θ p₀ p₁) :
    D.secondMean θ p₀ p₁ (C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (toSumₗ u)) ≤
      ENNReal.ofReal M₀ ^ (1 - θ) * ENNReal.ofReal M₁ ^ θ * C.secondMean θ p₀ p₁ (toSumₗ u) :=
  secondMean_sumLift_le_of_lt_top C T₀ T₁ h hθ.out (one_pos.trans_le Fact.out).ne'
    (one_pos.trans_le Fact.out).ne' h₀ h₁ (mem_secondMeanDomain_iff.1 (toSumₗ_mem u))

private theorem ofReal_rpow_mul_ofReal_rpow_lt_top (M₀ M₁ : ℝ) :
    ENNReal.ofReal M₀ ^ (1 - θ) * ENNReal.ofReal M₁ ^ θ < ⊤ :=
  ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.2 hθ.out.2.le) ENNReal.ofReal_ne_top)
    (ENNReal.rpow_lt_top_of_nonneg hθ.out.1.le ENNReal.ofReal_ne_top)

private theorem sumLift_toSumₗ_mem (u : C.MeanSpace θ p₀ p₁) :
    C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (toSumₗ u) ∈
      D.secondMeanDomain θ p₀ p₁ :=
  mem_secondMeanDomain_iff.2 <|
    (secondMean_sumLift_toSumₗ_le T₀ T₁ h T₀.le_opNorm T₁.le_opNorm u).trans_lt <|
      ENNReal.mul_lt_top (ofReal_rpow_mul_ofReal_rpow_lt_top _ _)
        (mem_secondMeanDomain_iff.1 (toSumₗ_mem u))

private theorem norm_mk_sumLift_toSumₗ_le {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖) (u : C.MeanSpace θ p₀ p₁) :
    ‖mk _ (sumLift_toSumₗ_mem T₀ T₁ h u)‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ := by
  have hu := mem_secondMeanDomain_iff.1 (toSumₗ_mem u)
  have hle := ENNReal.toReal_mono
    (ENNReal.mul_lt_top (ofReal_rpow_mul_ofReal_rpow_lt_top (θ := θ) M₀ M₁) hu).ne
    (secondMean_sumLift_toSumₗ_le T₀ T₁ h h₀ h₁ u)
  rwa [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hM₀, ENNReal.toReal_ofReal hM₁, ← norm_def, ← norm_mk] at hle

variable (θ p₀ p₁) in
/-- The map of second mean spaces induced by continuous linear maps `T₀ : X₀ → Y₀` and
`T₁ : X₁ → Y₁` that agree on the intersection. It lies over the map `x₀ + x₁ ↦ T₀ x₀ + T₁ x₁` of sum
spaces (`TauCeti.CompatibleCouple.MeanSpace.toSumₗ_map`), and its norm is at most
`M₀ ^ (1 - θ) * M₁ ^ θ` when `M₀`, `M₁` bound `T₀`, `T₁`
(`TauCeti.CompatibleCouple.MeanSpace.norm_map_le`). -/
def map : C.MeanSpace θ p₀ p₁ →L[𝕜] D.MeanSpace θ p₀ p₁ :=
  LinearMap.mkContinuous
    { toFun u := mk _ (sumLift_toSumₗ_mem T₀ T₁ h u)
      map_add' u v := by ext; simp
      map_smul' c u := by ext; simp }
    (‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ)
    (norm_mk_sumLift_toSumₗ_le T₀ T₁ h (norm_nonneg _) (norm_nonneg _) T₀.le_opNorm T₁.le_opNorm)

/-- The induced map lies over the map `x₀ + x₁ ↦ T₀ x₀ + T₁ x₁` of sum spaces. -/
@[simp]
theorem toSumₗ_map (u : C.MeanSpace θ p₀ p₁) :
    toSumₗ (map θ p₀ p₁ T₀ T₁ h u) =
      C.sumLift (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h (toSumₗ u) :=
  toSumₗ_mk _ _

/-- If `T₀` and `T₁` are both restrictions of one linear map `L` of the ambient spaces, the induced
map of the second mean spaces lies over `L`. -/
theorem sumSpaceEmbed_toSumₗ_map (L : V →ₗ[𝕜] W) (h₀ : ∀ x, D.embed₀ (T₀ x) = L (C.embed₀ x))
    (h₁ : ∀ x, D.embed₁ (T₁ x) = L (C.embed₁ x)) (u : C.MeanSpace θ p₀ p₁) :
    D.sumSpaceEmbed (toSumₗ (map θ p₀ p₁ T₀ T₁ h u)) = L (C.sumSpaceEmbed (toSumₗ u)) := by
  rw [toSumₗ_map, sumSpaceEmbed_sumLift_of_embed_eq T₀ T₁ L h₀ h₁]

/-- **Exact interpolation of exponent `θ`.** If `‖T₀ x‖ ≤ M₀ ‖x‖` and `‖T₁ x‖ ≤ M₁ ‖x‖`, then the
induced map of second mean spaces multiplies norms by at most `M₀ ^ (1 - θ) * M₁ ^ θ`. -/
theorem norm_map_le {M₀ M₁ : ℝ} (h₀ : ∀ x, ‖T₀ x‖ ≤ M₀ * ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ M₁ * ‖x‖)
    (u : C.MeanSpace θ p₀ p₁) :
    ‖map θ p₀ p₁ T₀ T₁ h u‖ ≤ M₀ ^ (1 - θ) * M₁ ^ θ * ‖u‖ := by
  -- If an endpoint vanishes, then so do the intersection and the second mean space.
  by_cases hi : Subsingleton C.inter
  · have := subsingleton_of_subsingleton_inter (C := C) (θ := θ) (p₀ := p₀) (p₁ := p₁)
    simp [Subsingleton.elim u 0]
  have hM₀ : 0 ≤ M₀ := (subsingleton_or_nonneg_of_norm_le h₀).resolve_left fun _ ↦
    hi C.interFst_injective.subsingleton
  have hM₁ : 0 ≤ M₁ := (subsingleton_or_nonneg_of_norm_le h₁).resolve_left fun _ ↦
    hi C.interSnd_injective.subsingleton
  exact norm_mk_sumLift_toSumₗ_le T₀ T₁ h hM₀ hM₁ h₀ h₁ u

/-- **Exact interpolation of exponent `θ`**, in terms of operator norms:
`‖T‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ`. -/
theorem opNorm_map_le_opNorm : ‖map θ p₀ p₁ T₀ T₁ h‖ ≤ ‖T₀‖ ^ (1 - θ) * ‖T₁‖ ^ θ :=
  ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (norm_map_le T₀ T₁ h T₀.le_opNorm T₁.le_opNorm)

/-- If `T₀` and `T₁` do not increase norms, neither does the induced map of second mean spaces. -/
theorem norm_map_le_of_norm_le (h₀ : ∀ x, ‖T₀ x‖ ≤ ‖x‖) (h₁ : ∀ x, ‖T₁ x‖ ≤ ‖x‖)
    (u : C.MeanSpace θ p₀ p₁) : ‖map θ p₀ p₁ T₀ T₁ h u‖ ≤ ‖u‖ := by
  simpa using norm_map_le T₀ T₁ h (M₀ := 1) (M₁ := 1) (fun x ↦ by simpa using h₀ x)
    (fun x ↦ by simpa using h₁ x) u

/-- The identity maps of the endpoints induce the identity of the second mean space. -/
theorem map_id
    (h : ∀ x : C.inter, C.fstToSum (ContinuousLinearMap.id 𝕜 X₀ (C.interFst x)) =
      C.sndToSum (ContinuousLinearMap.id 𝕜 X₁ (C.interSnd x))) :
    map θ p₀ p₁ (ContinuousLinearMap.id 𝕜 X₀) (ContinuousLinearMap.id 𝕜 X₁) h =
      ContinuousLinearMap.id 𝕜 (C.MeanSpace θ p₀ p₁) := by
  ext u
  refine C.sumSpaceEmbed_injective ?_
  simpa using sumSpaceEmbed_toSumₗ_map _ _ h LinearMap.id (by simp) (by simp) u

/-- The map induced by composites of maps of the endpoints is the composite of the induced maps. -/
theorem map_comp {Z₀ Z₁ U : Type*} [NormedAddCommGroup Z₀] [NormedSpace 𝕜 Z₀]
    [NormedAddCommGroup Z₁] [NormedSpace 𝕜 Z₁] [AddCommGroup U] [Module 𝕜 U] [TopologicalSpace U]
    [ContinuousAdd U] [T1Space U] [NormedSpace ℝ Z₀] [IsScalarTower ℝ 𝕜 Z₀] [NormedSpace ℝ Z₁]
    [IsScalarTower ℝ 𝕜 Z₁] {E : CompatibleCouple 𝕜 Z₀ Z₁ U} [CompleteSpace E.SumSpace]
    (S₀ : Y₀ →L[𝕜] Z₀) (S₁ : Y₁ →L[𝕜] Z₁)
    (hS : ∀ x : D.inter, E.fstToSum (S₀ (D.interFst x)) = E.sndToSum (S₁ (D.interSnd x)))
    (hST : ∀ x : C.inter,
      E.fstToSum (S₀.comp T₀ (C.interFst x)) = E.sndToSum (S₁.comp T₁ (C.interSnd x))) :
    map θ p₀ p₁ (S₀.comp T₀) (S₁.comp T₁) hST =
      (map θ p₀ p₁ S₀ S₁ hS).comp (map θ p₀ p₁ T₀ T₁ h) := by
  ext u
  obtain ⟨x₀, x₁, hx⟩ := C.exists_fstToSum_add_sndToSum_eq (toSumₗ u)
  simp only [ContinuousLinearMap.comp_apply, toSumₗ_map, ← hx, map_add]
  rw [C.sumLift_fstToSum (E.fstToSum.comp (S₀.comp T₀)) (E.sndToSum.comp (S₁.comp T₁)) hST,
    C.sumLift_sndToSum (E.fstToSum.comp (S₀.comp T₀)) (E.sndToSum.comp (S₁.comp T₁)) hST,
    C.sumLift_fstToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h,
    C.sumLift_sndToSum (D.fstToSum.comp T₀) (D.sndToSum.comp T₁) h]
  exact (congrArg₂ (· + ·) (D.sumLift_fstToSum (E.fstToSum.comp S₀) (E.sndToSum.comp S₁) hS (T₀ x₀))
    (D.sumLift_sndToSum (E.fstToSum.comp S₀) (E.sndToSum.comp S₁) hS (T₁ x₁))).symm

end Map

/-- The induced map commutes with the inclusions of the intersections: it sends the class of
`x ∈ X₀ ∩ X₁` to the class of the element `y ∈ Y₀ ∩ Y₁` with first coordinate `T₀ x`. -/
theorem map_ofInter [CompleteSpace X₀] [CompleteSpace X₁] [CompleteSpace Y₀] [CompleteSpace Y₁]
    {x : C.inter} {y : D.inter} (hy : D.interFst y = T₀ (C.interFst x)) :
    map θ p₀ p₁ T₀ T₁ h (ofInter θ p₀ p₁ x) = ofInter θ p₀ p₁ y := by
  ext
  rw [toSumₗ_map, toSumₗ_ofInter, toSumₗ_ofInter, hy]
  exact C.sumLift_fstToSum _ _ h _

end TauCeti.CompatibleCouple.MeanSpace
