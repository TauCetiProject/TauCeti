/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Analysis.Normed.Interpolation.PiLp
import TauCeti.MeasureTheory.Function.Lp.IntermediateExponent
import TauCeti.MeasureTheory.Function.Lp.PiLp

/-!
# The second mean and finite sums

For a compatible Banach couple `(X₀, X₁)`, a finite index set `ι`, `0 < θ < 1`,
`1 ≤ p₀, p₁ ≤ ∞`, and
`1 / p = (1 - θ) / p₀ + θ / p₁`, the coordinate map from the second mean space of
`(ℓ^{p₀}(ι; X₀), ℓ^{p₁}(ι; X₁))` to the `ℓᵖ` sum of the fibre second mean spaces is contractive.
This is the lower norm inequality in the finite-sum form of real interpolation of Bochner
spaces. Both endpoint exponents may be infinite.

A mean representation projects to one for each coordinate. Its two endpoint norms commute
with the corresponding finite sums. The product formula for the second mean and Hölder's
inequality then control the joint `ℓᵖ` norm, with constant one.

## References

* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, §2.2 and Appendix C.3.
-/

public noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace TauCeti.CompatibleCouple

variable {𝕜 X₀ X₁ V ι : Type*} [NormedField 𝕜]
  [NormedAddCommGroup X₀] [NormedSpace 𝕜 X₀]
  [NormedAddCommGroup X₁] [NormedSpace 𝕜 X₁]
  [AddCommGroup V] [Module 𝕜 V] [TopologicalSpace V]
  [Fintype ι]
  {C : CompatibleCouple 𝕜 X₀ X₁ V} {p₀ p₁ : ℝ≥0∞}
  [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)]

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The first weighted norm of a finite-sum representation is the `ℓ^{p₀}` norm of the first
weighted norms of its coordinates. -/
theorem eLpNorm_meanENormFst_piLpInterProj {u : ℝ → (C.piLp ι p₀ p₁).inter}
    (hu : AEStronglyMeasurable u multHaar) (θ : ℝ) :
    eLpNorm (fun i ↦ C.meanENormFst θ p₀ (fun t ↦ C.piLpInterProj p₀ p₁ i (u t)))
      p₀ Measure.count = (C.piLp ι p₀ p₁).meanENormFst θ p₀ u := by
  simp only [meanENormFst_def, interFst_apply, coe_piLpInterProj_fst]
  simpa only [interFst_apply, id_eq] using eLpNorm_count_eLpNorm_mul_norm_eval_piLp
    ((C.piLp ι p₀ p₁).interFst.continuous.comp_aestronglyMeasurable hu)
    (measurable_id.pow_const _).aestronglyMeasurable

/-- The second weighted norm of a finite-sum representation is the `ℓ^{p₁}` norm of the second
weighted norms of its coordinates. -/
theorem eLpNorm_meanENormSnd_piLpInterProj {u : ℝ → (C.piLp ι p₀ p₁).inter}
    (hu : AEStronglyMeasurable u multHaar) (θ : ℝ) :
    eLpNorm (fun i ↦ C.meanENormSnd θ p₁ (fun t ↦ C.piLpInterProj p₀ p₁ i (u t)))
      p₁ Measure.count = (C.piLp ι p₀ p₁).meanENormSnd θ p₁ u := by
  simp only [meanENormSnd_def, interSnd_apply, coe_piLpInterProj_snd]
  simpa only [interSnd_apply, id_eq] using eLpNorm_count_eLpNorm_mul_norm_eval_piLp
    ((C.piLp ι p₀ p₁).interSnd.continuous.comp_aestronglyMeasurable hu)
    (measurable_id.pow_const _).aestronglyMeasurable

variable [NormedAlgebra ℝ 𝕜] [NormedSpace ℝ X₀] [IsScalarTower ℝ 𝕜 X₀]
  [NormedSpace ℝ X₁] [IsScalarTower ℝ 𝕜 X₁] [ContinuousAdd V] [T1Space V]
  [CompleteSpace X₀] [CompleteSpace X₁]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Projecting a mean representation of a finite-sum element gives a mean representation of
each coordinate. -/
theorem IsMeanRepresentation.piLpInterProj {u : ℝ → (C.piLp ι p₀ p₁).inter}
    {x : (C.piLp ι p₀ p₁).SumSpace} (hu : (C.piLp ι p₀ p₁).IsMeanRepresentation u x)
    (i : ι) : C.IsMeanRepresentation (fun t ↦ C.piLpInterProj p₀ p₁ i (u t))
      (C.sumProj p₀ p₁ i x) := by
  have heq : (fun t ↦ C.fstToSum (C.interFst (C.piLpInterProj p₀ p₁ i (u t)))) =
      fun t ↦ C.sumProj p₀ p₁ i ((C.piLp ι p₀ p₁).fstToSum
        ((C.piLp ι p₀ p₁).interFst (u t))) := by
    simp only [sumProj_fstToSum, interFst_apply, coe_piLpInterProj_fst]
  refine isMeanRepresentation_iff.mpr
    ⟨(C.piLpInterProj p₀ p₁ i).continuous.comp_aestronglyMeasurable hu.aestronglyMeasurable,
      ?_, ?_⟩
  · rw [heq]
    exact ((C.sumProj p₀ p₁ i).restrictScalars ℝ).integrable_comp hu.integrable
  · rw [heq]
    exact (((C.sumProj p₀ p₁ i).restrictScalars ℝ).integral_comp_comm hu.integrable).trans
      (congrArg (C.sumProj p₀ p₁ i) hu.integral_eq)

/-- The coordinate map from the second mean space of a finite sum couple to the `ℓᵖ` sum of
the fibre second mean spaces is contractive, with the interpolated exponent `p`.
Both endpoint exponents may be infinite. -/
theorem eLpNorm_secondMean_sumProj_le {θ : ℝ} (hθ : θ ∈ Ioo 0 1) {p : ℝ≥0∞}
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    (x : (C.piLp ι p₀ p₁).SumSpace) :
    eLpNorm (fun i ↦ C.secondMean θ p₀ p₁ (C.sumProj p₀ p₁ i x)) p Measure.count ≤
      (C.piLp ι p₀ p₁).secondMean θ p₀ p₁ x := by
  have hp₀ : p₀ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₀)).ne'
  have hp₁ : p₁ ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p₁)).ne'
  rw [secondMean_eq_iInf_mul (C := C.piLp ι p₀ p₁) hθ hp₀ hp₁]
  refine le_iInf₂ fun u hu ↦ ?_
  have h := eLpNorm_le_eLpNorm_rpow_mul_eLpNorm_rpow_of_ae_le (Ioo_subset_Icc_self hθ) hp
    (μ := Measure.count)
    (g := fun i ↦ C.secondMean θ p₀ p₁ (C.sumProj p₀ p₁ i x))
    (g₀ := fun i ↦ C.meanENormFst θ p₀ (fun t ↦ C.piLpInterProj p₀ p₁ i (u t)))
    (g₁ := fun i ↦ C.meanENormSnd θ p₁ (fun t ↦ C.piLpInterProj p₀ p₁ i (u t)))
    .of_discrete .of_discrete .of_discrete (.of_forall fun i ↦ by
      simpa only [eNorm_eq_self] using secondMean_le_rpow_mul_rpow hθ hp₀ hp₁
        (hu.piLpInterProj i))
  simpa only [eLpNorm_meanENormFst_piLpInterProj hu.aestronglyMeasurable θ,
    eLpNorm_meanENormSnd_piLpInterProj hu.aestronglyMeasurable θ] using h

end TauCeti.CompatibleCouple
