/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Equilibrium
public import TauCeti.Probability.Distributions.Arcsine.Basic
import TauCeti.Analysis.Complex.Approximation.BernsteinWalsh
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.LogPotential
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.EquilibriumMap
import TauCeti.Probability.Distributions.Arcsine.Capacity

/-!
# The equilibrium measure of a segment

The arcsine law is the unique probability measure on `[0, 1]` of minimal logarithmic energy, `log 4`
(`TauCeti.Probability.Distributions.Arcsine.Capacity`). Equilibrium measures are carried along
similarities, so the image of the arcsine law under `t ↦ x + t (y - x)` is the unique equilibrium
measure of the segment from `x` to `y` in any real normed space, with energy `log 4 - log ‖y - x‖`
if `x ≠ y`.

In the complex plane, the equilibrium measure of `[-1, 1]` is therefore the arcsine law
`dx / (π √(1 - x²))`, that is, `π⁻¹ • Polynomial.Chebyshev.measureT`, with energy `log 2`. Its
logarithmic potential at any `z ∈ ℂ` is `log 2 - log ‖z + √(z - 1) √(z + 1)‖` with principal square
roots, which is `log 2` on `[-1, 1]`.

## Main results

* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_Icc_zero_one_iff`: the equilibrium measure
  of `[0, 1]` in the real line.
* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_segment_iff`: the equilibrium measure of a
  segment in a real normed space.
* `MeasureTheory.ProbabilityMeasure.IsEquilibriumMeasure.logarithmicEnergy_eq_of_segment`: its
  energy.
* `MeasureTheory.ProbabilityMeasure.isEquilibriumMeasure_ofReal_image_Icc_iff`: the equilibrium
  measure of `[-1, 1]` in the complex plane.
* `MeasureTheory.ProbabilityMeasure.IsEquilibriumMeasure.logPotential_eq_of_ofReal_image_Icc`: its
  logarithmic potential, and `IsEquilibriumMeasure.logPotential_eq_log_two` for the value on the
  segment.

## References

* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Proposition 4.6.1, pp. 175–177.
-/

public section

open MeasureTheory Set Real Filter
open Polynomial.Chebyshev (measureT)
open TauCeti.Probability
open scoped ENNReal NNReal

namespace MeasureTheory.ProbabilityMeasure

/-- The equilibrium measure of `[0, 1]` in the real line is the arcsine law, and there is no
other. -/
theorem isEquilibriumMeasure_Icc_zero_one_iff {μ : ProbabilityMeasure ℝ} :
    IsEquilibriumMeasure (Icc 0 1) μ ↔ (μ : Measure ℝ) = arcsineMeasure := by
  have hae (ν : ProbabilityMeasure ℝ) :
      (ν : Measure ℝ) (Icc 0 1)ᶜ = 0 ↔ ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc (0 : ℝ) 1 :=
    mem_ae_iff.symm
  constructor
  · intro h
    obtain ⟨hμ, hmin⟩ := isEquilibriumMeasure_iff.1 h
    let ω : ProbabilityMeasure ℝ := ⟨arcsineMeasure, inferInstance⟩
    have hω := ae_mem_Icc_arcsineMeasure
    rw [← μ.logarithmicEnergy_eq_log_four_iff ((hae μ).1 hμ)]
    refine le_antisymm ?_ (μ.log_four_le_logarithmicEnergy ((hae μ).1 hμ))
    exact (hmin ω ((hae ω).2 hω)).trans_eq ((ω.logarithmicEnergy_eq_log_four_iff hω).2 rfl)
  · intro h
    have hμ : ∀ᵐ x ∂(μ : Measure ℝ), x ∈ Icc (0 : ℝ) 1 :=
      h ▸ ae_mem_Icc_arcsineMeasure
    refine isEquilibriumMeasure_iff.2 ⟨(hae μ).2 hμ, fun ν hν => ?_⟩
    rw [(μ.logarithmicEnergy_eq_log_four_iff hμ).2 h]
    exact ν.log_four_le_logarithmicEnergy ((hae ν).1 hν)

section Segment

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {x y : E} {μ : ProbabilityMeasure E}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The parametrization of a segment multiplies distances by its length. -/
private theorem edist_add_smul_sub (x y : E) (s t : ℝ) :
    edist (x + s • (y - x)) (x + t • (y - x)) = ‖y - x‖₊ * edist s t := by
  rw [edist_add_left, eDist_nnDist, eDist_nnDist, nnDist_eq_nnNorm, nnDist_eq_nnNorm, ← sub_smul,
    nnNorm_smul, ENNReal.coe_mul, mul_comm]

private theorem measurableEmbedding_add_smul_sub (h : x ≠ y) :
    MeasurableEmbedding fun t : ℝ => x + t • (y - x) :=
  ((Homeomorph.addLeft x).isClosedEmbedding.comp
    (isClosedEmbedding_smul_left (sub_ne_zero.2 h.symm))).measurableEmbedding

/-- **The equilibrium measure of a segment.** In a real normed space, the image of the arcsine law
on `[0, 1]` under `t ↦ x + t (y - x)` is an equilibrium measure of the segment from `x` to `y`, and
it is the only one. For `x = y` it is the point mass at `x`, of infinite energy. -/
theorem isEquilibriumMeasure_segment_iff :
    IsEquilibriumMeasure (segment ℝ x y) μ ↔
      (μ : Measure E) = arcsineMeasure.map fun t : ℝ => x + t • (y - x) := by
  rcases eq_or_ne x y with rfl | h
  · simp only [segment_same, sub_self, smul_zero, add_zero, Measure.map_const, measure_univ,
      one_smul]
    exact isEquilibriumMeasure_singleton_iff
  rw [segment_eq_image', isEquilibriumMeasure_image_iff (measurableEmbedding_add_smul_sub h)
    (nnNorm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)) (edist_add_smul_sub x y)]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    rw [toMeasure_map, isEquilibriumMeasure_Icc_zero_one_iff.1 hω]
  · intro hμ
    exact ⟨⟨arcsineMeasure, inferInstance⟩, isEquilibriumMeasure_Icc_zero_one_iff.2 rfl,
      Subtype.ext hμ.symm⟩

/-- **The minimal logarithmic energy of a segment** of length `‖y - x‖ > 0` is
`log 4 - log ‖y - x‖`. -/
theorem IsEquilibriumMeasure.logarithmicEnergy_eq_of_segment (h : x ≠ y)
    (hμ : IsEquilibriumMeasure (segment ℝ x y) μ) :
    μ.logarithmicEnergy = ((Real.log 4 - Real.log ‖y - x‖ : ℝ) : EReal) := by
  let ω : ProbabilityMeasure ℝ := ⟨arcsineMeasure, inferInstance⟩
  obtain rfl : ω.map (fun t : ℝ => x + t • (y - x)) = μ :=
    Subtype.ext (isEquilibriumMeasure_segment_iff.1 hμ).symm
  rw [ω.logarithmicEnergy_map_of_edist_eq (measurableEmbedding_add_smul_sub h)
    (nnNorm_ne_zero_iff.2 (sub_ne_zero.2 h.symm)) (edist_add_smul_sub x y),
    (ω.logarithmicEnergy_eq_log_four_iff ae_mem_Icc_arcsineMeasure).2 rfl,
    coe_nnNorm, EReal.coe_sub]

end Segment

section Plane

variable {μ : ProbabilityMeasure ℂ}

private theorem ofReal_image_Icc_eq_segment :
    ((↑) : ℝ → ℂ) '' Icc (-1) 1 = segment ℝ (-1) 1 := by
  rw [← segment_eq_Icc (by norm_num)]
  have h : ⇑Complex.ofRealCLM.toLinearMap.toAffineMap = ((↑) : ℝ → ℂ) :=
    funext Complex.ofRealCLM_apply
  simpa only [h, Complex.ofReal_neg, Complex.ofReal_one] using
    image_segment ℝ Complex.ofRealCLM.toLinearMap.toAffineMap (-1) 1

/-- **The equilibrium measure of `[-1, 1]` in the complex plane** is the arcsine law
`dx / (π √(1 - x²))`, and there is no other. -/
theorem isEquilibriumMeasure_ofReal_image_Icc_iff :
    IsEquilibriumMeasure (((↑) : ℝ → ℂ) '' Icc (-1) 1) μ ↔
      (μ : Measure ℂ) = (ENNReal.ofReal π)⁻¹ • measureT.map ((↑) : ℝ → ℂ) := by
  rw [ofReal_image_Icc_eq_segment, isEquilibriumMeasure_segment_iff,
    Polynomial.Chebyshev.inv_pi_smul_map_ofReal_measureT]

/-- **The logarithmic potential of the arcsine law** on `[-1, 1]` at every point of the complex
plane is `log 2 - log ‖z + √(z - 1) √(z + 1)‖`. -/
theorem IsEquilibriumMeasure.logPotential_eq_of_ofReal_image_Icc
    (hμ : IsEquilibriumMeasure (((↑) : ℝ → ℂ) '' Icc (-1) 1) μ) (z : ℂ) :
    μ.logPotential z = ((Real.log 2 -
      Real.log ‖z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)‖ : ℝ) : EReal) := by
  have hμ' := isEquilibriumMeasure_ofReal_image_Icc_iff.1 hμ
  have hemb : MeasurableEmbedding ((↑) : ℝ → ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
  have hne : ∀ᵐ w ∂(μ : Measure ℂ), dist z w ≠ 0 := by
    have : NullSingletonClass (μ : Measure ℂ) := by
      refine μ.nullSingletonClass_of_logarithmicEnergy_ne_top ?_
      rw [ofReal_image_Icc_eq_segment] at hμ
      rw [hμ.logarithmicEnergy_eq_of_segment (by norm_num [neg_eq_iff_add_eq_zero])]
      exact EReal.coe_ne_top _
    filter_upwards [Measure.ae_ne (μ : Measure ℂ) z] with w hw using dist_ne_zero.2 hw.symm
  rw [μ.logPotential_eq_integral z ?_ hne, integral_neg, hμ', integral_smul_measure,
    hemb.integral_map]
  · simp only [Complex.dist_eq]
    rw [Polynomial.Chebyshev.integral_log_norm_sub_measureT, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal pi_pos.le, smul_eq_mul, inv_mul_cancel_left₀ pi_ne_zero, neg_sub]
  · rw [hμ']
    refine Integrable.smul_measure (hemb.integrable_map_iff.2 ?_) (by simpa using pi_pos)
    simpa only [Function.comp_def, Complex.dist_eq] using
      Polynomial.Chebyshev.integrable_log_norm_sub_measureT z

/-- The logarithmic potential of the arcsine law is the constant `log 2` on `[-1, 1]`. -/
theorem IsEquilibriumMeasure.logPotential_eq_log_two
    (hμ : IsEquilibriumMeasure (((↑) : ℝ → ℂ) '' Icc (-1) 1) μ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    μ.logPotential x = Real.log 2 := by
  rw [hμ.logPotential_eq_of_ofReal_image_Icc,
    Complex.norm_add_sqrt_mul_sqrt_eq_one_iff.2 ⟨x, hx, rfl⟩, Real.log_one, sub_zero]

end Plane

end MeasureTheory.ProbabilityMeasure
