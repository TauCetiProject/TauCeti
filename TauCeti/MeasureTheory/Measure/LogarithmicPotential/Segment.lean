/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Equilibrium.Basic
public import TauCeti.Probability.Distributions.Arcsine.Basic
import TauCeti.Analysis.Complex.Approximation.BernsteinWalsh
import TauCeti.Analysis.Complex.OpenSegment
import TauCeti.Analysis.Normed.Affine.AddTorsor.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.Basic
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Arcsine.LogPotential
import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Equilibrium.Map
import TauCeti.Probability.Distributions.Arcsine.Capacity
import TauCeti.Topology.Algebra.Module.FiniteDimension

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
* `isEquilibriumMeasure_ofReal_image_Icc_neg_one_one_iff`: the equilibrium measure of
  `[-1, 1]` in the complex plane.
* `IsEquilibriumMeasure.logarithmicEnergy_eq_log_two_of_ofReal_image_Icc_neg_one_one`:
  its energy.
* `IsEquilibriumMeasure.logPotential_eq_of_ofReal_image_Icc_neg_one_one`:
  its potential, with the value on the segment given by
  `IsEquilibriumMeasure.logPotential_eq_log_two_of_ofReal_image_Icc_neg_one_one`.

## References

* S. V. Borodachov, D. P. Hardin and E. B. Saff, *Discrete Energy on Rectifiable Sets*, Springer,
  2019, Proposition 4.6.1, pp. 175–177.
-/

public section

open MeasureTheory Set Real Filter
open Polynomial.Chebyshev (measureT measureT_eq_smul_map_arcsineMeasure)
open AffineMap
open TauCeti (edist_lineMap_lineMap)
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

/-- **The equilibrium measure of a segment.** In a real normed space, the image of the arcsine law
on `[0, 1]` under `t ↦ x + t (y - x)` is an equilibrium measure of the segment from `x` to `y`, and
it is the only one. For `x = y` it is the point mass at `x`, of infinite energy. -/
theorem isEquilibriumMeasure_segment_iff :
    IsEquilibriumMeasure (segment ℝ x y) μ ↔
      (μ : Measure E) = arcsineMeasure.map (lineMap x y : ℝ → E) := by
  rcases eq_or_ne x y with rfl | h
  · rw [show (lineMap x x : ℝ → E) = fun _ => x from funext (lineMap_same_apply x)]
    simp [Measure.map_const]
  rw [segment_eq_image_lineMap, isEquilibriumMeasure_image_iff
    (f := (lineMap x y : ℝ → E))
    (ContinuousAffineMap.isClosedEmbedding_of_injective (f := ContinuousAffineMap.lineMap x y)
      (lineMap_injective ℝ h)).measurableEmbedding
    (by simpa using h) (edist_lineMap_lineMap x y)]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    rw [toMeasure_map, isEquilibriumMeasure_Icc_zero_one_iff.1 hω]
  · intro hμ
    exact ⟨⟨arcsineMeasure, inferInstance⟩, isEquilibriumMeasure_Icc_zero_one_iff.2 rfl,
      toMeasure_injective ((toMeasure_map _).trans hμ.symm)⟩

end Segment

section Energy

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] {x y : E} {μ : ProbabilityMeasure E}

private theorem eq_zero_of_norm_eq_zero_of_ae_mem_segment {ν : Measure E} [NeZero ν]
    (hν : ν (segment ℝ x y)ᶜ = 0) : ∀ v : E, ‖v‖ = 0 → v = 0 := by
  -- A Borel set of full mass inside the segment contains the whole zero-distance
  -- class of each of its points. Such a class must be a singleton.
  obtain ⟨S, hS, hm, hzero⟩ := exists_measurable_superset_of_null hν
  obtain ⟨p, hp⟩ := (measure_eq_zero_iff_ae_notMem.1 hzero).exists
  have hmem (q : E) (hq : dist p q = 0) : q ∈ segment ℝ x y :=
    not_not.mp fun hc => hp (((Metric.inseparable_iff.2 hq).mem_measurableSet_iff hm).2 (hS hc))
  intro v hv
  rcases eq_or_ne x y with rfl | h
  · have hp' := hmem p (dist_self p)
    have hv' := hmem (v + p) (by rw [dist_comm, dist_add_self_left, hv])
    simp only [segment_same, mem_singleton_iff] at hp' hv'
    exact add_eq_right.mp (hv'.trans hp'.symm)
  obtain ⟨t, -, rfl⟩ := segment_eq_image_lineMap ℝ x y ▸ hmem p (dist_self p)
  have hd : dist x y ≠ 0 := by
    intro he
    have hout := hmem (lineMap x y (2 : ℝ)) (by rw [dist_lineMap_lineMap, he, mul_zero])
    rw [segment_eq_image_lineMap] at hout
    obtain ⟨u, hu, heq⟩ := hout
    have : (2 : ℝ) ≤ 1 := (lineMap_injective ℝ h heq) ▸ hu.2
    norm_num at this
  have hv' := hmem (v + lineMap x y t) (by rw [dist_comm, dist_add_self_left, hv])
  rw [segment_eq_image_lineMap] at hv'
  obtain ⟨u, -, hu⟩ := hv'
  have he := dist_lineMap_lineMap x y u t
  rw [hu, dist_add_self_left, hv, eq_comm, mul_eq_zero] at he
  rw [dist_eq_zero.1 (he.resolve_right hd)] at hu
  exact add_eq_right.mp hu.symm

/-- **The minimal logarithmic energy of a segment** of length `‖y - x‖ > 0` is
`log 4 - log ‖y - x‖`. -/
theorem IsEquilibriumMeasure.logarithmicEnergy_eq_of_segment (h : x ≠ y)
    (hμ : IsEquilibriumMeasure (segment ℝ x y) μ) :
    μ.logarithmicEnergy = ((Real.log 4 - Real.log ‖y - x‖ : ℝ) : EReal) := by
  let : NormedAddCommGroup E := .ofSeparation
    (eq_zero_of_norm_eq_zero_of_ae_mem_segment (isEquilibriumMeasure_iff.1 hμ).1)
  let ω : ProbabilityMeasure ℝ := ⟨arcsineMeasure, inferInstance⟩
  have hmap : ω.map (lineMap x y : ℝ → E) = μ :=
    toMeasure_injective ((toMeasure_map _).trans (isEquilibriumMeasure_segment_iff.1 hμ).symm)
  rw [← hmap, ω.logarithmicEnergy_map_of_edist_eq
    (f := (lineMap x y : ℝ → E))
    (ContinuousAffineMap.isClosedEmbedding_of_injective (f := ContinuousAffineMap.lineMap x y)
      (lineMap_injective ℝ h)).measurableEmbedding
    (by simpa using h) (edist_lineMap_lineMap x y),
    (ω.logarithmicEnergy_eq_log_four_iff ae_mem_Icc_arcsineMeasure).2 rfl,
    ← dist_nnDist, dist_comm x y, dist_eq_norm, EReal.coe_sub]

end Energy

section Plane

variable {μ : ProbabilityMeasure ℂ}

/-- Chebyshev's measure divided by its total mass `π`, carried to the complex plane, is the image of
the arcsine law on `[0, 1]` under the parametrization `t ↦ -1 + t (1 - (-1))` of the segment
`[-1, 1]`. -/
private theorem inv_pi_smul_map_ofReal_measureT :
    (ENNReal.ofReal π)⁻¹ • measureT.map ((↑) : ℝ → ℂ) =
      arcsineMeasure.map (lineMap (-1 : ℂ) 1 : ℝ → ℂ) := by
  rw [measureT_eq_smul_map_arcsineMeasure, Measure.map_smul, smul_smul,
    ENNReal.inv_mul_cancel (by simpa using pi_pos) ENNReal.ofReal_ne_top, one_smul,
    Measure.map_map Complex.measurable_ofReal (by fun_prop)]
  · congr 1
    ext t
    rw [Function.comp_apply, lineMap_apply_module', Complex.real_smul]
    push_cast
    ring
  · exact Complex.measurable_ofReal.aemeasurable

/-- **The equilibrium measure of `[-1, 1]` in the complex plane** is the arcsine law
`dx / (π √(1 - x²))`, and there is no other. -/
theorem isEquilibriumMeasure_ofReal_image_Icc_neg_one_one_iff :
    IsEquilibriumMeasure (((↑) : ℝ → ℂ) '' Icc (-1) 1) μ ↔
      (μ : Measure ℂ) = (ENNReal.ofReal π)⁻¹ • measureT.map ((↑) : ℝ → ℂ) := by
  rw [Complex.ofReal_image_Icc_eq_segment (by norm_num), Complex.ofReal_neg, Complex.ofReal_one,
    isEquilibriumMeasure_segment_iff, inv_pi_smul_map_ofReal_measureT]

/-- The minimal logarithmic energy of `[-1, 1]` in the complex plane is `log 2`. -/
theorem IsEquilibriumMeasure.logarithmicEnergy_eq_log_two_of_ofReal_image_Icc_neg_one_one
    (hμ : IsEquilibriumMeasure (((↑) : ℝ → ℂ) '' Icc (-1) 1) μ) :
    μ.logarithmicEnergy = Real.log 2 := by
  rw [Complex.ofReal_image_Icc_eq_segment (by norm_num), Complex.ofReal_neg,
    Complex.ofReal_one] at hμ
  rw [hμ.logarithmicEnergy_eq_of_segment (by norm_num [neg_eq_iff_add_eq_zero]),
    sub_neg_eq_add, one_add_one_eq_two, Complex.norm_two, ← Real.log_div (by norm_num) two_ne_zero]
  norm_num

/-- **The logarithmic potential of the arcsine law** on `[-1, 1]` at every point of the complex
plane is `log 2 - log ‖z + √(z - 1) √(z + 1)‖`. -/
theorem IsEquilibriumMeasure.logPotential_eq_of_ofReal_image_Icc_neg_one_one
    (hμ : IsEquilibriumMeasure (((↑) : ℝ → ℂ) '' Icc (-1) 1) μ) (z : ℂ) :
    μ.logPotential z = ((Real.log 2 -
      Real.log ‖z + Complex.sqrt (z - 1) * Complex.sqrt (z + 1)‖ : ℝ) : EReal) := by
  have hμ' := isEquilibriumMeasure_ofReal_image_Icc_neg_one_one_iff.1 hμ
  have hemb : MeasurableEmbedding ((↑) : ℝ → ℂ) :=
    Complex.isometry_ofReal.isClosedEmbedding.measurableEmbedding
  have hne : ∀ᵐ w ∂(μ : Measure ℂ), dist z w ≠ 0 := by
    have : NullSingletonClass (μ : Measure ℂ) := by
      refine μ.nullSingletonClass_of_logarithmicEnergy_ne_top ?_
      rw [hμ.logarithmicEnergy_eq_log_two_of_ofReal_image_Icc_neg_one_one]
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
theorem IsEquilibriumMeasure.logPotential_eq_log_two_of_ofReal_image_Icc_neg_one_one
    (hμ : IsEquilibriumMeasure (((↑) : ℝ → ℂ) '' Icc (-1) 1) μ) {x : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) :
    μ.logPotential x = Real.log 2 := by
  rw [hμ.logPotential_eq_of_ofReal_image_Icc_neg_one_one,
    Complex.norm_add_sqrt_mul_sqrt_eq_one_iff.2 ⟨x, hx, rfl⟩, Real.log_one, sub_zero]

end Plane

end MeasureTheory.ProbabilityMeasure
