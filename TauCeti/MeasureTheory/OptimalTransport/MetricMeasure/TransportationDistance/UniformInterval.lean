/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.TransportationDistance
public import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Affine

/-!
# Sturm distance from the uniform unit interval to a point

The standard uniform probability on the real unit interval has Sturm transportation distance
`(1 / 12) ^ (1 / 2)` from the one-point probability space. Gluing the point at the midpoint gives
the upper bound. For the lower bound, a cross-distance function bounds the distance between
two points reflected about the midpoint by the sum of their cross distances to the singleton.
Reflection invariance of the uniform law and the L² triangle inequality then give the centered
L² norm as a lower bound for every coupling. This is the unit-interval check in §14.4 of the
optimal transport roadmap.
-/

public section

open MeasureTheory Measure ProbabilityTheory TauCeti.Probability
open scoped ENNReal NNReal

namespace TauCeti

/-- In a plan against a singleton, each cross-distance is a function of its first coordinate.
The first marginal therefore determines its full cost. -/
private theorem singleton_plan_cost {μ : Measure ℝ} {ν : Measure Unit} {π : Measure (ℝ × Unit)}
    {f : ℝ → Unit → ℝ≥0∞} (hf : IsMetricCoupling f) (hπ : IsCoupling π μ ν) (p : ℝ≥0∞) :
    eLpNorm (fun z : ℝ × Unit ↦ f z.1 z.2) p π = eLpNorm (fun x ↦ f x ()) p μ := by
  have hcont : Continuous fun x : ℝ ↦ f x () :=
    hf.continuous.comp (continuous_id.prodMk continuous_const)
  exact eLpNorm_comp_measurePreserving hcont.aestronglyMeasurable hπ.measurePreserving_fst

private theorem twice_edist_midpoint (x : ℝ) :
    2 * edist (1 / 2 : ℝ) x = edist x (1 - x) := by
  rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq]
  have hr : x - (1 - x) = (-2) * (1 / 2 - x) := by ring
  rw [hr, abs_mul]
  norm_num [ENNReal.ofReal_mul]

private theorem preserves_reflection :
    MeasurePreserving (fun x : ℝ ↦ 1 - x) (uniformMeasure 0 1) (uniformMeasure 0 1) := by
  refine ⟨by fun_prop, ?_⟩
  simpa only [neg_one_mul, ← sub_eq_add_neg, sub_self, sub_zero] using
    uniformMeasure_map_affine_neg 0 1 1 (s := -1) (by norm_num)

private theorem centered_le (f : ℝ → Unit → ℝ≥0∞) (hf : IsMetricCoupling f) :
    eLpNorm (fun x : ℝ ↦ edist (1 / 2 : ℝ) x) 2 (uniformMeasure 0 1) ≤
      eLpNorm (fun x ↦ f x ()) 2 (uniformMeasure 0 1) := by
  let μ := uniformMeasure 0 1
  let g : ℝ → ℝ≥0∞ := fun x ↦ f x ()
  let R : ℝ → ℝ := fun x ↦ 1 - x
  let d : ℝ → ℝ≥0∞ := fun x ↦ edist (1 / 2 : ℝ) x
  have hg : AEStronglyMeasurable g μ := (hf.continuous.comp
    (continuous_id.prodMk continuous_const)).aestronglyMeasurable
  have hd : AEStronglyMeasurable d μ := (continuous_const.edist continuous_id).aestronglyMeasurable
  have hR : eLpNorm (g ∘ R) 2 μ = eLpNorm g 2 μ :=
    eLpNorm_comp_measurePreserving hg preserves_reflection
  change eLpNorm d 2 μ ≤ eLpNorm g 2 μ
  apply (ENNReal.mul_le_mul_iff_right (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)).mp
  calc
    2 * eLpNorm d 2 μ = eLpNorm (fun x ↦ 2 * d x) 2 μ :=
      (eLpNorm_const_mul_ennreal hd).symm
    _ ≤ eLpNorm (g + g ∘ R) 2 μ := by
      apply eLpNorm_mono_eNorm (hd.aemeasurable.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable
      intro x
      simp only [eNorm_eq_self, Pi.add_apply, Function.comp_apply, d, g, R]
      rw [twice_edist_midpoint]
      exact hf.edist_left_le x (1 - x) ()
    _ ≤ eLpNorm g 2 μ + eLpNorm (g ∘ R) 2 μ := eLpNorm_add_le (by norm_num)
    _ = 2 * eLpNorm g 2 μ := by rw [hR, two_mul]

/-- The squared centered extended L² norm of the unit uniform probability is one twelfth. -/
private theorem centered_norm_sq :
    eLpNorm (fun x : ℝ ↦ edist (1 / 2 : ℝ) x) 2 (uniformMeasure 0 1) ^ 2 = 1 / 12 := by
  have hv : variance id (uniformMeasure 0 1) = 1 / 12 := by
    norm_num [variance_id_uniformMeasure (show (0 : ℝ) ≤ 1 by norm_num)]
  have hlp : MemLp id 2 (uniformMeasure 0 1) :=
    memLp_two_of_variance_ne_zero aestronglyMeasurable_id (by rw [hv]; norm_num)
  have he : evariance id (uniformMeasure 0 1) = 1 / 12 := by
    rw [← ofReal_variance hlp, hv, ENNReal.ofReal_div_of_pos (by norm_num)]
    norm_num
  have hmean : ∫ x, x ∂uniformMeasure 0 1 = 1 / 2 := by
    norm_num [integral_id_uniformMeasure (show (0 : ℝ) < 1 by norm_num)]
  have hnorm := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0))
    (μ := uniformMeasure 0 1) (f := fun x : ℝ ↦ edist (1 / 2 : ℝ) x) (by norm_num)
    (continuous_const.edist continuous_id).aestronglyMeasurable
  norm_num only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two, eNorm_eq_self] at hnorm
  rw [hnorm, ← he]
  simp only [evariance, id_eq, hmean]
  apply lintegral_congr
  intro x
  rw [edist_comm, eDist_eq_eNorm_sub]

/-- The Sturm transportation distance from the unit uniform probability to the one-point
probability is the square root of one twelfth. -/
theorem sturmEDist_uniformMeasure_zero_one_dirac_unit :
    sturmEDist 2 (uniformMeasure 0 1) (dirac ()) = (1 / 12 : ℝ≥0∞) ^ (1 / 2 : ℝ) := by
  have heq : sturmEDist 2 (uniformMeasure 0 1) (dirac ()) =
      eLpNorm (fun x : ℝ ↦ edist (1 / 2 : ℝ) x) 2 (uniformMeasure 0 1) := by
    apply le_antisymm
    · have hπ := isCoupling_prod (uniformMeasure 0 1) (dirac ())
      have hf := isMetricCoupling_edist_add_edist (1 / 2 : ℝ) ()
      exact (sturmEDist_le hf hπ 2).trans_eq (by simpa using singleton_plan_cost hf hπ 2)
    · apply le_sturmEDist
      intro f hf π hπ
      rw [singleton_plan_cost hf hπ]
      exact centered_le f hf
  rw [heq, ← centered_norm_sq, ← ENNReal.rpow_natCast_mul]
  norm_num

end TauCeti
