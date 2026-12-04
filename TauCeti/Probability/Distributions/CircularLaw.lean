/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Isometry
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import TauCeti.Analysis.Complex.Circle.Basic
public import TauCeti.MeasureTheory.Integral.NormRpow
public import TauCeti.MeasureTheory.Measure.LogarithmicPotential.Basic
public import TauCeti.Probability.Distributions.Uniform.Ball.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Probability.Distributions.Uniform.Ball.LogarithmicPotential

/-!
# The circular law

The circular law is the uniform probability measure on the open unit disc of `ℂ`, with density
`π⁻¹ 1_{|z| < 1}` with respect to the area measure. It is the uniform ball law
`TauCeti.Probability.uniformBallMeasure` of the plane `ℂ`, of center `0` and radius `1`.

## Main definitions

* `TauCeti.Probability.circularLaw`: the uniform probability measure on the unit disc,
  `uniformBallMeasure 0 1`.

## Main results

* `TauCeti.Probability.circularLaw_eq_smul_restrict`: the law is `π⁻¹` times the area measure
  restricted to the disc.
* `TauCeti.Probability.isProbabilityMeasure_circularLaw`: total mass one.
* `TauCeti.Probability.ae_mem_ball_circularLaw`: the law is carried by the open unit disc.
* `TauCeti.Probability.integrable_posLog_norm_circularLaw`: `log⁺ ‖w‖` is integrable.
* `TauCeti.Probability.map_rotation_circularLaw`: invariance under rotations.
* `TauCeti.Probability.integral_norm_pow_circularLaw`: `∫ ‖z‖ ^ n = 2 / (n + 2)`.
* `TauCeti.Probability.integral_pow_circularLaw`: `∫ z ^ k = 0` for `k ≠ 0`.
* `TauCeti.Probability.integral_pow_mul_conj_pow_circularLaw`: `∫ z ^ p * conj z ^ q = 0` for
  `p ≠ q`, and `1 / (p + 1)` for `p = q`.
* `TauCeti.Probability.logarithmicPotential_circularLaw_of_norm_lt_one` and
  `TauCeti.Probability.logarithmicPotential_circularLaw_of_one_le_norm`: the logarithmic potential
  `∫ log ‖z - w‖` is `(‖z‖ ^ 2 - 1) / 2` on the open unit disc and `log ‖z‖` off it.
* `TauCeti.Probability.laplacian_logarithmicPotential_circularLaw` and
  `TauCeti.Probability.harmonicAt_logarithmicPotential_circularLaw`: on the open unit disc the
  Laplacian of the potential is `2`, that is `2π` times the density `π⁻¹` of the law, and off the
  closed unit disc the potential is harmonic.

## References

* C. Bordenave, D. Chafaï, *Around the circular law*, Probab. Surveys 9 (2012), §4.1, (4.2), for
  the logarithmic potential, defined there with the opposite sign.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped ComplexConjugate ENNReal

namespace TauCeti.Probability

/-- The circular law: the uniform probability measure on the open unit disc of `ℂ`. -/
def circularLaw : Measure ℂ := uniformBallMeasure 0 1

theorem circularLaw_def : circularLaw = uniformBallMeasure (0 : ℂ) 1 := (rfl)

/-- The circular law is `π⁻¹` times the area measure restricted to the unit disc. -/
theorem circularLaw_eq_smul_restrict :
    circularLaw = ENNReal.ofReal Real.pi⁻¹ • volume.restrict (ball (0 : ℂ) 1) := by
  have hvol : volume (ball (0 : ℂ) 1) = ENNReal.ofReal Real.pi := by
    simp [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  rw [circularLaw_def, uniformBallMeasure_of_ne_zero one_ne_zero, ProbabilityTheory.cond, hvol,
    ENNReal.ofReal_inv_of_pos Real.pi_pos]

/-- The circular law is a probability measure. -/
instance isProbabilityMeasure_circularLaw : IsProbabilityMeasure circularLaw :=
  isProbabilityMeasure_uniformBallMeasure zero_le_one

/-- The circular law is carried by the open unit disc. -/
theorem ae_mem_ball_circularLaw : ∀ᵐ z ∂circularLaw, z ∈ ball (0 : ℂ) 1 :=
  ae_mem_ball_uniformBallMeasure one_pos

/-- The positive part of `log ‖w‖` vanishes almost everywhere for the circular law, so it is
integrable. This is the growth condition at infinity in the potential continuity theorem. -/
theorem integrable_posLog_norm_circularLaw :
    Integrable (fun w : ℂ ↦ Real.posLog ‖w‖) circularLaw := by
  refine (integrable_zero ℂ ℝ circularLaw).congr (ae_mem_ball_circularLaw.mono fun w hw ↦ ?_)
  rw [mem_ball_zero_iff] at hw
  exact ((Real.posLog_eq_zero_iff _).2 (by rw [abs_norm]; exact hw.le)).symm

/-- The circular law is invariant under rotations of the plane. -/
theorem map_rotation_circularLaw (u : Circle) :
    circularLaw.map (fun z : ℂ ↦ (u : ℂ) * z) = circularLaw := by
  have hfun : ⇑(rotation u) = fun z : ℂ ↦ (u : ℂ) * z := funext (rotation_apply u)
  have h := (rotation u).map_uniformBallMeasure (0 : ℂ) 1
  rw [map_zero, hfun] at h
  exact h

/-- The radial moments of the circular law: `∫ ‖z‖ ^ n = 2 / (n + 2)`. -/
@[simp]
theorem integral_norm_pow_circularLaw (n : ℕ) :
    ∫ z : ℂ, ‖z‖ ^ n ∂circularLaw = 2 / (n + 2) := by
  rw [circularLaw_eq_smul_restrict, integral_smul_measure]
  have hscale : (ENNReal.ofReal Real.pi⁻¹).toReal = Real.pi⁻¹ :=
    ENNReal.toReal_ofReal (by positivity)
  rw [hscale, smul_eq_mul]
  have h := TauCeti.integral_norm_rpow_ball (E := ℂ) (mu := volume)
    (s := (n : ℝ)) (by
      rw [Complex.finrank_real_complex]
      exact lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (R := 1) (by norm_num)
  rw [Complex.finrank_real_complex] at h
  have hvolENN : volume (ball (0 : ℂ) 1) = ENNReal.ofReal Real.pi := by
    simp [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hvol : volume.real (ball (0 : ℂ) 1) = Real.pi := by
    rw [measureReal_def, hvolENN]
    exact ENNReal.toReal_ofReal Real.pi_pos.le
  rw [hvol] at h
  have h' : ∫ z, ‖z‖ ^ n ∂volume.restrict (ball (0 : ℂ) 1) =
      2 * Real.pi * (1 ^ (2 + (n : ℝ)) / (2 + (n : ℝ))) := by
    simpa [Real.rpow_natCast] using h
  rw [h']
  norm_num
  field_simp
  ring

private theorem integral_eq_zero_of_circularLaw_rotation_neg (u : Circle) (f : ℂ → ℂ)
    (hf : ∀ z, f ((u : ℂ) * z) = -f z) (hfm : AEStronglyMeasurable f circularLaw) :
    ∫ z, f z ∂circularLaw = 0 := by
  have hfm' : AEStronglyMeasurable f (Measure.map (fun z : ℂ ↦ (u : ℂ) * z) circularLaw) := by
    rw [map_rotation_circularLaw]
    exact hfm
  have h := integral_map (μ := circularLaw) (measurable_const_mul (u : ℂ)).aemeasurable
    (f := f) hfm'
  rw [map_rotation_circularLaw] at h
  have hchange' := integral_congr_ae (μ := circularLaw) (Filter.Eventually.of_forall hf)
  rw [hchange', integral_neg] at h
  linear_combination (1 / 2 : ℂ) * h

/-- The mixed moments of the circular law: unequal powers integrate to zero, while the
diagonal moment of order `p` is `1 / (p + 1)`. -/
@[simp]
theorem integral_pow_mul_conj_pow_circularLaw (p q : ℕ) :
    ∫ z : ℂ, z ^ p * conj z ^ q ∂circularLaw =
      if p = q then ((1 / (p + 1) : ℝ) : ℂ) else 0 := by
  by_cases hpq : p = q
  · subst q
    have hfun : ∀ z : ℂ, z ^ p * conj z ^ p = ‖z‖ ^ (2 * p) := by
      intro z
      rw [← mul_pow]
      rw [Complex.mul_conj', ← pow_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall hfun)]
    have hcast : ∀ z : ℂ, (‖z‖ : ℂ) ^ (2 * p) =
        ((‖z‖ ^ (2 * p) : ℝ) : ℂ) := by
      intro z
      exact (Complex.ofReal_pow _ _).symm
    have hfrac : (2 : ℝ) / ((2 * p : ℕ) + 2) = 1 / (p + 1) := by
      push_cast
      field_simp
    rw [integral_congr_ae (Filter.Eventually.of_forall hcast)]
    calc
      ∫ z : ℂ, ((‖z‖ ^ (2 * p) : ℝ) : ℂ) ∂circularLaw =
          (∫ z : ℂ, ‖z‖ ^ (2 * p) ∂circularLaw : ℝ) := integral_ofReal
      _ = _ := by
        rw [integral_norm_pow_circularLaw]
        simp only [ite_true]
        simpa using congrArg Complex.ofReal hfrac
  · let d := if p < q then q - p else p - q
    let u : Circle := Circle.exp (Real.pi / d)
    have hfactor : (u : ℂ) ^ p * conj (u : ℂ) ^ q = -1 := by
      simpa [u, d] using Circle.mixed_power_rotation_factor hpq
    let f : ℂ → ℂ := fun z ↦ z ^ p * conj z ^ q
    have hchange : ∀ z : ℂ, f ((u : ℂ) * z) = -f z := by
      intro z
      calc
        f ((u : ℂ) * z) =
            ((u : ℂ) ^ p * conj (u : ℂ) ^ q) * (z ^ p * conj z ^ q) := by
          simp only [f, mul_pow, map_mul]
          ring
        _ = -f z := by rw [hfactor]; simp [f]
    have hzero := integral_eq_zero_of_circularLaw_rotation_neg u f hchange (by fun_prop)
    simpa [f, hpq] using hzero

/-- Every nonzero natural power of `z` integrates to zero against the circular law. -/
@[simp]
theorem integral_pow_circularLaw {k : ℕ} (hk : k ≠ 0) : ∫ z, z ^ k ∂circularLaw = 0 := by
  simpa [hk] using (integral_pow_mul_conj_pow_circularLaw k 0)

/-- **The logarithmic potential of the circular law on the unit disc.** For `‖z‖ < 1`,
`∫ log ‖z - w‖ ∂circularLaw(w) = (‖z‖ ^ 2 - 1) / 2`. -/
theorem logarithmicPotential_circularLaw_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    circularLaw.logarithmicPotential z = (‖z‖ ^ 2 - 1) / 2 := by
  rw [circularLaw_def,
    logarithmicPotential_uniformBallMeasure_of_norm_sub_lt 0 (by rwa [sub_zero])]
  simp

/-- **The logarithmic potential of the circular law off the unit disc.** For `1 ≤ ‖z‖`,
`∫ log ‖z - w‖ ∂circularLaw(w) = log ‖z‖`, the potential of the point mass at `0`. -/
theorem logarithmicPotential_circularLaw_of_one_le_norm {z : ℂ} (hz : 1 ≤ ‖z‖) :
    circularLaw.logarithmicPotential z = Real.log ‖z‖ := by
  rw [circularLaw_def,
    logarithmicPotential_uniformBallMeasure_of_le_norm_sub 0 zero_le_one (by rwa [sub_zero]),
    sub_zero]

open Filter InnerProductSpace Topology Laplacian in
/-- **The Laplacian of the potential of the circular law.** On the open unit disc the Laplacian
of `∫ log ‖z - w‖ ∂circularLaw(w)` is `2`, which is `2π` times the density `π⁻¹` of the law. -/
theorem laplacian_logarithmicPotential_circularLaw {z : ℂ} (hz : ‖z‖ < 1) :
    Δ circularLaw.logarithmicPotential z = 2 := by
  have hU : circularLaw.logarithmicPotential =ᶠ[𝓝 z]
      (2⁻¹ : ℝ) • ((fun w : ℂ ↦ ‖w‖ ^ 2) - fun _ ↦ 1) := by
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hz] with w hw
    simp [logarithmicPotential_circularLaw_of_norm_lt_one hw, div_eq_inv_mul]
  have hsq : ContDiffAt ℝ 2 (fun w : ℂ ↦ ‖w‖ ^ 2) z := (contDiff_norm_sq ℝ).contDiffAt
  have hf : ContDiffAt ℝ 2 ((fun w : ℂ ↦ ‖w‖ ^ 2) - fun _ ↦ (1 : ℝ)) z :=
    hsq.sub contDiffAt_const
  rw [(laplacian_congr_nhds hU).eq_of_nhds, laplacian_smul _ hf,
    hsq.laplacian_sub contDiffAt_const, laplacian_norm_sq, laplacian_const,
    Complex.finrank_real_complex]
  norm_num

open Filter InnerProductSpace Topology in
/-- **The potential of the circular law is harmonic off the closed unit disc**, where it is
`log ‖z‖`. -/
theorem harmonicAt_logarithmicPotential_circularLaw {z : ℂ} (hz : 1 < ‖z‖) :
    HarmonicAt circularLaw.logarithmicPotential z := by
  have hU : (fun w : ℂ ↦ Real.log ‖w‖) =ᶠ[𝓝 z] circularLaw.logarithmicPotential := by
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
    rw [logarithmicPotential_circularLaw_of_one_le_norm hw.le]
  exact (harmonicAt_congr_nhds hU).1
    (analyticAt_id.harmonicAt_log_norm (norm_pos_iff.mp (one_pos.trans hz)))

end TauCeti.Probability
