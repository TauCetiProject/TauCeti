/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Probability.Distributions.StudentT.ChiSquared
import TauCeti.MeasureTheory.Measure.Prod
import TauCeti.Probability.Distributions.Cauchy.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Ratios of standard Gaussian variables

This file proves that the quotient of two independent standard real Gaussian variables has the
standard Cauchy law. The measure-level identity is primary, and a `HasLaw` formulation records the
independence assumptions needed for random variables.

Ratios of independent standard Gaussian variables provide a standard construction of Cauchy random
variables. The measure identity is useful for distributional calculations on product spaces, while
the `HasLaw` theorem lets probabilistic arguments recognize a quotient of independent standard
Gaussians as Cauchy.

## Main results

* `TauCeti.Probability.map_div_prod_gaussianReal` -- mapping the product of two standard Gaussian
  measures under division gives the standard Cauchy measure;
* `TauCeti.Probability.hasLaw_ratio_gaussian_cauchy` -- the corresponding random-variable theorem;
* `TauCeti.Probability.prod_gaussianReal_abs_le_abs` -- for independent centred Gaussian variables
  `X`, `Y` of variances `v ≠ 0` and `w`, the event `|X| ≤ |Y|` has probability
  `(2 / π) arctan √(w / v)`.

## References

* N. L. Johnson, S. Kotz, N. Balakrishnan, *Continuous Univariate Distributions*, vol. 1,
  2nd ed., Wiley (1994).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

namespace TauCeti

namespace Probability

/-- Mapping the product of two standard Gaussian measures under division gives the standard
Cauchy measure. -/
@[simp]
theorem map_div_prod_gaussianReal :
    ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (fun z : ℝ × ℝ ↦ z.1 / z.2) =
      cauchyMeasure 0 1 := by
  let γ := gaussianReal 0 1
  let ρ := γ.prod γ
  let squareSnd : ℝ × ℝ → ℝ × ℝ := Prod.map id (fun y : ℝ ↦ y ^ 2)
  let studentRatio : ℝ × ℝ → ℝ := fun z ↦ z.1 / √(z.2 / 1)
  have hγneg : γ.map (fun x : ℝ ↦ -x) = γ := by
    simpa only [neg_zero] using gaussianReal_map_neg (μ := 0) (v := 1)
  have hquotient := Measure.map_div_prod_eq_map_div_abs (ν := γ) hγneg
  -- Squaring the denominator turns its Gaussian law into `chiSquaredMeasure 1`, putting the
  -- absolute-value quotient in the exact form of the existing Student t ratio theorem.
  have hsquareSnd : ρ.map squareSnd = γ.prod (chiSquaredMeasure 1) := by
    rw [← Measure.map_prod_map γ γ measurable_id (by fun_prop), Measure.map_id,
      gaussianReal_map_sq]
  calc
    ρ.map (fun z : ℝ × ℝ ↦ z.1 / z.2) = ρ.map (fun z : ℝ × ℝ ↦ z.1 / |z.2|) := hquotient
    _ = (ρ.map squareSnd).map studentRatio := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      apply congrArg (fun f : ℝ × ℝ → ℝ ↦ ρ.map f)
      funext z
      simp only [studentRatio, squareSnd, Function.comp_apply, Prod.map_apply',
        id_eq, div_one, Real.sqrt_sq_eq_abs]
    _ = (γ.prod (chiSquaredMeasure 1)).map studentRatio := by rw [hsquareSnd]
    _ = studentTMeasure 1 := map_div_sqrt_chiSquaredMeasure one_pos
    _ = cauchyMeasure 0 1 := studentTMeasure_one

/-- **Comparing two independent centred Gaussian variables.** If `X` and `Y` are independent
centred Gaussian variables of variances `v ≠ 0` and `w`, then `|X| ≤ |Y|` has probability
`(2 / π) arctan √(w / v)`. -/
theorem prod_gaussianReal_abs_le_abs {v : ℝ≥0} (hv : v ≠ 0) (w : ℝ≥0) :
    ((gaussianReal 0 v).prod (gaussianReal 0 w)) {p | |p.1| ≤ |p.2|} =
      ENNReal.ofReal (2 / π * arctan √(w / v)) := by
  have hscale (u : ℝ≥0) : (gaussianReal 0 1).map (√(u : ℝ) * ·) = gaussianReal 0 u :=
    gaussianReal_zero_one_map_const_mul _ (sq_sqrt u.coe_nonneg)
  have hv' : 0 < √(v : ℝ) := sqrt_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv))
  have hS : MeasurableSet {p : ℝ × ℝ | |p.1| ≤ |p.2|} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  have hquot {x y : ℝ} (hy : y ≠ 0) :
      |√(v : ℝ) * x| ≤ |√(w : ℝ) * y| ↔ |x / y| ≤ √(w / v) := by
    simp only [abs_mul, abs_div, abs_of_nonneg (sqrt_nonneg _), sqrt_div w.coe_nonneg]
    rw [div_le_div_iff₀ (abs_pos.2 hy) hv', mul_comm √(v : ℝ)]
  -- Off the null set `p.2 = 0`, the scaled event says that the quotient lies in an interval.
  have hae : (Prod.map (√(v : ℝ) * ·) (√(w : ℝ) * ·) ⁻¹' {p : ℝ × ℝ | |p.1| ≤ |p.2|} : Set (ℝ × ℝ))
      =ᵐ[(gaussianReal 0 1).prod (gaussianReal 0 1)]
        (fun p : ℝ × ℝ ↦ p.1 / p.2) ⁻¹' Metric.closedBall 0 √(w / v) := by
    have := nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae
      (Measure.ae_ne (gaussianReal 0 1) 0)] with p hp
    simpa only [Set.mem_preimage, Set.mem_ofPred_eq, Prod.map_fst, Prod.map_snd,
      mem_closedBall_zero_iff, norm_eq_abs] using hquot hp
  calc ((gaussianReal 0 v).prod (gaussianReal 0 w)) {p | |p.1| ≤ |p.2|}
      = ((gaussianReal 0 1).prod (gaussianReal 0 1))
          (Prod.map (√(v : ℝ) * ·) (√(w : ℝ) * ·) ⁻¹' {p : ℝ × ℝ | |p.1| ≤ |p.2|}) := by
        rw [← hscale v, ← hscale w, Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_apply (by fun_prop) hS]
    _ = ((gaussianReal 0 1).prod (gaussianReal 0 1))
          ((fun p : ℝ × ℝ ↦ p.1 / p.2) ⁻¹' Metric.closedBall 0 √(w / v)) := measure_congr hae
    _ = cauchyMeasure 0 1 (Metric.closedBall 0 √(w / v)) := by
        rw [← map_div_prod_gaussianReal,
          Measure.map_apply (by fun_prop) Metric.isClosed_closedBall.measurableSet]
    _ = ENNReal.ofReal (2 / π * arctan √(w / v)) := by
        rw [cauchyMeasure_closedBall 0 one_ne_zero, NNReal.coe_one, div_one]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X Y : Ω → ℝ}

/-- If `X` and `Y` are independent standard Gaussian variables, then `X / Y` has the standard
Cauchy law. -/
theorem hasLaw_ratio_gaussian_cauchy (hXY : IndepFun X Y P)
    (hX : HasLaw X (gaussianReal 0 1) P) (hY : HasLaw Y (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ X ω / Y ω) (cauchyMeasure 0 1) P := by
  let _ : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hpair : HasLaw (fun ω ↦ (X ω, Y ω))
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) P := hXY.hasLaw_prod hX hY
  have hratio : HasLaw (fun z : ℝ × ℝ ↦ z.1 / z.2) (cauchyMeasure 0 1)
      ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    ⟨by fun_prop, map_div_prod_gaussianReal⟩
  exact hratio.fun_comp hpair

end Probability

end TauCeti
