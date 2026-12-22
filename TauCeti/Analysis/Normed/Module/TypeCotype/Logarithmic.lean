/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Realification
public import TauCeti.Analysis.Normed.Module.RademacherSum.Supremum
import TauCeti.Probability.Distributions.Rademacher.Realization
import TauCeti.Analysis.Normed.Module.RademacherSum.Hypercontractive
import TauCeti.Analysis.SpecialFunctions.Log.Bounds

/-!
# Logarithmic upper bounds for type two of finite supremum products

The type-two constant of a supremum product of `N` inner product spaces is at most
`√(max 2 (2 * exp 1 * log N))`. Real signs over real inner product spaces and complex
phases over complex inner product spaces are covered. The auxiliary estimate at any moment
`s ≥ 2` has multiplier
`√(s - 1) * N ^ (1 / s)`, allowing the moment to be chosen for the dimension.
These bounds supply the type-two endpoint for interpolation with the type-one estimate.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, §7.1, pp. 59–62.
-/

public noncomputable section

open MeasureTheory MeasureTheory.Measure
open TauCeti.Probability
open scoped ENNReal

namespace TauCeti

variable {ι κ H : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

section

variable [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- For every real `s ≥ 2`, the second Rademacher moment of vectors in a finite
supremum product of real inner product spaces with `N` coordinates is at most
`√(s - 1) * N ^ (1 / s)` times the ℓ² norm of the vectors. -/
theorem rademacherMoment_two_pi_le_sqrt_mul {s : ℝ} (hs : 2 ≤ s) (x : ι → κ → H) :
    rademacherMoment 2 x ≤ Real.sqrt (s - 1) * (Fintype.card κ : ℝ) ^ (1 / s) *
      ‖WithLp.toLp 2 x‖ := by
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.mpr (by linarith)⟩
  have hcol (j : κ) : rademacherMoment s (fun i ↦ x i j) ≤
      Real.sqrt (s - 1) * ‖WithLp.toLp 2 x‖ := by
    calc
      _ ≤ Real.sqrt (s - 1) * rademacherMoment 2 (fun i ↦ x i j) := by
        simpa only [show (2 : ℝ) - 1 = 1 by norm_num, div_one] using
          rademacherMoment_le_sqrt_mul (by norm_num : (1 : ℝ) < 2) hs
          (fun i ↦ x i j)
      _ ≤ _ := by
        rw [rademacherMoment_two, rademacherSecondMoment_eq_norm_toLp_two ℝ]
        exact mul_le_mul_of_nonneg_left
          (PiLp.norm_mono fun i ↦ norm_le_pi_norm (x i) j) (Real.sqrt_nonneg _)
  calc
    _ ≤ rademacherMoment s x := rademacherMoment_mono_exponent (by norm_num) hs x
    _ ≤ _ := (rademacherMoment_pi_le_norm_toLp (by linarith) x).trans <| calc
      _ ≤ ‖WithLp.toLp (.ofReal s) (fun _ : κ ↦
          Real.sqrt (s - 1) * ‖WithLp.toLp 2 x‖)‖ :=
        PiLp.norm_mono fun j ↦ by
          rw [Real.norm_of_nonneg (rademacherMoment_nonneg _ _),
            Real.norm_of_nonneg (by positivity)]
          exact hcol j
      _ = (Fintype.card κ : ℝ) ^ (1 / s) *
          (Real.sqrt (s - 1) * ‖WithLp.toLp 2 x‖) := by
        simpa only [Function.const_def, ENNReal.toReal_div, ENNReal.toReal_one,
          NNReal.coe_natCast, ENNReal.toReal_ofReal (by linarith : 0 ≤ s),
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] using
            PiLp.norm_toLp_const (ι := κ) (p := .ofReal s) ENNReal.ofReal_ne_top
              (Real.sqrt (s - 1) * ‖WithLp.toLp 2 x‖)
      _ = _ := by ring

end

namespace TypeCotype

section

variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [Fintype ι] [DecidableEq ι] in
/-- The real-sign type-two constant of a finite supremum product of real inner product
spaces is bounded using any finite moment at least two. -/
theorem tau_pi_rademacherMeasure_two_le_sqrt_mul {s : ℝ} (hs : 2 ≤ s) :
    tau (κ → H) Probability.rademacherMeasure 2 2 ≤
      ENNReal.ofReal (Real.sqrt (s - 1) * (Fintype.card κ : ℝ) ^ (1 / s)) := by
  refine tau_le_iff.mpr fun n x ↦ ?_
  rw [Measure.lawNorm_rademacherMeasure_two, ← rademacherMoment_two]
  simpa only [ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))] using
      ENNReal.ofReal_le_ofReal (rademacherMoment_two_pi_le_sqrt_mul hs x)

private theorem sqrt_log_mul_rpow_le {N : ℝ} (hN : 3 ≤ N) :
    Real.sqrt (2 * Real.log N - 1) * N ^ (1 / (2 * Real.log N)) ≤
      Real.sqrt (2 * Real.exp 1 * Real.log N) := by
  have hN₀ : 0 < N := by linarith
  have hlog : 1 < Real.log N := Real.one_lt_log_of_three_le hN
  have heq : N ^ (1 / (2 * Real.log N)) = Real.exp (1 / 2) := by
    rw [Real.rpow_def_of_pos hN₀]
    congr 1
    field_simp
  rw [heq, Real.exp_half, ← Real.sqrt_mul (by linarith : 0 ≤ 2 * Real.log N - 1)]
  apply Real.sqrt_le_sqrt
  nlinarith [Real.exp_pos (1 : ℝ)]

omit [Fintype ι] [DecidableEq ι] in
/-- The real-sign type-two constant of a finite supremum product of real inner product
spaces grows at most as the square root of the logarithm of the number of coordinates. -/
theorem tau_pi_rademacherMeasure_two_le_sqrt_log :
    tau (κ → H) Probability.rademacherMeasure 2 2 ≤
      ENNReal.ofReal (Real.sqrt (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) := by
  by_cases hN : Fintype.card κ ≤ 2
  · refine (tau_pi_rademacherMeasure_two_le_sqrt_mul (H := H) (κ := κ)
      (by norm_num : (2 : ℝ) ≤ 2)).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [show (2 : ℝ) - 1 = 1 by norm_num, Real.sqrt_one, one_mul]
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt ((by exact_mod_cast hN : (Fintype.card κ : ℝ) ≤ 2).trans
      (le_max_left _ _))
  · have hN' : (3 : ℝ) ≤ Fintype.card κ := by exact_mod_cast (by omega : 3 ≤ Fintype.card κ)
    have hlog : 1 ≤ Real.log (Fintype.card κ) := (Real.one_lt_log_of_three_le hN').le
    exact (tau_pi_rademacherMeasure_two_le_sqrt_mul (H := H) (κ := κ)
      (by linarith : 2 ≤ 2 * Real.log (Fintype.card κ))).trans <|
        ENNReal.ofReal_le_ofReal ((sqrt_log_mul_rpow_le hN').trans
          (Real.sqrt_le_sqrt (le_max_right _ _)))

end

variable [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The phase type-two constant of a finite supremum product of complex inner product
spaces satisfies the same logarithmic upper bound as its real-sign constant. -/
theorem tau_pi_phaseLaw_two_le_sqrt_log :
    tau (κ → H) phaseLaw 2 2 ≤
      ENNReal.ofReal (Real.sqrt (max 2 (2 * Real.exp 1 * Real.log (Fintype.card κ)))) := by
  let : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  exact tau_phaseLaw_le_rademacherMeasure.trans tau_pi_rademacherMeasure_two_le_sqrt_log

end TypeCotype

end TauCeti
