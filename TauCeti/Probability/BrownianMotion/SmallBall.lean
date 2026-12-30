/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.SmallBall

/-!
# Small-ball estimates for Brownian motion

A real pre-Brownian motion `X` has centred Gaussian values and increments, whose variances are the
time and the length of the time interval. The small-ball bounds for real Gaussian laws therefore
bound the probability that `X` is close to a given level at one time, or at two times. The two-time
bound has the factor `|s - t| ^ (-1 / 2)`, which is the Riesz kernel of exponent `1 / 2`; this is
what relates the times at which a path is close to a level to energies of measures on the times.

## Main results

* `ProbabilityTheory.IsPreBrownianReal.ofReal_mul_le_measure_abs_le`: the lower bound
  `√(2 / (π t)) e ^ (-1 / 2) ε` for the probability of `|X t| ≤ ε`, when `ε ≤ √t`.
* `ProbabilityTheory.IsPreBrownianReal.measure_abs_sub_sub_le_le`: the upper bound
  `r |s - t| ^ (-1 / 2)` for the probability of `|X t - X s - c| ≤ r`.
* `ProbabilityTheory.IsPreBrownianReal.measure_abs_sub_le_and_abs_sub_le_le`: the upper bound
  `2 ε ^ 2 a ^ (-1 / 2) |s - t| ^ (-1 / 2)` for the probability that `X` is within `ε` of given
  levels at both of two times `s, t ≥ a`.
-/

public section

open MeasureTheory Real Set TauCeti.Probability
open scoped NNReal ENNReal

namespace ProbabilityTheory.IsPreBrownianReal

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {X : ℝ≥0 → Ω → ℝ}

/-- For `ε ≤ √t`, a real pre-Brownian motion is within `ε` of zero at time `t` with probability at
least `√(2 / (π * t)) * exp (-1 / 2) * ε`. Up to the factor `exp (-1 / 2)` this is the upper bound
of `ProbabilityTheory.HasLaw.measure_abs_sub_le_le_of_gaussianReal`. -/
theorem ofReal_mul_le_measure_abs_le (hX : IsPreBrownianReal X P) {t : ℝ≥0} {ε : ℝ}
    (hε : ε ≤ √t) :
    ENNReal.ofReal (√(2 / (π * t)) * rexp (-1 / 2) * ε) ≤ P {ω | |X t ω| ≤ ε} := by
  rcases le_or_gt ε 0 with hε0 | hε0
  · rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hε0)]
    exact zero_le
  have ht : (0 : ℝ) < t := sqrt_pos.1 (hε0.trans_le hε)
  have hset : {z : ℝ | |z| ≤ ε} = Icc (0 - ε) (0 + ε) := by ext; simp [abs_le]
  rw [(hX.hasLaw_eval t).measure_eq (p := (|·| ≤ ε)) (hset ▸ measurableSet_Icc), hset]
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (ofReal_mul_le_gaussianReal_Icc 0 0 t ε)
  have hsqrt : √(2 / (π * t)) = 2 * (√(2 * π * t))⁻¹ := by
    rw [show 2 / (π * t) = 2 ^ 2 / (2 * π * t) by field_simp, sqrt_div (by positivity),
      sqrt_sq zero_le_two, div_eq_mul_inv]
  have hexp : -1 / 2 ≤ -ε ^ 2 / (2 * t) := by
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith [(le_sqrt' hε0).1 hε]
  rw [hsqrt, gaussianPDFReal]
  simp only [sub_zero, abs_zero, zero_add]
  calc _ = (√(2 * π * t))⁻¹ * rexp (-1 / 2) * (2 * ε) := by ring
    _ ≤ _ := by gcongr

/-- The increment of a real pre-Brownian motion between two distinct times `s` and `t` is within `r`
of a given `c` with probability at most `r * |s - t| ^ (-1 / 2)`. -/
theorem measure_abs_sub_sub_le_le (hX : IsPreBrownianReal X P) {s t : ℝ≥0} (hst : s ≠ t)
    (c r : ℝ) :
    P {ω | |X t ω - X s ω - c| ≤ r} ≤ ENNReal.ofReal r * edist s t ^ (-(1 / 2) : ℝ) := by
  have hd : 0 < dist (t : ℝ) s := dist_pos.2 (NNReal.coe_injective.ne hst.symm)
  have hnd : nnDist (t : ℝ) s ≠ 0 :=
    nnDist_eq_zero.not.2 (NNReal.coe_injective.ne hst.symm)
  have h := (hX.hasLaw_sub t s).measure_abs_sub_le_le_of_gaussianReal hnd c r
  simp only [NNReal.val_eq_coe, coe_nnDist, Pi.sub_apply] at h
  have hdist : edist s t = ENNReal.ofReal (dist (t : ℝ) s) := by
    rw [edist_comm, edist_dist, NNReal.dist_eq, Real.dist_eq]
  rw [hdist, ENNReal.ofReal_rpow_of_pos hd, mul_comm, ← ENNReal.ofReal_mul (by positivity)]
  rw [ENNReal.ofReal_mul (by positivity)] at h ⊢
  refine h.trans ?_
  gcongr
  rw [rpow_neg hd.le, ← sqrt_eq_rpow, ← sqrt_inv]
  refine sqrt_le_sqrt ?_
  rw [div_le_iff₀ (by positivity)]
  field_simp
  exact Real.pi_gt_three.le.trans' (by norm_num)

/-- For `a ≠ 0` and two times `s, t ≥ a`, a real pre-Brownian motion is within `ε` of given levels
`c` and `d` at the times `s` and `t` with probability at most
`2 * ε ^ 2 * a ^ (-1 / 2) * |s - t| ^ (-1 / 2)`. -/
theorem measure_abs_sub_le_and_abs_sub_le_le (hX : IsPreBrownianReal X P) {a s t : ℝ≥0}
    (ha : a ≠ 0) (hs : a ≤ s) (ht : a ≤ t) (c d ε : ℝ) :
    P {ω | |X s ω - c| ≤ ε ∧ |X t ω - d| ≤ ε} ≤
      2 * ENNReal.ofReal ε ^ 2 * (a : ℝ≥0∞) ^ (-(1 / 2) : ℝ) * edist s t ^ (-(1 / 2) : ℝ) := by
  wlog hst : s ≤ t generalizing s t c d
  · simpa only [and_comm, edist_comm] using this ht hs d c (le_of_not_ge hst)
  have ha' : (a : ℝ≥0∞) ^ (-(1 / 2) : ℝ) ≠ 0 := by simp
  -- the bound at the single time `s`, read off from the increment between `0` and `s`
  have hfst : P {ω | |X s ω - c| ≤ ε} ≤ ENNReal.ofReal ε * (a : ℝ≥0∞) ^ (-(1 / 2) : ℝ) := by
    have h := hX.measure_abs_sub_sub_le_le ((pos_iff_ne_zero.2 ha).trans_le hs).ne c ε
    rw [edist_comm, eDist_nnDist, NNReal.nnDist_zero_eq_val'] at h
    refine (measure_mono_ae ?_).trans (h.trans ?_)
    · filter_upwards [hX.eval_zero_ae_eq_zero] with ω h0 hω
      simpa [h0] using hω
    · rw [ENNReal.rpow_neg, ENNReal.rpow_neg]
      gcongr
  rcases le_or_gt ε 0 with hε | hε
  · refine (measure_mono (ofPred_subset_ofPred.2 fun ω hω ↦ hω.1)).trans (hfst.trans ?_)
    simp [ENNReal.ofReal_of_nonpos hε]
  rcases hst.eq_or_lt with rfl | hst'
  · rw [edist_self, ENNReal.zero_rpow_of_neg (by norm_num),
      ENNReal.mul_top (mul_ne_zero (by simp [hε]) ha')]
    exact le_top
  have hsub : {ω | |X s ω - c| ≤ ε ∧ |X t ω - d| ≤ ε} ⊆
      {ω | |X s ω - c| ≤ ε} ∩ {ω | |X t ω - X s ω - (d - c)| ≤ 2 * ε} := fun ω h ↦
    ⟨h.1, by
      rw [mem_ofPred_eq, show X t ω - X s ω - (d - c) = X t ω - d - (X s ω - c) by ring]
      exact (abs_sub _ _).trans ((add_le_add h.2 h.1).trans_eq (two_mul ε).symm)⟩
  have hind : IndepFun (X s) (X t - X s) P :=
    hX.hasIndepIncrements.indepFun_eval_sub zero_le hst hX.eval_zero_ae_eq_zero
  have hball (x r : ℝ) : MeasurableSet {z : ℝ | |z - x| ≤ r} :=
    measurableSet_le (by fun_prop) measurable_const
  calc _ ≤ P ({ω | |X s ω - c| ≤ ε} ∩ {ω | |X t ω - X s ω - (d - c)| ≤ 2 * ε}) :=
        measure_mono hsub
    _ = P {ω | |X s ω - c| ≤ ε} * P {ω | |X t ω - X s ω - (d - c)| ≤ 2 * ε} :=
        hind.measure_inter_preimage_eq_mul _ _ (hball c ε) (hball (d - c) (2 * ε))
    _ ≤ (ENNReal.ofReal ε * (a : ℝ≥0∞) ^ (-(1 / 2) : ℝ)) *
          (ENNReal.ofReal (2 * ε) * edist s t ^ (-(1 / 2) : ℝ)) := by
        gcongr
        exact hX.measure_abs_sub_sub_le_le hst'.ne _ _
    _ = _ := by
        rw [ENNReal.ofReal_mul two_pos.le, ENNReal.ofReal_ofNat]
        ring

end ProbabilityTheory.IsPreBrownianReal
