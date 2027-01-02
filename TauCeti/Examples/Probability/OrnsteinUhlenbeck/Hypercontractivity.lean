/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.OrnsteinUhlenbeck.Hypercontractivity
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Nelson's hypercontractivity: checks

Checks of `TauCeti.Probability.eLpNorm_ouSemigroup_le`: `‖P_t f‖_q ≤ ‖f‖_p` for `t ≥ 0`, `p ≥ 1` and
`q - 1 ≤ e^(2t) (p - 1)`.

* At the largest exponent `q` it is an equality for the exponentials `exp (c ⟪v, ·⟫)`.
* At `t = (log 3) / 2` the semigroup maps `L²` to `L⁴` with norm at most `1`. If `‖v‖ = 1`, the `L²`
  norm of `exp ⟪v, ·⟫` and the `L⁴` norm of its image are both `e`.
* For `t = 0` it is the monotonicity of the norms in the exponent, and for `p = q = 1` the
  contraction of `L¹`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

namespace TauCeti.Examples.NelsonHypercontractivity

open TauCeti.Probability

variable {ι : Type*} [Fintype ι]

/-- **Exponentials attain Nelson's inequality** at the exponent `q = 1 + e^(2t) (p - 1)`. The
equality holds whenever `q > 0`, also for `p < 1`. -/
theorem eLpNorm_ouSemigroup_exp_eq {t : ℝ} (ht : 0 ≤ t) {p : ℝ}
    (hq0 : 0 < 1 + Real.exp (2 * t) * (p - 1)) (c : ℝ) (v : EuclideanSpace ℝ ι) :
    eLpNorm (ouSemigroup t fun y ↦ Real.exp (c * ⟪v, y⟫))
        (ENNReal.ofReal (1 + Real.exp (2 * t) * (p - 1))) (stdGaussian (EuclideanSpace ℝ ι)) =
      eLpNorm (fun y ↦ Real.exp (c * ⟪v, y⟫)) (ENNReal.ofReal p)
        (stdGaussian (EuclideanSpace ℝ ι)) := by
  have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hm : Real.exp (2 * t) * Real.exp (-2 * t) = 1 := by
    rw [← Real.exp_add]
    simp
  have hp0 : 0 < p := by
    have h := mul_pos (Real.exp_pos (-2 * t)) hq0
    rw [show Real.exp (-2 * t) * (1 + Real.exp (2 * t) * (p - 1)) = Real.exp (-2 * t) + (p - 1) by
      linear_combination (p - 1) * hm] at h
    linarith
  rw [eLpNorm_exp_mul_inner_stdGaussian v c (by simpa using hp0) ENNReal.ofReal_ne_top,
    eLpNorm_ouSemigroup_exp_mul_inner t c v (by simpa using hq0) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal hp0.le, max_eq_left (by linarith)]
  congr 5
  linear_combination (p - 1) * hm

/-- At `t = (log 3) / 2` the semigroup maps `L²(γ)` to `L⁴(γ)` with norm at most `1`. -/
theorem eLpNorm_four_ouSemigroup_le (f : EuclideanSpace ℝ ι → ℝ) :
    eLpNorm (ouSemigroup (Real.log 3 / 2) f) 4 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm f 2 (stdGaussian (EuclideanSpace ℝ ι)) := by
  have h := eLpNorm_ouSemigroup_le (t := Real.log 3 / 2) (p := 2) (q := 4) (by positivity)
    (by norm_num) (by rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log (by norm_num)]; norm_num) f
  simpa using h

/-- For a unit vector `v` the `L²(γ)` norm of `exp ⟪v, ·⟫` is `e`, and so is the `L⁴(γ)` norm of
its image at `t = (log 3) / 2`. -/
theorem eLpNorm_four_ouSemigroup_exp {v : EuclideanSpace ℝ ι} (hv : ‖v‖ = 1) :
    eLpNorm (fun y ↦ Real.exp ⟪v, y⟫) 2 (stdGaussian (EuclideanSpace ℝ ι)) =
        ENNReal.ofReal (Real.exp 1) ∧
      eLpNorm (ouSemigroup (Real.log 3 / 2) fun y ↦ Real.exp ⟪v, y⟫) 4
        (stdGaussian (EuclideanSpace ℝ ι)) = ENNReal.ofReal (Real.exp 1) := by
  have h2 : eLpNorm (fun y ↦ Real.exp (1 * ⟪v, y⟫)) 2 (stdGaussian (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal (Real.exp 1) := by
    rw [eLpNorm_exp_mul_inner_stdGaussian v 1 two_ne_zero ENNReal.ofNat_ne_top, hv]
    norm_num
  have h4 := eLpNorm_ouSemigroup_exp_eq (t := Real.log 3 / 2) (by positivity) (p := 2)
    (add_pos one_pos (mul_pos (Real.exp_pos _) (by norm_num))) 1 v
  rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log three_pos,
    show ENNReal.ofReal (1 + 3 * (2 - 1)) = 4 by norm_num, ENNReal.ofReal_ofNat, h2] at h4
  simp only [one_mul] at h2 h4
  exact ⟨h2, h4⟩

-- At `t = 0` Nelson's inequality is the monotonicity of the norms in the exponent.
example {p q : ℝ} (hp : 1 ≤ p) (hpq : q ≤ p)
    (f : EuclideanSpace ℝ ι → ℝ) :
    eLpNorm f (ENNReal.ofReal q) (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm f (ENNReal.ofReal p) (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa [ouSemigroup_zero] using eLpNorm_ouSemigroup_le le_rfl hp (q := q) (by simpa using hpq) f

-- For `p = q = 1` Nelson's inequality is the contraction of `L¹(γ)`.
example {t : ℝ} (ht : 0 ≤ t) (f : EuclideanSpace ℝ ι → ℝ) :
    eLpNorm (ouSemigroup t f) 1 (stdGaussian (EuclideanSpace ℝ ι)) ≤
      eLpNorm f 1 (stdGaussian (EuclideanSpace ℝ ι)) := by
  simpa using eLpNorm_ouSemigroup_le ht le_rfl (q := 1) (by simp) f

end TauCeti.Examples.NelsonHypercontractivity
