/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.MeasureTheory.GaussianArea.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.Analysis.Calculus.RealCharts
import TauCeti.MeasureTheory.Integral.LayerCake.Exp

/-!
# The radial form of the Gaussian area

The weight `exp (-|x - y|² / (4t))` depends only on the distance to the centre `y`. So, when open
sets are measurable and `t > 0`, the Gaussian area of a measure `μ` is determined by the masses of
the balls about `y`:

`F_{y,t}(μ) = (4πt)^(-k/2) ∫₀^∞ μ (B_ρ(y)) (ρ / (2t)) exp (-ρ² / (4t)) dρ`.

The formula needs no finiteness of `μ`, and the inequality `≤` holds for every σ-algebra. It turns
bounds on the masses of balls into bounds on Gaussian areas, also between measures on different
spaces; there open sets must be measurable for the measure `ν` that bounds the other one.

## Main results

* `MeasureTheory.Measure.gaussianArea_eq_lintegral_measure_ball`: the radial form.
* `MeasureTheory.Measure.gaussianArea_le_lintegral_measure_ball`: its upper bound, for every
  σ-algebra.
* `MeasureTheory.Measure.gaussianArea_le_mul_of_measure_ball_le`: if `μ (B_R(x)) ≤ c ν (B_R(y))`
  for every radius `R > 0`, and open sets are measurable on the space of `ν`, then
  `F_{x,t}(μ) ≤ c F_{y,t}(ν)` for every `t > 0`. The σ-algebra of `μ` is arbitrary.

## References

* T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*,
  Annals of Mathematics, equation (0.5).
-/

public section

open MeasureTheory Metric Real Set
open scoped ENNReal

namespace MeasureTheory.Measure

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y]

/-- The sublevel sets of `x ↦ d(x, y)² / (4t)` are the balls about `y`: the substitution
`s = ρ² / (4t)` turns the integral of their masses against the density `exp (-s)` into an integral
over the radii `ρ > 0`. -/
private lemma setLIntegral_exp_neg_mul_measure_dist_sq_div_lt (μ : Measure X) (y : X) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (1 * exp (-(1 * s))) * μ {x | dist x y ^ 2 / (4 * t) < s} =
      ∫⁻ ρ in Ioi 0, μ (ball y ρ) * ENNReal.ofReal (ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t))) := by
  have h4t : 0 < 4 * t := by positivity
  have himage : (fun ρ : ℝ ↦ ρ ^ 2 / (4 * t)) '' Ioi 0 = Ioi 0 := by
    simpa using TauCeti.image_sq_div_const_Ioi h4t le_rfl
  rw [← himage, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi
    (fun ρ _ ↦ (TauCeti.hasDerivAt_sq_div_const (4 * t) ρ).hasDerivWithinAt)
    (TauCeti.injOn_sq_div_const_Ioi h4t.ne'), himage]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  have hball : {x | dist x y ^ 2 / (4 * t) < ρ ^ 2 / (4 * t)} = ball y ρ := by
    ext x
    rw [mem_ofPred_eq, div_lt_div_iff_of_pos_right h4t, sq_lt_sq₀ dist_nonneg hρ.le, mem_ball]
  have hweight : |2 * ρ / (4 * t)| * (1 * exp (-(1 * (ρ ^ 2 / (4 * t))))) =
      ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t)) := by
    rw [abs_of_pos (by positivity), one_mul, one_mul, neg_div]
    congr 1
    field_simp
    ring
  simp only [hball]
  rw [← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), hweight, mul_comm]

/-- **The radial form of the Gaussian area.** When open sets are measurable and `t > 0`, the
Gaussian area of `μ` about `y` is the integral of the masses of the balls about `y` against the
density `(4πt)^(-k/2) (ρ / (2t)) exp (-ρ² / (4t))`. The measure `μ` may be infinite. -/
theorem gaussianArea_eq_lintegral_measure_ball [OpensMeasurableSpace X] (μ : Measure X) (k : ℕ)
    (y : X) {t : ℝ} (ht : 0 < t) :
    μ.gaussianArea k y t = ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2)) *
      ∫⁻ ρ in Ioi 0, μ (ball y ρ) * ENNReal.ofReal (ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t))) := by
  have hcont : Continuous fun x : X ↦ dist x y ^ 2 / (4 * t) := by fun_prop
  rw [gaussianArea_def, ← setLIntegral_exp_neg_mul_measure_dist_sq_div_lt μ y ht,
    ← μ.lintegral_exp_neg_mul_eq_setLIntegral_measure_lt (.of_forall fun x ↦ by positivity)
      hcont.measurable.aemeasurable one_pos]
  simp_rw [one_mul, neg_div]

/-- For `t > 0`, the upper bound in the radial form of the Gaussian area holds without any relation
between the measurable sets and the topology. -/
theorem gaussianArea_le_lintegral_measure_ball (μ : Measure X) (k : ℕ) (y : X) {t : ℝ}
    (ht : 0 < t) :
    μ.gaussianArea k y t ≤ ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2)) *
      ∫⁻ ρ in Ioi 0, μ (ball y ρ) * ENNReal.ofReal (ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t))) := by
  rw [gaussianArea_def, ← setLIntegral_exp_neg_mul_measure_dist_sq_div_lt μ y ht]
  gcongr
  simpa only [one_mul, neg_div] using μ.lintegral_exp_neg_mul_le_setLIntegral_measure_lt
    (f := fun x ↦ dist x y ^ 2 / (4 * t)) (.of_forall fun x ↦ by positivity) one_pos

/-- **Comparison of Gaussian areas.** If `μ (B_R(x)) ≤ c ν (B_R(y))` for every radius `R > 0`, then
the Gaussian areas of `μ` about `x` are at most `c` times those of `ν` about `y`, at every time
`t > 0`. The two measures may live on different spaces: open sets must be measurable on the space
of `ν`, while the σ-algebra on the space of `μ` is arbitrary. -/
theorem gaussianArea_le_mul_of_measure_ball_le [OpensMeasurableSpace Y] {μ : Measure X}
    {ν : Measure Y} (k : ℕ) {x : X} {y : Y} {c : ℝ≥0∞}
    (h : ∀ R, 0 < R → μ (ball x R) ≤ c * ν (ball y R)) {t : ℝ} (ht : 0 < t) :
    μ.gaussianArea k x t ≤ c * ν.gaussianArea k y t := by
  have hmono : Monotone fun ρ : ℝ ↦ ν (ball y ρ) :=
    fun _ _ hab ↦ measure_mono (ball_subset_ball hab)
  have hmeas : Measurable fun ρ : ℝ ↦
      ν (ball y ρ) * ENNReal.ofReal (ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t))) :=
    hmono.measurable.mul (by fun_prop)
  refine (gaussianArea_le_lintegral_measure_ball μ k x ht).trans ?_
  rw [gaussianArea_eq_lintegral_measure_ball ν k y ht, mul_left_comm, ← lintegral_const_mul c hmeas]
  refine mul_le_mul_right (setLIntegral_mono' measurableSet_Ioi fun ρ hρ ↦ ?_) _
  rw [← mul_assoc]
  gcongr
  exact h ρ hρ

end MeasureTheory.Measure
