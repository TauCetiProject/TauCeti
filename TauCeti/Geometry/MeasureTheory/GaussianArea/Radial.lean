/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Geometry.MeasureTheory.GaussianArea.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# The radial form of the Gaussian area

The weight `exp (-|x - y|² / (4t))` depends only on the distance to the centre `y`, so the Gaussian
area of a measure `μ` is determined by the masses of the balls about `y`:

`F_{y,t}(μ) = (4πt)^(-k/2) ∫₀^∞ μ (B_ρ(y)) (ρ / (2t)) exp (-ρ² / (4t)) dρ`.

The formula needs no finiteness of `μ`. It turns bounds on the masses of balls into bounds on
Gaussian areas, also between measures on different spaces.

## Main results

* `MeasureTheory.Measure.gaussianArea_eq_lintegral_measure_ball`: the radial form.
* `MeasureTheory.Measure.gaussianArea_le_mul_of_measure_ball_le`: if `μ (B_R(x)) ≤ c ν (B_R(y))`
  for every radius `R > 0`, then `F_{x,t}(μ) ≤ c F_{y,t}(ν)` for every `t > 0`.

## References

* T. H. Colding and W. P. Minicozzi II, *Generic mean curvature flow I; generic singularities*,
  Annals of Mathematics, equation (0.5).
-/

public section

open MeasureTheory Metric Real Set
open scoped ENNReal

namespace MeasureTheory.Measure

/-- For `t > 0` the Gaussian profile `ρ ↦ exp (-ρ² / (4t))` reverses the order of nonnegative
radii. -/
private lemma exp_neg_sq_div_lt_iff {t : ℝ} (ht : 0 < t) {ρ d : ℝ} (hρ : 0 ≤ ρ) (hd : 0 ≤ d) :
    exp (-(ρ ^ 2) / (4 * t)) < exp (-(d ^ 2) / (4 * t)) ↔ d < ρ := by
  rw [exp_lt_exp, div_lt_div_iff_of_pos_right (by positivity), neg_lt_neg_iff,
    sq_lt_sq₀ hd hρ]

/-- For `t > 0` the Gaussian profile maps the positive radii onto `(0, 1)`. -/
private lemma image_exp_neg_sq_div_Ioi {t : ℝ} (ht : 0 < t) :
    (fun ρ : ℝ ↦ exp (-(ρ ^ 2) / (4 * t))) '' Ioi 0 = Ioo 0 1 := by
  ext s
  constructor
  · rintro ⟨ρ, hρ, rfl⟩
    have hρ' : 0 < ρ := hρ
    exact ⟨exp_pos _, Real.exp_lt_one_iff.2 <|
      div_neg_of_neg_of_pos (neg_lt_zero.2 (pow_pos hρ' 2)) (by positivity)⟩
  · rintro ⟨hs₀, hs₁⟩
    have hlog : 0 < 4 * t * -log s := mul_pos (by positivity) (neg_pos.2 (log_neg hs₀ hs₁))
    refine ⟨√(4 * t * -log s), sqrt_pos.2 hlog, ?_⟩
    dsimp only
    rw [sq_sqrt hlog.le, ← mul_neg, neg_neg, mul_div_cancel_left₀ _ (by positivity), exp_log hs₀]

variable {X Y : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace Y]

/-- The level sets of the Gaussian weight are the balls about its centre: the substitution
`s = exp (-ρ² / (4t))` turns the integral of their masses over the levels `s > 0` into an integral
over the radii `ρ > 0`. -/
private lemma lintegral_measure_lt_exp_neg_sq_div (μ : Measure X) (y : X) {t : ℝ} (ht : 0 < t) :
    ∫⁻ s in Ioi 0, μ {x | s < exp (-(dist x y ^ 2) / (4 * t))} =
      ∫⁻ ρ in Ioi 0, μ (ball y ρ) * ENNReal.ofReal (ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t))) := by
  have hderiv (ρ : ℝ) (_ : ρ ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt (fun ρ : ℝ ↦ exp (-(ρ ^ 2) / (4 * t)))
        (-(ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t)))) (Ioi 0) ρ := by
    convert ((hasDerivAt_pow 2 ρ).fun_neg.div_const (4 * t)).exp.hasDerivWithinAt using 1
    field_simp
    ring
  have hinj : InjOn (fun ρ : ℝ ↦ exp (-(ρ ^ 2) / (4 * t))) (Ioi 0) :=
    StrictAntiOn.injOn fun a ha b hb hab ↦
      (exp_neg_sq_div_lt_iff ht (le_of_lt hb) (le_of_lt ha)).2 hab
  -- The weight is at most `1`, so only the levels in `(0, 1)` contribute.
  have hzero : ∫⁻ s in Ici 1, μ {x | s < exp (-(dist x y ^ 2) / (4 * t))} = 0 := by
    rw [setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ici fun s (hs : 1 ≤ s) ↦ ?_,
      lintegral_zero]
    have hempty : {x | s < exp (-(dist x y ^ 2) / (4 * t))} = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ (hs.trans_lt hx).not_ge <| exp_le_one_iff.2 <|
        div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) (by positivity)
    simp only [hempty, measure_empty]
  have hdisj : Disjoint (Ioo (0 : ℝ) 1) (Ici 1) := Set.disjoint_left.2 fun _ hs ↦ hs.2.not_ge
  have hlevel : ∫⁻ s in Ioi 0, μ {x | s < exp (-(dist x y ^ 2) / (4 * t))} =
      ∫⁻ s in Ioo 0 1, μ {x | s < exp (-(dist x y ^ 2) / (4 * t))} := by
    rw [← Ioo_union_Ici_eq_Ioi zero_lt_one, lintegral_union measurableSet_Ici hdisj, hzero,
      add_zero]
  rw [hlevel, ← image_exp_neg_sq_div_Ioi ht,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
  have hball : {x | exp (-(ρ ^ 2) / (4 * t)) < exp (-(dist x y ^ 2) / (4 * t))} = ball y ρ :=
    Set.ext fun x ↦ exp_neg_sq_div_lt_iff ht hρ.le dist_nonneg
  have hweight : 0 < ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t)) := by positivity
  simp only [hball, abs_neg, abs_of_pos hweight]
  exact mul_comm _ _

/-- **The radial form of the Gaussian area.** For `t > 0` the Gaussian area of `μ` about `y` is the
integral of the masses of the balls about `y` against the density
`(4πt)^(-k/2) (ρ / (2t)) exp (-ρ² / (4t))`. The measure `μ` may be infinite. -/
theorem gaussianArea_eq_lintegral_measure_ball [OpensMeasurableSpace X] (μ : Measure X) (k : ℕ)
    (y : X) {t : ℝ} (ht : 0 < t) :
    μ.gaussianArea k y t = ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2)) *
      ∫⁻ ρ in Ioi 0, μ (ball y ρ) * ENNReal.ofReal (ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t))) := by
  have hcont : Continuous fun x : X ↦ exp (-(dist x y ^ 2) / (4 * t)) := by fun_prop
  rw [gaussianArea_def, lintegral_eq_lintegral_meas_lt μ (.of_forall fun _ ↦ (exp_pos _).le)
    hcont.measurable.aemeasurable, lintegral_measure_lt_exp_neg_sq_div μ y ht]

/-- The upper bound in the radial form of the Gaussian area holds without any relation between the
measurable sets and the topology. -/
theorem gaussianArea_le_lintegral_measure_ball (μ : Measure X) (k : ℕ) (y : X) {t : ℝ}
    (ht : 0 < t) :
    μ.gaussianArea k y t ≤ ENNReal.ofReal ((4 * π * t) ^ (-(k : ℝ) / 2)) *
      ∫⁻ ρ in Ioi 0, μ (ball y ρ) * ENNReal.ofReal (ρ / (2 * t) * exp (-(ρ ^ 2) / (4 * t))) := by
  rw [gaussianArea_def, ← lintegral_measure_lt_exp_neg_sq_div μ y ht]
  exact mul_le_mul_right (TauCeti.lintegral_ofReal_le_lintegral_measure_lt μ _) _

/-- **Comparison of Gaussian areas.** If the ball of each radius `R > 0` about `x` has at most `c`
times the `ν`-mass of the ball of radius `R` about `y`, then the Gaussian areas about `x` are at
most `c` times those of `ν` about `y`. The two measures may live on different spaces. -/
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
