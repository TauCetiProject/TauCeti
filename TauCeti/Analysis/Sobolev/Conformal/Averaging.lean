/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.W1p

/-!
# Averaging over the balls of a conformal metric of bounded geometry

Let `ρ` be a conformal weight of bounded geometry on an open set `U` of the plane: for
constants `c > 0` and `C`, the ball `B(z)` of radius `c / √(ρ z)` about a point `z` of `U` lies in
`U`, and `ρ` stays within the factor `C` of `ρ z` on it
(`TauCeti.ConformalSobolev.HasBoundedGeometry`). In the metric `ρ (ds² + dt²)` these balls have
comparable radii and areas. So the integral of a nonnegative
function against the area measure `μ = ρ ds dt` is comparable with the integral over `z` of its
integrals over the balls `B(z)`:

`∫ g dμ ≤ A ∫ (∫_{B'(z)} g dμ) dμ(z)` and `∫ (∫_{B(z)} g dμ) dμ(z) ≤ A ∫ g dμ`,

where `B'(z)` is the ball of half the radius. This is how an estimate over the balls `B(z)`, with a
constant independent of `z`, is summed to an estimate over `U`, in place of a locally finite cover
by such balls.

The proof is Tonelli's theorem and a bound for the area of the set of centres `z` of the balls
containing a given point `x`: this set contains the ball of radius `c / (2 √C √(ρ x))` about `x`,
and lies in the ball of radius `c √C / √(ρ x)`, on its part where `ρ ≤ C ρ x`.

## Main results

* `TauCeti.ConformalSobolev.exists_lintegral_le_mul_lintegral_lintegral_ball`: the integral is
  controlled by the averages over the balls of half the radius.
* `TauCeti.ConformalSobolev.exists_lintegral_lintegral_ball_le`: the averages over the balls are
  controlled by the integral.
* `TauCeti.ConformalSobolev.IsWeight.aemeasurable_lintegral_ball`: the integrals over the balls
  depend measurably on the centre.
* `TauCeti.ConformalSobolev.IsWeight.one_le_of_ball`: the constant of bounded geometry is at least
  `1`.
-/

public section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {c C : ℝ}

/-- The Lebesgue measure of a ball of `ℝ × ℝ`, a square of side twice the radius. -/
private theorem volume_ball_prod (x : ℝ × ℝ) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal (2 * r) * ENNReal.ofReal (2 * r) := by
  rw [← ball_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_ball,
    Real.volume_ball]

/-- The set of pairs `(z, x)` with `x` in the ball of radius `c / √(ρ z)` about `z` is null
measurable for the area measure. -/
private theorem nullMeasurableSet_mem_ball (hρ : IsWeight U ρ) (c : ℝ) :
    NullMeasurableSet {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2 ∈ ball q.1 (c / √(ρ q.1))}
      ((areaMeasure U ρ).prod (areaMeasure U ρ)) := by
  simp only [mem_ball]
  exact nullMeasurableSet_lt (by fun_prop)
    (Real.continuous_sqrt.measurable.comp_aemeasurable hρ.aemeasurable.comp_fst |>.const_div c)

/-- Tonelli's theorem for the integrals over the balls of radius `c / √(ρ z)`. -/
private theorem lintegral_lintegral_ball_eq (hρ : IsWeight U ρ) (c : ℝ) {g : ℝ × ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (areaMeasure U ρ)) :
    ∫⁻ z, ∫⁻ x in ball z (c / √(ρ z)), g x ∂areaMeasure U ρ ∂areaMeasure U ρ =
      ∫⁻ x, g x * areaMeasure U ρ {z | x ∈ ball z (c / √(ρ z))} ∂areaMeasure U ρ := by
  have h (z : ℝ × ℝ) : ∫⁻ x in ball z (c / √(ρ z)), g x ∂areaMeasure U ρ =
      ∫⁻ x, {q : (ℝ × ℝ) × (ℝ × ℝ) | q.2 ∈ ball q.1 (c / √(ρ q.1))}.indicator
        (fun q ↦ g q.2) (z, x) ∂areaMeasure U ρ := by
    rw [← lintegral_indicator measurableSet_ball]
    rfl
  simp_rw [h]
  rw [lintegral_lintegral_swap (f := fun z x ↦ {q : (ℝ × ℝ) × (ℝ × ℝ) |
    q.2 ∈ ball q.1 (c / √(ρ q.1))}.indicator (fun q ↦ g q.2) (z, x))
    (hg.comp_snd.indicator₀ (nullMeasurableSet_mem_ball hρ c))]
  refine lintegral_congr fun x ↦ ?_
  have hms : NullMeasurableSet {z | x ∈ ball z (c / √(ρ z))} (areaMeasure U ρ) := by
    simp only [mem_ball]
    exact nullMeasurableSet_lt (by fun_prop)
      ((Real.continuous_sqrt.measurable.comp_aemeasurable hρ.aemeasurable).const_div c)
  rw [← lintegral_indicator_const₀ hms]
  rfl

/-- The integral of a measurable function over the ball of radius `c / √(ρ z)` about `z` depends
measurably on `z`. -/
theorem IsWeight.aemeasurable_lintegral_ball (hρ : IsWeight U ρ) (c : ℝ) {g : ℝ × ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (areaMeasure U ρ)) :
    AEMeasurable (fun z ↦ ∫⁻ x in ball z (c / √(ρ z)), g x ∂areaMeasure U ρ)
      (areaMeasure U ρ) := by
  simp_rw [← lintegral_indicator measurableSet_ball]
  exact (hg.comp_snd.indicator₀ (nullMeasurableSet_mem_ball hρ c)).lintegral_prod_right'

/-- If `ρ` stays within the factor `C` of its value at the centre on balls about the points of `U`,
then `C` is at least `1`. -/
theorem IsWeight.one_le_of_ball (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    {x : ℝ × ℝ} (hx : x ∈ U) : 1 ≤ C := by
  have hpos := hρ.pos x hx
  have h := (hC x hx x (mem_ball_self (div_pos hc (Real.sqrt_pos.2 hpos)))).2.1
  nlinarith

/-- The set of centres of balls of half the radius containing `x` has area bounded below. -/
private theorem ofReal_le_areaMeasure_setOf_mem_ball (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    {x : ℝ × ℝ} (hx : x ∈ U) :
    ENNReal.ofReal (c ^ 2 / C ^ 2) ≤ areaMeasure U ρ {z | x ∈ ball z (c / 2 / √(ρ z))} := by
  have hC1 := hρ.one_le_of_ball hc hC hx
  have hC0 : 0 < C := one_pos.trans_le hC1
  have hpos := hρ.pos x hx
  have hs := Real.sqrt_pos.2 hpos
  have _ := Real.sqrt_pos.2 (mul_pos hC0 hpos)
  set t := c / 2 / √(C * ρ x)
  have ht : t ≤ c / √(ρ x) := by
    refine div_le_div₀ hc.le (by linarith) hs (Real.sqrt_le_sqrt (by nlinarith))
  have hsub : ball x t ⊆ {z | x ∈ ball z (c / 2 / √(ρ z))} := fun z hz ↦ by
    obtain ⟨hzU, h₁, -⟩ := hC x hx z (ball_subset_ball ht hz)
    exact mem_ball_comm.1 (ball_subset_ball (div_le_div_of_nonneg_left (by positivity)
      (Real.sqrt_pos.2 (hρ.pos z hzU)) (Real.sqrt_le_sqrt h₁)) hz)
  refine le_trans ?_ (measure_mono hsub)
  have hBU : ball x t ∩ U = ball x t := inter_eq_left.2 fun y hy ↦
    (hC x hx y (ball_subset_ball ht hy)).1
  rw [areaMeasure_apply measurableSet_ball, hBU]
  calc ENNReal.ofReal (c ^ 2 / C ^ 2) = ENNReal.ofReal (ρ x / C) * volume (ball x t) := by
        rw [volume_ball_prod, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have : √(C * ρ x) ^ 2 = C * ρ x := Real.sq_sqrt (by positivity)
        simp only [t]
        field_simp
        rw [this]
    _ = ∫⁻ _ in ball x t, ENNReal.ofReal (ρ x / C) := (setLIntegral_const _ _).symm
    _ ≤ _ := setLIntegral_mono' measurableSet_ball fun y hy ↦ ENNReal.ofReal_le_ofReal
        ((div_le_iff₀' hC0).2 (hC x hx y (ball_subset_ball ht hy)).2.2)

/-- The set of centres of balls containing `x` has area bounded above. -/
private theorem areaMeasure_setOf_mem_ball_le (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y)
    {x : ℝ × ℝ} (hx : x ∈ U) :
    areaMeasure U ρ {z | x ∈ ball z (c / √(ρ z))} ≤ ENNReal.ofReal (4 * c ^ 2 * C ^ 2) := by
  have hC0 : 0 < C := one_pos.trans_le (hρ.one_le_of_ball hc hC hx)
  have hpos := hρ.pos x hx
  have hs := Real.sqrt_pos.2 hpos
  set t := c * √C / √(ρ x)
  set K := ball x t ∩ (U \ (U ∩ ρ ⁻¹' Ioi (C * ρ x)))
  have hK : MeasurableSet K := measurableSet_ball.inter (hρ.isOpen.measurableSet.diff
    (hρ.continuousOn.isOpen_inter_preimage hρ.isOpen isOpen_Ioi).measurableSet)
  have hsub : {z | x ∈ ball z (c / √(ρ z))} ≤ᵐ[areaMeasure U ρ] K := by
    filter_upwards [ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet] with z hzU hz
    obtain ⟨-, h₁, h₂⟩ := hC z hzU x hz
    have hz' := Real.sqrt_pos.2 (hρ.pos z hzU)
    refine ⟨mem_ball_comm.1 (ball_subset_ball ?_ hz), hzU, fun h ↦ h.2.not_ge h₂⟩
    rw [div_le_div_iff₀ hz' hs, mul_assoc, ← Real.sqrt_mul hC0.le]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h₁) hc.le
  refine (measure_mono_ae hsub).trans ?_
  calc areaMeasure U ρ K = (areaMeasure U ρ).restrict K univ := by simp
    _ ≤ ENNReal.ofReal (C * ρ x) * volume (ball x t) := by
        rw [Measure.restrict_apply_univ, ← Measure.restrict_apply_self]
        exact (restrict_areaMeasure_le_smul_volume hK (fun y hy ↦ not_lt.1 fun h ↦
          hy.2.2 ⟨hy.2.1, h⟩) K).trans (mul_le_mul_right (measure_mono inter_subset_left) _)
    _ = _ := by
        rw [volume_ball_prod, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        have h₁ : √(ρ x) ^ 2 = ρ x := Real.sq_sqrt hpos.le
        have h₂ : √C ^ 2 = C := Real.sq_sqrt hC0.le
        simp only [t]
        field_simp
        rw [h₁, h₂]
        ring

/-- **The integral is controlled by averages over balls.** Let `ρ` be a weight on `U` such that for
some `c > 0` and `C` the ball of radius `c / √(ρ z)` about every point `z` of `U` lies in `U` and
`ρ` stays within the factor `C` of `ρ z` on it. Then there is a constant `A` such that the integral
of a nonnegative function for the area measure is at most `A` times the integral over `z` of its
integrals over the balls of radius `c / 2 / √(ρ z)`. -/
theorem exists_lintegral_le_mul_lintegral_lintegral_ball (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ g : ℝ × ℝ → ℝ≥0∞, AEMeasurable g (areaMeasure U ρ) →
      ∫⁻ x, g x ∂areaMeasure U ρ ≤
        A * ∫⁻ z, ∫⁻ x in ball z (c / 2 / √(ρ z)), g x ∂areaMeasure U ρ ∂areaMeasure U ρ := by
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨1, ENNReal.one_ne_top, fun g _ ↦ by simp [areaMeasure_def]⟩
  have hC0 : 0 < C := one_pos.trans_le (hρ.one_le_of_ball hc hC hx₀)
  have hpos : ENNReal.ofReal (c ^ 2 / C ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  refine ⟨(ENNReal.ofReal (c ^ 2 / C ^ 2))⁻¹, ENNReal.inv_ne_top.2 hpos, fun g hg ↦ ?_⟩
  rw [lintegral_lintegral_ball_eq hρ _ hg, ← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hpos)]
  refine lintegral_mono_ae ((ae_areaMeasure_mem hρ.isOpen.measurableSet).mono fun x hx ↦ ?_)
  calc g x = (ENNReal.ofReal (c ^ 2 / C ^ 2))⁻¹ * (g x * ENNReal.ofReal (c ^ 2 / C ^ 2)) := by
        rw [mul_left_comm, ENNReal.inv_mul_cancel hpos ENNReal.ofReal_ne_top, mul_one]
    _ ≤ _ := by
        gcongr
        exact ofReal_le_areaMeasure_setOf_mem_ball hρ hc hC hx

/-- **Averages over balls are controlled by the integral.** Let `ρ` be a weight on `U` such that for
some `c > 0` and `C` the ball of radius `c / √(ρ z)` about every point `z` of `U` lies in `U` and
`ρ` stays within the factor `C` of `ρ z` on it. Then the integral over `z`, for the area measure, of
the integrals of a nonnegative function over these balls, is at most a constant times its
integral. -/
theorem exists_lintegral_lintegral_ball_le (hρ : IsWeight U ρ) (hc : 0 < c)
    (hC : ∀ z ∈ U, ∀ y ∈ ball z (c / √(ρ z)), y ∈ U ∧ ρ y ≤ C * ρ z ∧ ρ z ≤ C * ρ y) :
    ∃ A : ℝ≥0∞, A ≠ ∞ ∧ ∀ g : ℝ × ℝ → ℝ≥0∞, AEMeasurable g (areaMeasure U ρ) →
      ∫⁻ z, ∫⁻ x in ball z (c / √(ρ z)), g x ∂areaMeasure U ρ ∂areaMeasure U ρ ≤
        A * ∫⁻ x, g x ∂areaMeasure U ρ := by
  refine ⟨ENNReal.ofReal (4 * c ^ 2 * C ^ 2), ENNReal.ofReal_ne_top, fun g hg ↦ ?_⟩
  rw [lintegral_lintegral_ball_eq hρ _ hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((ae_areaMeasure_mem hρ.isOpen.measurableSet).mono fun x hx ↦ ?_)
  rw [mul_comm]
  gcongr
  exact areaMeasure_setOf_mem_ball_le hρ hc hC hx

end TauCeti.ConformalSobolev
