/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.PointProcess.SummaryStatistics.CircleFraction
import TauCeti.Probability.Distributions.Uniform.Sphere.Rotation

/-!
# Ripley's edge correction

A point process is observed in a window `W ⊆ ℝ²`. In the isotropic edge correction of Ripley's
estimator of the `K`-function, the pair `(x, y)` of points of `W` has the weight
`ripleyWeight W x y`, the reciprocal of the fraction of the circle through `y` about `x` that lies
in `W`. The weight is `0` where this fraction vanishes.

The weight compensates for the unobserved part of the circle: for a rotation-invariant measure `ν`
on `ℝ²`, the integral of `1_W(x + h) ripleyWeight W x (x + h)` over `0 < ‖h‖ < t` is the measure of
the part of this punctured disc on which the circle fraction of radius `‖h‖` is positive. If all
circles about `x` of radius `r ∈ (0, t)` meet `W` in a set of angles of positive measure, this is
the measure of the whole punctured disc. It follows that if this holds for all points `x` of a
window `W` of positive finite area, then for `n` independent uniform points of `W` the mean of
`|W| / n²` times the sum of the weights over the ordered pairs of points at distance in `(0, t)` is
`π t² (n - 1) / n`. This is the mean of Ripley's estimator of `K(t)` for a homogeneous Poisson
process given that it has `n` points in `W`. Without the condition on the circles the mean can be
smaller; a formula for all `t` is given as well.

## Main definitions

* `TauCeti.ripleyWeight W x y`: Ripley's weight of the pair `(x, y)`, as an element of `ℝ≥0∞`.

## Main statements

* `TauCeti.ripleyWeight_self`, `TauCeti.ripleyWeight_eq_zero_iff`,
  `TauCeti.ripleyWeight_mul_circleFraction`, `TauCeti.measurable_ripleyWeight`: basic properties.
* `TauCeti.setLIntegral_ball_diff_singleton_indicator_ripleyWeight`: for a rotation-invariant
  s-finite measure, the integral of the weight over a punctured open disc of radius `t`.
* `TauCeti.setLIntegral_ball_diff_singleton_indicator_ripleyWeight_of_pos`: this is the measure of
  the punctured disc if the circle fractions about `x` are positive for the radii in `(0, t)`.
* `TauCeti.setLIntegral_inter_ball_ripleyWeight`,
  `TauCeti.setLIntegral_inter_ball_ripleyWeight_of_pos`: the integral of the weight over
  `W ∩ B(x, t)`, which is `π t²` under this condition.
* `TauCeti.lintegral_sum_ripleyWeight_uniform`,
  `TauCeti.lintegral_sum_ripleyWeight_uniform_of_pos`: the mean of the weighted pair count of `n`
  independent uniform points of `W`, for all `t` and under this condition.

## References

* B. D. Ripley, *Modelling spatial patterns*, J. Roy. Statist. Soc. Ser. B 39 (1977), 172-212,
  §6, p. 180.
* S. N. Chiu, D. Stoyan, W. S. Kendall and J. Mecke, *Stochastic Geometry and its Applications*,
  3rd ed., Wiley, 2013, p. 149.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

variable {W : Set (EuclideanSpace ℝ (Fin 2))} {x y : EuclideanSpace ℝ (Fin 2)} {t : ℝ}

open Classical in
/-- **Ripley's weight** of the pair `(x, y)` for the window `W ⊆ ℝ²`: the reciprocal of the
fraction of the circle through `y` about `x` that lies in `W`, and `0` where this fraction is
`0`. -/
def ripleyWeight (W : Set (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  if circleFraction W x (dist x y) = 0 then 0 else (circleFraction W x (dist x y))⁻¹

open Classical in
theorem ripleyWeight_def (W : Set (EuclideanSpace ℝ (Fin 2))) (x y : EuclideanSpace ℝ (Fin 2)) :
    ripleyWeight W x y =
      if circleFraction W x (dist x y) = 0 then 0 else (circleFraction W x (dist x y))⁻¹ := (rfl)

/-- Ripley's weight vanishes exactly where the circle fraction does. -/
@[simp]
theorem ripleyWeight_eq_zero_iff :
    ripleyWeight W x y = 0 ↔ circleFraction W x (dist x y) = 0 := by
  simp [ripleyWeight_def]

/-- Where the circle fraction is not `0`, Ripley's weight is its reciprocal. -/
theorem ripleyWeight_eq_inv (h : circleFraction W x (dist x y) ≠ 0) :
    ripleyWeight W x y = (circleFraction W x (dist x y))⁻¹ := by
  rw [ripleyWeight_def, ite_eq_right h]

/-- Ripley's weight of the pair `(x, x)` is `1` for a point `x` of the window. -/
@[simp]
theorem ripleyWeight_self (hx : x ∈ W) : ripleyWeight W x x = 1 := by
  simp [ripleyWeight_def, circleFraction_zero_right hx]

open Classical in
/-- Ripley's weight cancels the circle fraction where the latter is not `0`. -/
theorem ripleyWeight_mul_circleFraction (W : Set (EuclideanSpace ℝ (Fin 2)))
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ripleyWeight W x y * circleFraction W x (dist x y) =
      if circleFraction W x (dist x y) = 0 then 0 else 1 := by
  split_ifs with h
  · rw [h, mul_zero]
  · rw [ripleyWeight_eq_inv h, ENNReal.inv_mul_cancel h (circleFraction_ne_top _ _ _)]

/-- For a measurable window, Ripley's weight is a measurable function of the pair of points. -/
theorem measurable_ripleyWeight (hW : MeasurableSet W) :
    Measurable (Function.uncurry (ripleyWeight W)) := by
  classical
  have h : Measurable fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
      circleFraction W p.1 (dist p.1 p.2) :=
    (measurable_circleFraction hW).comp
      (f := fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (p.1, dist p.1 p.2))
      (by fun_prop)
  exact Measurable.ite (h (measurableSet_singleton 0)) measurable_const h.inv

section RotationInvariant

variable {ν : Measure (EuclideanSpace ℝ (Fin 2))} [SFinite ν]

/-- **Ripley's weight compensates for the part of the circles outside the window.** Let `ν` be an
s-finite measure on `ℝ²` that is invariant under all linear isometries, `W` a measurable window
and `x` a point. The integral of `1_W(x + h) ripleyWeight W x (x + h)` over `0 < ‖h‖ < t` is the
measure of the set of those `h` for which the circle of radius `‖h‖` about `x` has a positive
fraction in `W`. -/
theorem setLIntegral_ball_diff_singleton_indicator_ripleyWeight
    (hν : ∀ f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ν.map f = ν)
    (hW : MeasurableSet W) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∫⁻ h in ball 0 t \ {0}, W.indicator (ripleyWeight W x) (x + h) ∂ν =
      ν {h | h ∈ ball 0 t \ {0} ∧ circleFraction W x ‖h‖ ≠ 0} := by
  classical
  have hF : Measurable fun h : EuclideanSpace ℝ (Fin 2) ↦ circleFraction W x ‖h‖ :=
    (measurable_circleFraction hW).comp (f := fun h ↦ (x, ‖h‖)) (by fun_prop)
  have hw : Measurable (ripleyWeight W x) :=
    (measurable_ripleyWeight hW).comp (f := fun y ↦ (x, y)) (by fun_prop)
  have hwx : Measurable fun h ↦ W.indicator (ripleyWeight W x) (x + h) :=
    (hw.indicator hW).comp (measurable_const_add x)
  have hB : MeasurableSet (ball 0 t \ {0} : Set (EuclideanSpace ℝ (Fin 2))) :=
    measurableSet_ball.diff (measurableSet_singleton 0)
  have hS : MeasurableSet {h : EuclideanSpace ℝ (Fin 2) |
      h ∈ ball 0 t \ {0} ∧ circleFraction W x ‖h‖ ≠ 0} :=
    hB.inter (hF (measurableSet_singleton 0).compl)
  rw [← lintegral_indicator hB, ← lintegral_indicator_one hS,
    ← Probability.lintegral_lintegral_norm_smul_uniformSphereMeasure hν (hwx.indicator hB)]
  refine lintegral_congr fun h ↦ ?_
  -- on the circle of radius `‖h‖` the weight is constant, and its product with the circle fraction
  -- is `0` or `1`
  have hu : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖‖h‖ • (u : EuclideanSpace ℝ (Fin 2))‖ = ‖h‖ := fun u ↦ by simp [norm_smul]
  have huB : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      ‖h‖ • (u : EuclideanSpace ℝ (Fin 2)) ∈ ball 0 t \ {0} ↔ h ∈ ball 0 t \ {0} := fun u ↦ by
    simp only [mem_sdiff, mem_ball_zero_iff, mem_singleton_iff, ← norm_eq_zero (a := h),
      ← norm_eq_zero (a := ‖h‖ • (u : EuclideanSpace ℝ (Fin 2))), hu]
  have hc : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      (ball 0 t \ {0}).indicator (fun h ↦ W.indicator (ripleyWeight W x) (x + h))
          (‖h‖ • (u : EuclideanSpace ℝ (Fin 2))) =
        (ball 0 t \ {0}).indicator 1 h * ripleyWeight W x (x + h) *
          {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
            x + ‖h‖ • (u : EuclideanSpace ℝ (Fin 2)) ∈ W}.indicator 1 u := fun u ↦ by
    simp only [indicator_apply, huB, hu, mem_ofPred_eq, ripleyWeight_def, dist_self_add_right]
    split_ifs <;> simp
  have hm := ripleyWeight_mul_circleFraction W x (x + h)
  rw [dist_self_add_right] at hm
  have hsm : MeasurableSet {u : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 |
      x + ‖h‖ • (u : EuclideanSpace ℝ (Fin 2)) ∈ W} := hW.preimage (by fun_prop)
  simp only [hc]
  rw [lintegral_const_mul _ (measurable_one.indicator hsm), lintegral_indicator_one hsm,
    ← circleFraction_eq_uniformSphereMeasure, mul_assoc, hm]
  simp only [indicator_apply, mem_ofPred_eq, Pi.one_apply, ne_eq, ite_and, ite_not, ite_mul,
    one_mul, zero_mul]

/-- **Ripley's edge correction is exact below the threshold.** Let `ν` be an s-finite measure on
`ℝ²` that is invariant under all linear isometries and `W` a measurable window. If every circle
about `x` of radius `r ∈ (0, t)` has a positive fraction in `W`, then the integral of
`1_W(x + h) ripleyWeight W x (x + h)` over `0 < ‖h‖ < t` is `ν(B(0, t) \ {0})`. -/
theorem setLIntegral_ball_diff_singleton_indicator_ripleyWeight_of_pos
    (hν : ∀ f : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ν.map f = ν)
    (hW : MeasurableSet W) (hx : ∀ r ∈ Ioo 0 t, 0 < circleFraction W x r) :
    ∫⁻ h in ball 0 t \ {0}, W.indicator (ripleyWeight W x) (x + h) ∂ν = ν (ball 0 t \ {0}) := by
  rw [setLIntegral_ball_diff_singleton_indicator_ripleyWeight hν hW x]
  congr 1 with h
  exact and_iff_left_of_imp fun hh ↦
    (hx _ ⟨norm_pos_iff.2 hh.2, mem_ball_zero_iff.1 hh.1⟩).ne'

end RotationInvariant

/-- The integral of Ripley's weight over the points of a measurable window `W` at distance less
than `t` from `x` is the area of the set of `h` with `‖h‖ < t` for which the circle of radius `‖h‖`
about `x` has a positive fraction in `W`. -/
theorem setLIntegral_inter_ball_ripleyWeight (hW : MeasurableSet W)
    (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    ∫⁻ y in W ∩ ball x t, ripleyWeight W x y =
      volume {h : EuclideanSpace ℝ (Fin 2) | ‖h‖ < t ∧ circleFraction W x ‖h‖ ≠ 0} := by
  have h := setLIntegral_ball_diff_singleton_indicator_ripleyWeight (ν := volume)
    (fun f ↦ f.measurePreserving.map_eq) hW x t
  have hset : {h : EuclideanSpace ℝ (Fin 2) | h ∈ ball 0 t \ {0} ∧ circleFraction W x ‖h‖ ≠ 0} =
      {h | ‖h‖ < t ∧ circleFraction W x ‖h‖ ≠ 0} \ {0} := by
    ext h
    simp [and_right_comm]
  rw [hset, measure_sdiff_null (measure_singleton 0),
    setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton 0))] at h
  rw [← h, ← setLIntegral_indicator hW,
    ← (measurePreserving_add_left volume x).setLIntegral_comp_preimage_emb
      (measurableEmbedding_addLeft x)]
  congr 2
  ext h
  simp [dist_eq_norm]

/-- If every circle about `x` of radius `r ∈ (0, t)` has a positive fraction in the measurable
window `W`, then for `t ≥ 0` the integral of Ripley's weight over the points of `W` at distance
less than `t` from `x` is `π t²`. -/
theorem setLIntegral_inter_ball_ripleyWeight_of_pos (hW : MeasurableSet W) (ht : 0 ≤ t)
    (hx : ∀ r ∈ Ioo 0 t, 0 < circleFraction W x r) :
    ∫⁻ y in W ∩ ball x t, ripleyWeight W x y = ENNReal.ofReal (Real.pi * t ^ 2) := by
  have hae : {h : EuclideanSpace ℝ (Fin 2) | ‖h‖ < t ∧ circleFraction W x ‖h‖ ≠ 0} =ᵐ[volume]
      ball 0 t := by
    refine Filter.eventuallyEqSet_iff.2 ?_
    filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin 2))] with h hh
    refine (and_iff_left_of_imp fun hht ↦ ?_).trans mem_ball_zero_iff.symm
    exact (hx _ ⟨norm_pos_iff.2 hh, hht⟩).ne'
  rw [setLIntegral_inter_ball_ripleyWeight hW, measure_congr hae,
    EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_mul Real.pi_pos.le,
    ENNReal.ofReal_pow ht, mul_comm]

/-- **The mean of Ripley's weighted pair count for uniform points.** For `n` independent uniform
points `u₁, …, uₙ` of a measurable window `W`, the mean of `|W| / n²` times the sum of
`ripleyWeight W uᵢ uⱼ` over the ordered pairs `i ≠ j` with `0 < |uᵢ - uⱼ| < t` is
`(n - 1) / n` times the mean over `x ∈ W` of the area of the set of `h` with `‖h‖ < t` for which
the circle of radius `‖h‖` about `x` has a positive fraction in `W`.

If `W` has measure `0` or `∞`, the uniform law is read as the measure `0`, and the two sides are
`0`. -/
theorem lintegral_sum_ripleyWeight_uniform (hW : MeasurableSet W) (t : ℝ) (n : ℕ) :
    ∫⁻ u, volume W / n ^ 2 * ∑ i, ∑ j ∈ {i}ᶜ,
        {y | 0 < dist (u i) y ∧ dist (u i) y < t}.indicator (ripleyWeight W (u i)) (u j)
        ∂(Measure.pi fun _ : Fin n ↦ (volume W)⁻¹ • volume.restrict W) =
      (n - 1) / n * ((volume W)⁻¹ * ∫⁻ x in W,
        volume {h : EuclideanSpace ℝ (Fin 2) | ‖h‖ < t ∧ circleFraction W x ‖h‖ ≠ 0}) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by_cases hW' : volume W = 0 ∨ volume W = ∞
  · have hμ : (volume W)⁻¹ • volume.restrict W = 0 := by
      rcases hW' with h | h
      · rw [Measure.restrict_eq_zero.2 h, smul_zero]
      · rw [h, ENNReal.inv_top, zero_smul]
    have hpi : Measure.pi (fun _ : Fin n ↦ (volume W)⁻¹ • volume.restrict W) = 0 := by
      rw [hμ, ← Measure.measure_univ_eq_zero, Measure.pi_univ]
      simp [hn.ne']
    rw [hpi, lintegral_zero_measure, ← smul_eq_mul (volume W)⁻¹, ← lintegral_smul_measure, hμ,
      lintegral_zero_measure, mul_zero]
  obtain ⟨hW₀, hW₁⟩ := not_or.1 hW'
  have hprob : IsProbabilityMeasure ((volume W)⁻¹ • volume.restrict W) :=
    ⟨by simp [ENNReal.inv_mul_cancel hW₀ hW₁]⟩
  have hmeas : Measurable (Function.uncurry fun x : EuclideanSpace ℝ (Fin 2) ↦
      {y | 0 < dist x y ∧ dist x y < t}.indicator (ripleyWeight W x)) :=
    (measurable_ripleyWeight hW).indicator
      (s := {p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) |
        0 < dist p.1 p.2 ∧ dist p.1 p.2 < t})
      ((measurableSet_lt measurable_const measurable_dist).inter
        (measurableSet_lt measurable_dist measurable_const))
  -- the condition `0 < |x - y|` excludes a null set of `y`
  have hinner : ∀ x, ∫⁻ y in W, {y | 0 < dist x y ∧ dist x y < t}.indicator (ripleyWeight W x) y =
      volume {h : EuclideanSpace ℝ (Fin 2) | ‖h‖ < t ∧ circleFraction W x ‖h‖ ≠ 0} := fun x ↦ by
    rw [← setLIntegral_inter_ball_ripleyWeight hW, inter_comm,
      ← setLIntegral_indicator measurableSet_ball]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume x)] with y hy
    refine indicator_eq_indicator ?_ rfl
    simp [dist_pos, hy.symm, dist_comm y x]
  have hn₀ : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  rw [lintegral_const_mul' _ _ (ENNReal.div_ne_top hW₁ (pow_ne_zero 2 hn₀)),
    lintegral_pi_sum_sum_compl_singleton _ hmeas, Fintype.card_fin]
  simp only [lintegral_smul_measure, hinner, smul_eq_mul]
  rw [lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 hW₀)]
  set A := ∫⁻ x in W,
    volume {h : EuclideanSpace ℝ (Fin 2) | ‖h‖ < t ∧ circleFraction W x ‖h‖ ≠ 0}
  calc volume W / n ^ 2 * (n * (n - 1) * ((volume W)⁻¹ * ((volume W)⁻¹ * A)))
      = (volume W * (volume W)⁻¹) * (n * (n : ℝ≥0∞)⁻¹) *
          ((n - 1) * (n : ℝ≥0∞)⁻¹ * ((volume W)⁻¹ * A)) := by
        rw [div_eq_mul_inv, ENNReal.inv_pow, sq]
        ring
    _ = (n - 1) / n * ((volume W)⁻¹ * A) := by
        rw [ENNReal.mul_inv_cancel hW₀ hW₁, ENNReal.mul_inv_cancel hn₀ (ENNReal.natCast_ne_top n),
          one_mul, one_mul, ← div_eq_mul_inv]

/-- **Ripley's conditional mean.** Let `W` be a measurable window of positive finite area and
`t ≥ 0` such that every circle of radius `r ∈ (0, t)` about a point of `W` has a positive fraction
in `W`. For `n` independent uniform points `u₁, …, uₙ` of `W`, the mean of `|W| / n²` times the sum
of `ripleyWeight W uᵢ uⱼ` over the ordered pairs `i ≠ j` with `0 < |uᵢ - uⱼ| < t` is
`π t² (n - 1) / n`. For `n = 0` both sides are `0`. -/
theorem lintegral_sum_ripleyWeight_uniform_of_pos (hW : MeasurableSet W) (hW₀ : volume W ≠ 0)
    (hW₁ : volume W ≠ ∞) (ht : 0 ≤ t)
    (hcorr : ∀ x ∈ W, ∀ r ∈ Ioo 0 t, 0 < circleFraction W x r) (n : ℕ) :
    ∫⁻ u, volume W / n ^ 2 * ∑ i, ∑ j ∈ {i}ᶜ,
        {y | 0 < dist (u i) y ∧ dist (u i) y < t}.indicator (ripleyWeight W (u i)) (u j)
        ∂(Measure.pi fun _ : Fin n ↦ (volume W)⁻¹ • volume.restrict W) =
      ENNReal.ofReal (Real.pi * t ^ 2 * (n - 1) / n) := by
  have hmean : ∫⁻ x in W,
      volume {h : EuclideanSpace ℝ (Fin 2) | ‖h‖ < t ∧ circleFraction W x ‖h‖ ≠ 0} =
        ENNReal.ofReal (Real.pi * t ^ 2) * volume W := by
    rw [← setLIntegral_const]
    refine setLIntegral_congr_fun hW fun x hx ↦ ?_
    rw [← setLIntegral_inter_ball_ripleyWeight hW,
      setLIntegral_inter_ball_ripleyWeight_of_pos hW ht (hcorr x hx)]
  rw [lintegral_sum_ripleyWeight_uniform hW, hmean, mul_left_comm (volume W)⁻¹,
    ENNReal.inv_mul_cancel hW₀ hW₁, mul_one]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · have hn' : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
    rw [mul_div_assoc, mul_comm (Real.pi * t ^ 2),
      ENNReal.ofReal_mul (div_nonneg (sub_nonneg.2 hn') (by positivity)),
      ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_sub _ zero_le_one,
      ENNReal.ofReal_one, ENNReal.ofReal_natCast]

end TauCeti
