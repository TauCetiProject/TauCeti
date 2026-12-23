/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Prod
public import TauCeti.Probability.Moments.Covariance.Basic
import TauCeti.MeasureTheory.Integral.LayerCake

/-!
# Hoeffding's covariance identity

The integral of the joint distribution function minus the product of the marginal
distribution functions measures covariance. In particular, pointwise bounds on joint
distribution functions give bounds on covariance for fixed margins.

We use the signed layer-cake representation anchored at zero. The absolute integral of
each layer is the absolute value of the observation, so Fubini for the product of layers
needs only an integrable product, even when neither variable has a second moment.

## References

* P. Embrechts, A. McNeil and D. Straumann, *Correlation and dependency in risk management:
  properties and pitfalls* (1998), equation (17), attributed to Hoeffding (1940).
* For a related formalization under second moment assumptions, see R. Coelho,
  formal-mathfin, MathFin/Probability/Dependence/HoeffdingCovariance.lean.
-/

public section

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace TauCeti

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X Y : Ω → ℝ}

private def layer (a t : ℝ) : ℝ :=
  (Iio a).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t

variable [IsProbabilityMeasure P]

omit [MeasurableSpace Ω] in
private lemma layer_eq_const_sub (X : Ω → ℝ) (t : ℝ) :
    (fun ω ↦ layer (X ω) t) =
      fun ω ↦ (Ici 0).indicator (1 : ℝ → ℝ) t - {ω | X ω ≤ t}.indicator 1 ω := by
  ext ω
  simp only [layer, indicator_apply, mem_Iio, mem_Ici, mem_ofPred, Pi.one_apply]
  split_ifs <;> grind

private lemma covariance_layer (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (s t : ℝ) :
    (∫ ω, layer (X ω) s * layer (Y ω) t ∂P) -
      (∫ ω, layer (X ω) s ∂P) * (∫ ω, layer (Y ω) t ∂P) =
    P.real {ω | X ω ≤ s ∧ Y ω ≤ t} - P.real {ω | X ω ≤ s} * P.real {ω | Y ω ≤ t} := by
  have hs := nullMeasurableSet_le hX (aemeasurable_const (b := s))
  have ht := nullMeasurableSet_le hY (aemeasurable_const (b := t))
  have h : Integrable (1 : Ω → ℝ) P := integrable_const 1
  have hl (Z : Ω → ℝ) (hZ : AEMeasurable Z P) (u : ℝ) :
      MemLp (fun ω ↦ layer (Z ω) u) 2 P := by
    refine MemLp.of_bound (hZ.indicator_Iio_sub_indicator_Iio_zero
      aemeasurable_const).aestronglyMeasurable 1 ?_
    filter_upwards with ω
    simp only [layer, indicator_apply, Pi.one_apply]
    split_ifs <;> norm_num
  refine (covariance_eq_sub (hl X hX s) (hl Y hY t)).symm.trans ?_
  rw [layer_eq_const_sub, layer_eq_const_sub,
    covariance_const_sub_left (h.indicator₀ hs), covariance_const_sub_right (h.indicator₀ ht),
    neg_neg]
  exact covariance_indicator_one hs ht

/-- **Hoeffding's covariance identity**. For integrable variables with integrable product,
the joint CDF minus the product of the marginal CDFs is Lebesgue integrable on the plane
and its integral is the covariance. -/
theorem hoeffding_covariance (hX : Integrable X P) (hY : Integrable Y P)
    (hXY : Integrable (X * Y) P) :
    Integrable (fun p : ℝ × ℝ ↦ P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) ∧
    cov[X, Y; P] = ∫ p : ℝ × ℝ, (P.real {ω | X ω ≤ p.1 ∧ Y ω ≤ p.2} -
      P.real {ω | X ω ≤ p.1} * P.real {ω | Y ω ≤ p.2}) := by
  have hx := hX.integrable_integral_indicator_Iio_sub_indicator_Iio_zero
  have hy := hY.integrable_integral_indicator_Iio_sub_indicator_Iio_zero
  have hxy :=
    hX.aemeasurable.integrable_integral_indicator_Iio_sub_indicator_Iio_zero_mul
      hY.aemeasurable hXY
  have ex := hX.integral_integral_indicator_Iio_sub_indicator_Iio_zero
  have ey := hY.integral_integral_indicator_Iio_sub_indicator_Iio_zero
  have exy :=
    hX.aemeasurable.integral_integral_indicator_Iio_sub_indicator_Iio_zero_mul
      hY.aemeasurable hXY
  simp_rw [← covariance_layer hX.aemeasurable hY.aemeasurable]
  unfold layer
  refine ⟨hxy.sub (hx.mul_prod hy), ?_⟩
  rw [integral_sub hxy (hx.mul_prod hy), exy, Measure.volume_eq_prod,
    integral_prod_mul
      (fun s ↦ ∫ ω, ((Iio (X ω)).indicator (1 : ℝ → ℝ) s - (Iio 0).indicator 1 s) ∂P)
      (fun t ↦ ∫ ω, ((Iio (Y ω)).indicator (1 : ℝ → ℝ) t - (Iio 0).indicator 1 t) ∂P),
    ex, ey, covariance_eq_integral_mul_add hX hY hXY, probReal_univ]
  ring

end TauCeti
