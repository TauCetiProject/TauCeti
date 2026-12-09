/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Fractional.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation
public import TauCeti.MeasureTheory.Integral.Average.ScaleIntegral

/-!
# Ball-average translation moduli and fractional Sobolev energy

For `f ∈ Lᵖ(μ; F)` and `1 ≤ p < ∞`, the `p`-th power of the average translation modulus
`⨍_{B(0,t)} ‖f(· + h) - f‖ₚ dh`, integrated against `t^(-sp) dt/t`, is bounded by the
Gagliardo–Slobodeckij energy divided by `(dim E + sp) μ(B(0,1))`.

This is the integration step in the passage from bounds for the Peetre `K`-functional in terms
of the average translation modulus to the real interpolation norm. The estimate includes
`p = 1`, arbitrary Banach-valued functions and any additive Haar measure on a nontrivial
finite-dimensional real normed space. No finiteness of the fractional energy is assumed.

The same estimate in `Lᵖ(dt / t)` form, which is how it bounds the `K`-method norm, is
`TauCeti.eLpNorm_rpow_neg_mul_setAverage_norm_translateLp_sub_le`:

`‖t ↦ t ^ (-s) ⨍_{B(0,t)} ‖f(· + h) - f‖ₚ dh‖_{Lᵖ(dt / t)} ≤
  ((dim E + sp) μ(B(0,1))) ^ (-1/p) [f]_{s,p}`,

where `[f]_{s,p}` is the `p`-th root of the energy. It holds on the trivial space too, and the
ball averages it involves are measurable in the radius
(`TauCeti.aestronglyMeasurable_setAverage_norm_translateLp_sub`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces, Volume I*,
  Springer, 2016, §2.5.d (fractional Sobolev spaces).
* E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev
  spaces*, Bull. Sci. Math. 136 (2012), 521–573, §2.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]

omit [Nontrivial E] in
/-- The ball average `t ↦ ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh` of the translation increments of
`f ∈ Lᵖ(μ; F)` is almost everywhere strongly measurable for `dt / t`. -/
theorem aestronglyMeasurable_setAverage_norm_translateLp_sub (hp : p ≠ ∞) (f : Lp F p μ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ)
      multHaar := by
  -- for `t > 0` the average is a monotone integral in `t` divided by `t ^ d μ(B(0, 1))`
  have hmono : Monotone fun t : ℝ ↦ ∫⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ :=
    fun a b hab ↦ lintegral_mono_set (ball_subset_ball hab)
  have hV : 0 < μ.real (ball (0 : E) 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 one_pos).ne' measure_ball_lt_top.ne
  refine (hmono.measurable.ennreal_toReal.div
    ((measurable_id.pow_const (Module.finrank ℝ E)).mul_const (μ.real (ball (0 : E) 1))))
      |>.aestronglyMeasurable.congr ?_
  filter_upwards [ae_pos_multHaar] with t ht
  rw [Pi.div_apply, μ.toReal_setLIntegral_eNorm_translateLp_sub hp f ht, id,
    mul_div_cancel_left₀ _ (by positivity)]

/-- The scale integral of the ball average of the `p`-th power of the translation increment
is exactly the Slobodeckij energy divided by `(dim E + sp) μ(B(0,1))`. -/
theorem lintegral_rpow_mul_setLAverage_translateLp_sub_rpow (hp : p ≠ ∞) {s : ℝ}
    (hs : 0 < (Module.finrank ℝ E : ℝ) + s * p.toReal) (f : Lp F p μ) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(s * p.toReal))) *
        (⨍⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ^ p.toReal ∂μ) ∂multHaar =
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) + s * p.toReal)⁻¹ / μ (ball (0 : E) 1)) *
        slobodeckijEnergy μ s p f := by
  have hm : Measurable fun h ↦ ‖μ.translateLp p h f - f‖ₑ ^ p.toReal :=
    (((Measure.continuous_translateLp hp f).sub continuous_const).eNorm.measurable).pow_const _
  rw [lintegral_rpow_mul_setLAverage_ball hm hs,
    slobodeckijEnergy_eq_lintegral_eLpNorm_rpow (one_pos.trans_le Fact.out).ne' hp
      (Lp.aestronglyMeasurable f)]
  congr 1
  apply lintegral_congr_ae
  have hne : μ {h : E | ¬h ≠ 0} = 0 := by simp
  filter_upwards [ae_iff.2 hne] with h hh
  rw [Measure.enorm_translateLp_sub, div_eq_mul_inv, ← ofReal_norm,
    ENNReal.ofReal_rpow_of_pos (norm_pos_iff.mpr hh), Real.rpow_neg (norm_nonneg h),
    ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hh) _)]
  ring

/-- The scale integral of the `p`-th power of the lower ball-average translation modulus is
bounded by the Slobodeckij energy, including at `p = 1`. -/
theorem lintegral_setLAverage_translateLp_sub_le_slobodeckijEnergy (hp : p ≠ ∞) {s : ℝ}
    (hs : 0 < (Module.finrank ℝ E : ℝ) + s * p.toReal) (f : Lp F p μ) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(s * p.toReal))) *
        (⨍⁻ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ₑ ∂μ) ^ p.toReal ∂multHaar ≤
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) + s * p.toReal)⁻¹ / μ (ball (0 : E) 1)) *
        slobodeckijEnergy μ s p f := by
  have hm : Measurable fun h ↦ ‖μ.translateLp p h f - f‖ₑ :=
    ((Measure.continuous_translateLp hp f).sub continuous_const).eNorm.measurable
  have hP : 1 ≤ p.toReal := by
    have hp_one : 1 ≤ p := Fact.out
    simpa using ENNReal.toReal_mono hp hp_one
  convert lintegral_rpow_mul_setLAverage_rpow_le (μ := μ) hm hP hs using 1
  rw [← lintegral_rpow_mul_setLAverage_ball (hm.pow_const _) hs,
    lintegral_rpow_mul_setLAverage_translateLp_sub_rpow hp hs f]

/-- The `p`-th power of the ball-average translation modulus, integrated against `t^(-sp) dt/t`,
is bounded by the Slobodeckij energy divided by `(dim E + sp) μ(B(0,1))`.
The averages here are ordinary real Bochner averages. -/
theorem lintegral_setAverage_norm_translateLp_sub_le_slobodeckijEnergy (hp : p ≠ ∞) {s : ℝ}
    (hs : 0 < (Module.finrank ℝ E : ℝ) + s * p.toReal) (f : Lp F p μ) :
    ∫⁻ t, ENNReal.ofReal (t ^ (-(s * p.toReal))) *
        ENNReal.ofReal (⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) ^ p.toReal
          ∂multHaar ≤
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) + s * p.toReal)⁻¹ / μ (ball (0 : E) 1)) *
        slobodeckijEnergy μ s p f := by
  refine le_trans (lintegral_mono fun t ↦ mul_le_mul_right (ENNReal.rpow_le_rpow ?_
    ENNReal.toReal_nonneg) _) (lintegral_setLAverage_translateLp_sub_le_slobodeckijEnergy hp hs f)
  have h := enorm_setAverage_le_setLAverage μ (fun h ↦ ‖μ.translateLp p h f - f‖) (ball 0 t)
  simpa only [Real.eNorm_of_nonneg (average_nonneg fun _ ↦ norm_nonneg _), eNorm_norm] using h

omit [Nontrivial E] in
/-- **The ball-average translation modulus in `Lᵖ(dt / t)`.** For `1 ≤ p < ∞` and
`f ∈ Lᵖ(μ; F)`, the weighted average translation modulus satisfies

`‖t ↦ t ^ (-s) ⨍_{B(0, t)} ‖f(· + h) - f‖ₚ dh‖_{Lᵖ(dt / t)} ≤
  ((dim E + sp) μ(B(0, 1))) ^ (-1 / p) [f]_{s,p}`,

where `[f]_{s,p}` is the `p`-th root of the Gagliardo–Slobodeckij energy. -/
theorem eLpNorm_rpow_neg_mul_setAverage_norm_translateLp_sub_le (hp : p ≠ ∞) {s : ℝ}
    (hs : 0 < (Module.finrank ℝ E : ℝ) + s * p.toReal) (f : Lp F p μ) :
    eLpNorm (fun t : ℝ ↦ t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) p
        multHaar ≤
      (ENNReal.ofReal ((Module.finrank ℝ E : ℝ) + s * p.toReal)⁻¹ / μ (ball (0 : E) 1)) ^
          (1 / p.toReal) *
        slobodeckijEnergy μ s p f ^ (1 / p.toReal) := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · -- on a trivial space every translation increment vanishes
    have h0 (h : E) : μ.translateLp p h f - f = 0 := by
      rw [Subsingleton.elim h 0, Measure.translateLp_zero, sub_self]
    simp [h0]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le Fact.out).ne'
  have hP : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hm : AEStronglyMeasurable
      (fun t : ℝ ↦ t ^ (-s) * ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ) multHaar :=
    (continuousOn_id.rpow_const fun _ ht ↦ Or.inl (ne_of_gt ht)).aestronglyMeasurable_multHaar.mul
      (aestronglyMeasurable_setAverage_norm_translateLp_sub hp f)
  rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hm]
  refine ENNReal.rpow_le_rpow (le_trans (le_of_eq (lintegral_congr_ae ?_))
    (lintegral_setAverage_norm_translateLp_sub_le_slobodeckijEnergy hp hs f)) (by positivity)
  filter_upwards [ae_pos_multHaar] with t ht
  have hA : 0 ≤ ⨍ h in ball (0 : E) t, ‖μ.translateLp p h f - f‖ ∂μ :=
    average_nonneg fun _ ↦ norm_nonneg _
  have ht' : 0 ≤ t ^ (-s) := Real.rpow_nonneg ht.le _
  rw [Real.eNorm_of_nonneg (mul_nonneg ht' hA), ENNReal.ofReal_mul ht',
    ENNReal.mul_rpow_of_nonneg _ _ hP.le, ENNReal.ofReal_rpow_of_nonneg ht' hP.le,
    ← Real.rpow_mul ht.le, neg_mul]

end TauCeti
