/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.MaximalFunction.Doubling
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Quantitative
import TauCeti.MeasureTheory.Integral.MaximalFunction.WeightedUncentered

/-!
# The strong type bound of the maximal function for doubling measures

For a doubling measure `μ` with constant `D` on a pseudometric space (`TauCeti.IsDoubling`), the
uncentred maximal function `M_u f` (`TauCeti.uncenteredMaximalFunction`) is bounded on `Lᵖ` for
`1 < p ≤ ∞`:

`‖M_u f‖_p ≤ D ^ (2 / p) p / (p - 1) ‖f‖_p` for `1 < p < ∞`, and `‖M_u f‖_∞ ≤ ‖f‖_∞`.

The bound for finite `p` interpolates, by the Marcinkiewicz theorem with an `L^∞` endpoint
(`TauCeti.lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp`), between the weak type
`(1, 1)` bound `t μ({M_u f > t}) ≤ D² ‖f‖₁` (`TauCeti.mul_meas_lt_uncenteredMaximalFunction_le`)
and the bound `M_u f ≤ ‖f‖_∞`. No hypothesis is needed on `f`, and none on `μ` beyond doubling.

## Main results

* `TauCeti.eLpNorm_uncenteredMaximalFunction_le_of_isDoubling`: the strong type bound with the
  explicit constant `D ^ (2 / p) p / (p - 1)`, for `1 < p < ∞`.
* `TauCeti.eLpNorm_top_uncenteredMaximalFunction_le`: the bound `‖M_u f‖_∞ ≤ ‖f‖_∞`, for every
  measure.
* `TauCeti.uncenteredMaximalFunction_le_mul_maximalFunction`: the comparison `M_u f ≤ D² M_c f`
  with the centred maximal function `TauCeti.maximalFunction`.
* `TauCeti.exists_eLpNorm_uncenteredMaximalFunction_le`: for `1 < p ≤ ∞` and every `D`, a constant
  `C(D, p)` bounding `M_u` on `Lᵖ` uniformly over all doubling measures with constant `D` on all
  metric spaces.

## References

* R. R. Coifman and G. Weiss, *Analyse harmonique non-commutative sur certains espaces
  homogènes*, Lecture Notes in Math. 242, Springer, 1971, Chapter III, Théorème 2.4.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer GTM 250, 2014, §1.4.
-/

public section

namespace TauCeti

open MeasureTheory Metric Set
open scoped ENNReal NNReal

universe u

variable {X F : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X} {D : ℝ≥0}

/-- **Centred and uncentred maximal functions** for a doubling measure:
`M_u f ≤ D² M_c f`, with `M_c` the centred maximal function `TauCeti.maximalFunction`. A ball
`B(y, r)` containing `x` lies in `B(x, 2r)`, which lies in `B(y, 4r)`, of measure at most
`D² μ(B(y, r))`. -/
theorem uncenteredMaximalFunction_le_mul_maximalFunction [ENorm F] (hD : IsDoubling μ D)
    (f : X → F) (x : X) :
    uncenteredMaximalFunction μ f x ≤ D ^ 2 * maximalFunction μ f x := by
  refine uncenteredMaximalFunction_le fun y r hx ↦ ?_
  have hr : 0 < r := pos_of_mem_ball hx
  rw [mem_ball] at hx
  have hsub : ball y r ⊆ ball x (2 * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z y x, dist_comm y x]
  have hsub' : ball x (2 * r) ⊆ ball y (2 ^ 2 * r) := fun z hz ↦ by
    rw [mem_ball] at hz ⊢
    linarith [dist_triangle z x y]
  have hμ : μ (ball x (2 * r)) ≤ D ^ 2 * μ (ball y r) :=
    (measure_mono hsub').trans (hD.measure_ball_two_pow_mul_le y r 2)
  refine le_trans ?_ (mul_le_mul_right (setLAverage_le_maximalFunction μ f x
    (mul_pos two_pos hr)) _)
  rw [setLAverage_eq, setLAverage_eq]
  -- It remains to compare `I_y / m_y ≤ D² I_x / m_x`, with `I_y ≤ I_x` and `m_x ≤ D² m_y`.
  set mx := μ (ball x (2 * r))
  set my := μ (ball y r)
  have hI : ∫⁻ z in ball y r, ‖f z‖ₑ ∂μ ≤ ∫⁻ z in ball x (2 * r), ‖f z‖ₑ ∂μ :=
    lintegral_mono_set hsub
  rcases eq_or_ne mx 0 with hmx | hmx
  · rw [setLIntegral_measure_zero _ _ hmx] at hI
    rw [nonpos_iff_eq_zero.1 hI, ENNReal.zero_div]
    exact zero_le
  rcases eq_or_ne my ∞ with hmy | hmy
  · rw [hmy, ENNReal.div_top]
    exact zero_le
  have hmx' : mx ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hmy) hμ
  calc (∫⁻ z in ball y r, ‖f z‖ₑ ∂μ) / my ≤ (∫⁻ z in ball x (2 * r), ‖f z‖ₑ ∂μ) / my := by
        gcongr
    _ = (∫⁻ z in ball x (2 * r), ‖f z‖ₑ ∂μ) / mx * (mx / my) := by
        rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
          ← mul_assoc mx⁻¹, ENNReal.inv_mul_cancel hmx hmx', one_mul]
    _ ≤ (∫⁻ z in ball x (2 * r), ‖f z‖ₑ ∂μ) / mx * D ^ 2 := by
        gcongr
        exact ENNReal.div_le_of_le_mul hμ
    _ = D ^ 2 * ((∫⁻ z in ball x (2 * r), ‖f z‖ₑ ∂μ) / mx) := mul_comm _ _

variable [TopologicalSpace F] [ContinuousENorm F]

/-- For a doubling measure with constant `0` every ball is null, so the maximal function
vanishes. -/
private theorem uncenteredMaximalFunction_eq_zero_of_isDoubling_zero (hD : IsDoubling μ 0)
    (f : X → F) : uncenteredMaximalFunction μ f = 0 := by
  funext x
  refine le_antisymm (uncenteredMaximalFunction_le fun y r _ ↦ ?_) zero_le
  have h0 : μ (ball y r) = 0 := by
    have := hD.measure_ball_two_mul_le y (r / 2)
    rwa [mul_div_cancel₀ _ two_ne_zero, ENNReal.coe_zero, zero_mul, nonpos_iff_eq_zero] at this
  rw [setLAverage_eq, Measure.restrict_eq_zero.2 h0, lintegral_zero_measure, ENNReal.zero_div]
  exact zero_le

variable [OpensMeasurableSpace X]

/-- The maximal function is bounded by the essential supremum: `‖M_u f‖_∞ ≤ ‖f‖_∞`, for every
measure. -/
theorem eLpNorm_top_uncenteredMaximalFunction_le (f : X → F) :
    eLpNorm (uncenteredMaximalFunction μ f) ∞ μ ≤ eLpNorm f ∞ μ := by
  by_cases hf : AEStronglyMeasurable f μ
  swap
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]
    exact le_top
  rw [eLpNorm_exponent_top (measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable,
    eLpNorm_exponent_top hf]
  refine eLpNormEssSup_le_of_ae_eNorm_bound (.of_forall fun x ↦ ?_)
  rw [eNorm_eq_self]
  exact uncenteredMaximalFunction_le_eLpNormEssSup μ f x


/-- The strong type bound for `q`-th powers,
`∫⁻ (M_u f) ^ q dμ ≤ D² (q / (q - 1)) ^ q ∫⁻ ‖f‖ₑ ^ q dμ`, for `f ∈ L^q`. -/
private theorem lintegral_rpow_uncenteredMaximalFunction_le (hD : IsDoubling μ D) (f : X → F)
    {q : ℝ} (hq : 1 < q) (hf : MemLp f (ENNReal.ofReal q) μ) :
    ∫⁻ x, uncenteredMaximalFunction μ f x ^ q ∂μ ≤
      ENNReal.ofReal ((D : ℝ) ^ 2 * (q / (q - 1)) ^ q) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ := by
  have hq₀ : 0 < q := zero_lt_one.trans hq
  -- The Marcinkiewicz theorem applies to the real-valued `v = ‖f‖ₑ.toReal`, which agrees with `f`
  -- in norm almost everywhere.
  set v : X → ℝ := fun x => (‖f x‖ₑ).toReal
  have hfv : ∀ᵐ x ∂μ, ‖v x‖ₑ = ‖f x‖ₑ :=
    (hf.ae_enorm_lt_top (ENNReal.ofReal_pos.2 hq₀).ne').mono fun x hx => by
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  have hv : MemLp v (ENNReal.ofReal q) μ :=
    hf.congr_eNorm hf.aestronglyMeasurable.eNorm.ennreal_toReal.aestronglyMeasurable
      (hfv.mono fun _ hx => hx.symm)
  have hT : uncenteredMaximalFunction μ v = uncenteredMaximalFunction μ f :=
    funext fun _ => uncenteredMaximalFunction_congr_ae hfv
  have hq' : 0 < 1 - q⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hq)
  have key := lintegral_rpow_le_div_rpow_of_le_eLpNormEssSup_of_memLp
    (T := fun g : X → ℝ => uncenteredMaximalFunction μ g) (ν := μ)
    (A₀ := (D : ℝ≥0∞) ^ 2) (B := 1) (d := q⁻¹) (e := 1 - q⁻¹)
    (fun g h hg _ => .of_forall fun y =>
      uncenteredMaximalFunction_add_le hg.aestronglyMeasurable.eNorm y)
    (fun g _ c => by
      simp only [ENNReal.rpow_one]
      exact mul_meas_lt_uncenteredMaximalFunction_le hD g c)
    (fun g _ => .of_forall fun y => by
      rw [ENNReal.ofReal_one, one_mul]
      exact uncenteredMaximalFunction_le_eLpNormEssSup μ g y)
    hv one_pos hq zero_le_one (inv_pos.2 hq₀) hq' (by linarith)
    (ENNReal.pow_ne_top ENNReal.coe_ne_top)
  rw [hT, lintegral_congr_ae (f := fun x => ‖v x‖ₑ ^ q) (g := fun x => ‖f x‖ₑ ^ q)
    (hfv.mono fun x hx => congrArg (· ^ q) hx)] at key
  refine key.trans_eq ?_
  congr 1
  rw [mul_left_comm, ← ENNReal.ofReal_mul' (by positivity), gamma_mul_rpow_mul_inv_rpow_neg_one hq,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow D.coe_nonneg,
    ← ENNReal.ofReal_mul (by positivity)]

/-- **The strong type bound of the uncentred maximal function for doubling measures.** For a
doubling measure `μ` with constant `D` and `1 < p < ∞`,

`‖M_u f‖_p ≤ D ^ (2 / p) p / (p - 1) ‖f‖_p`.

No hypothesis is needed on `f`. -/
theorem eLpNorm_uncenteredMaximalFunction_le_of_isDoubling (hD : IsDoubling μ D) (f : X → F)
    {p : ℝ≥0∞} (hp : 1 < p) (hp_top : p ≠ ∞) :
    eLpNorm (uncenteredMaximalFunction μ f) p μ ≤
      ENNReal.ofReal ((D : ℝ) ^ (2 / p.toReal) * (p.toReal / (p.toReal - 1))) * eLpNorm f p μ := by
  have hq : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hp_top).2 hp
  have hp₀ : 0 < p.toReal := zero_lt_one.trans hq
  have hr : 0 < p.toReal / (p.toReal - 1) := div_pos hp₀ (sub_pos.2 hq)
  rcases eq_or_ne D 0 with rfl | hD0
  · simp [uncenteredMaximalFunction_eq_zero_of_isDoubling_zero hD f]
  -- If `f ∉ Lᵖ`, the right-hand side is infinite.
  by_cases hfin : eLpNorm f p μ = ∞
  · have hDp : 0 < (D : ℝ) ^ (2 / p.toReal) :=
      Real.rpow_pos_of_pos (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hD0)) _
    rw [hfin, ENNReal.mul_top (ENNReal.ofReal_pos.2 (mul_pos hDp hr)).ne']
    exact le_top
  have hf : MemLp f (ENNReal.ofReal p.toReal) μ := by
    rw [ENNReal.ofReal_toReal hp_top]
    exact (memLp_iff_eLpNorm_of_ne_zero (zero_lt_one.trans hp).ne').2 (lt_top_iff_ne_top.2 hfin)
  have hc : ((D : ℝ) ^ (2 / p.toReal) * (p.toReal / (p.toReal - 1))) ^ p.toReal =
      (D : ℝ) ^ 2 * (p.toReal / (p.toReal - 1)) ^ p.toReal := by
    rw [Real.mul_rpow (by positivity) hr.le, ← Real.rpow_mul D.coe_nonneg,
      div_mul_cancel₀ _ hp₀.ne', Real.rpow_two]
  refine eLpNorm_le_eLpNorm_of_lintegral_rpow_le (by positivity) hp_top
    (measurable_uncenteredMaximalFunction μ f).aestronglyMeasurable ?_
  simpa only [eNorm_eq_self, hc] using
    lintegral_rpow_uncenteredMaximalFunction_le hD f hq hf

/-- **The strong type bound** for `1 < p ≤ ∞`: for every `D` there is a constant `C(D, p)` with
`‖M_u f‖_p ≤ C(D, p) ‖f‖_p` for every doubling measure with constant `D` on every metric space
and every `f ∈ Lᵖ`; for `p = ∞` the constant is `1`. -/
theorem exists_eLpNorm_uncenteredMaximalFunction_le (D : ℝ≥0) {p : ℝ≥0∞} (hp : 1 < p) :
    ∃ C : ℝ≥0, ∀ {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
      {μ : Measure X} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure],
        IsDoubling μ D → ∀ f : X → ℂ, MemLp f p μ →
        eLpNorm (uncenteredMaximalFunction μ f) p μ ≤ C * eLpNorm f p μ := by
  rcases eq_or_ne p ∞ with rfl | hp_top
  · exact ⟨1, fun _ f _ ↦ by simpa using eLpNorm_top_uncenteredMaximalFunction_le f⟩
  refine ⟨((D : ℝ) ^ (2 / p.toReal) * (p.toReal / (p.toReal - 1))).toNNReal,
    fun hD f _ ↦ ?_⟩
  exact eLpNorm_uncenteredMaximalFunction_le_of_isDoubling hD f hp hp_top

end TauCeti
