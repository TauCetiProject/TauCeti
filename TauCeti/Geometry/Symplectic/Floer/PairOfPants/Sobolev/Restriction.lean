/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer

/-!
# The end chart of the pair of pants as a band chart for restriction

The linearized Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is realized on the Sobolev
space `W^{1,2}_0(S, V)` of the cylindrical metric (`TauCeti.ConformalSobolev.H1 V S ρ` for the
cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight`), and the operators of the cylinders glued
into its ends on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). A section of `S` is read
in the positive end chart `φ'_q` of an end `q` (`TauCeti.Floer.positiveEndChart`) by the
restriction along a conformal band chart (`TauCeti.ConformalBandChart.restrictH1`), which needs a
lower bound on the weighted conformal scale `r √ρ` on the support of the cutoff.

The chart `φ'_q` maps the band `ℝ × [0, 1)` onto the plane with the center `c_q` of the end
removed, with conformal scale `r = 2π |w - c_q|`. Since the cylindrical weight is at least
`|w - c_q|⁻²`, the weighted conformal scale `r √ρ` is at least `2π` everywhere
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`), in
particular at least `1`
(`TauCeti.Floer.one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`). The kernel bound
for long necks
(`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`) and the
pre-gluing error estimate use this bound. So the `t`-derivative of a map in the cylindrical metric
is at most `1 / 2π` times its derivative read in the end chart
(`TauCeti.Floer.norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div`).
Conversely `ρ r² ≤ 20π²` on the part `s ≥ 0` of the end, so `r √ρ ≤ 5π` there
(`TauCeti.Floer.positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi`). Far out on
the end, `r √ρ` tends to `2π` on the two input ends
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf`) and to
`2π √2` on the output end
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf`), where `ρ` is
asymptotic to twice `|w|⁻²`; so the `W^{1,p}` jet coefficient of the transfer, which is
`(r √ρ)^(2/p - 1)` times that of the transfer, is asymptotically a constant multiple of it. A
derivative bounded by `B` in the metric is bounded by `10π B` in the end chart
(`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_le`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the Fredholm theory of the pair-of-pants operator through its cylindrical
  ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The end chart as a chart for the restriction -/

section Chart

/-- The product `r √ρ(w)` of the conformal scale of the end chart at `ζ` and the square root of the
cylindrical weight at `w = φ'_q(ζ)` is at least `2π`. -/
theorem two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight (q : Puncture)
    (ζ : ℝ × ℝ) :
    2 * π ≤ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) := by
  set d := ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  have hρ := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight q (positiveEndChart q ζ)
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart, positiveEndChartScale_apply]
  calc 2 * π = 2 * π * d * d⁻¹ := by field_simp
    _ ≤ 2 * π * d * √(cylindricalWeight (positiveEndChart q ζ)) :=
      mul_le_mul_of_nonneg_left hρ (by positivity)

/-- On the part `s ≥ 0` of the end `q`, the product `r √ρ(w)` of the conformal scale of the end
chart at `ζ` and the square root of the cylindrical weight at `w = φ'_q(ζ)` is at most `5π`, since
`ρ r² ≤ 20π²` there. -/
theorem positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi (q : Puncture)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) ≤ 5 * π := by
  refine (positiveEndBandChart q).scale_mul_sqrt_le_of_mul_sq_le (by positivity) ?_
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart]
  nlinarith [cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q hζ, Real.pi_pos]

/-- The weighted conformal scale `r √ρ` of the end chart of `q` at `ζ` is `2π √F(w)` for the point
`w = φ'_q(ζ)` and `F(w) = |w - c_q|² ρ(w)`. -/
private theorem positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_eq (q : Puncture)
    (ζ : ℝ × ℝ) :
    (positiveEndBandChart q).scale ζ * √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) =
      2 * π * √(‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 *
        cylindricalWeight (positiveEndChart q ζ)) := by
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart, positiveEndChartScale_apply,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- **The weighted conformal scale of an input end tends to `2π`.** Far out on the end `q ≠ ∞`,
the product `r √ρ(w)` of the conformal scale of the end chart at `ζ` and the square root of the
cylindrical weight at `w = φ'_q(ζ)` tends to `2π`: there `|w - c_q|² ρ(w)` is `1` plus the ratio of
`|w - c_q|²` to the squared distance from `w` to the other input, and `w` tends to `c_q`. -/
theorem tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf {q : Puncture}
    (hq : q ≠ inf) :
    Tendsto (fun ζ ↦ (positiveEndBandChart q).scale ζ *
        √(cylindricalWeight ((positiveEndBandChart q).chart ζ)))
      (comap Prod.fst atTop) (𝓝 (2 * π)) := by
  simp only [positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_eq]
  -- The point `w = φ'_q(ζ)` lies at the distance `|b_q| e^{-2πs}` from `c_q`.
  have hw : Tendsto (fun ζ : ℝ × ℝ ↦ Complex.equivRealProdCLM.symm (positiveEndChart q ζ))
      (comap Prod.fst atTop) (𝓝 q.endCenter) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter, endSign_eq_one hq,
      one_mul]
    have hs : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (comap Prod.fst atTop) atTop := tendsto_comap
    simpa using ((tendsto_exp_neg_atTop_nhds_zero.comp
      (hs.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))).const_mul ‖q.endScale‖)
  cases q with
  | inf => exact absurd rfl hq
  | zero =>
    rw [endCenter_zero] at hw
    have hc : ContinuousAt (fun w : ℂ ↦ 2 * π * √(1 + ‖w‖ ^ 2 * (Complex.normSq (w - 1))⁻¹)) 0 := by
      fun_prop (disch := simp)
    have hl := hc.tendsto.comp hw
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      add_zero, Real.sqrt_one, mul_one] at hl
    refine hl.congr fun ζ ↦ ?_
    have h0 := equivRealProdCLM_symm_positiveEndChart_ne_zero (q := zero) (by simp) ζ
    simp only [comp_apply, endCenter_zero, sub_zero, cylindricalWeight_apply,
      Complex.normSq_eq_norm_sq, mul_add]
    rw [mul_inv_cancel₀ (by positivity)]
  | one =>
    rw [endCenter_one] at hw
    have hc : ContinuousAt (fun w : ℂ ↦ 2 * π * √(‖w - 1‖ ^ 2 * (Complex.normSq w)⁻¹ + 1)) 1 := by
      fun_prop (disch := simp)
    have hl := hc.tendsto.comp hw
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_mul, zero_add, Real.sqrt_one, mul_one] at hl
    refine hl.congr fun ζ ↦ ?_
    have h1 := sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ)
    simp only [comp_apply, endCenter_one, cylindricalWeight_apply, Complex.normSq_eq_norm_sq,
      mul_add]
    rw [mul_inv_cancel₀ (by simpa using h1)]

/-- **The weighted conformal scale of the output end tends to `2π √2`.** Far out on the end `∞`,
the product `r √ρ(w)` of the conformal scale of the end chart at `ζ` and the square root of the
cylindrical weight at `w = φ'_∞(ζ)` tends to `2π √2`: there `ρ(w) = |w|⁻² + |w - 1|⁻²` is
asymptotic to `2 |w|⁻²`. -/
theorem tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf :
    Tendsto (fun ζ ↦ (positiveEndBandChart inf).scale ζ *
        √(cylindricalWeight ((positiveEndBandChart inf).chart ζ)))
      (comap Prod.fst atTop) (𝓝 (2 * π * √2)) := by
  simp only [positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_eq]
  -- The point `w = φ'_∞(ζ)` has the norm `2 e^{2πs}`, which tends to `∞`.
  have hn : Tendsto (fun ζ : ℝ × ℝ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖)
      (comap Prod.fst atTop) atTop := by
    have hs : Tendsto (Prod.fst : ℝ × ℝ → ℝ) (comap Prod.fst atTop) atTop := tendsto_comap
    refine ((tendsto_exp_atTop.comp (hs.const_mul_atTop (by positivity : (0 : ℝ) < 2 * π))
      ).const_mul_atTop (by norm_num : (0 : ℝ) < 2)).congr fun ζ ↦ ?_
    have h := norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter inf ζ
    simp only [endCenter_inf, sub_zero, endScale_inf, endSign_inf] at h
    rw [h]
    simp
  -- So the end chart tends to infinity, where `|w|² ρ(w)` tends to `2`.
  have hz : Tendsto (positiveEndChart inf) (comap Prod.fst atTop) (cocompact (ℝ × ℝ)) := by
    have h := (tendsto_norm_atTop_iff_cobounded.1 hn)
    rw [Metric.cobounded_eq_cocompact] at h
    simpa [Function.comp_def] using
      Complex.equivRealProdCLM.toHomeomorph.isClosedEmbedding.tendsto_cocompact.comp h
  have hl := ((Real.continuous_sqrt.tendsto 2).comp
    ((tendsto_normSq_mul_cylindricalWeight_add 0).comp hz)).const_mul (2 * π)
  refine hl.congr fun ζ ↦ ?_
  simp [endCenter_inf, Complex.normSq_eq_norm_sq]

/-- On the whole end `q`, the conformal scale of the positive end chart and the cylindrical weight
satisfy `r √ρ ≥ 1`, read through the positive end chart as a band chart: indeed `r √ρ ≥ 2π`
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`). -/
theorem one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight (q : Puncture)
    (ζ : ℝ × ℝ) :
    1 ≤ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) := by
  linarith [Real.two_le_pi, two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]

/-- **The `t`-derivative in the cylindrical metric, read in an end chart.** At the point
`φ'_q(ζ)` of the end `q`, the derivative of any map `w` in the direction `(0, 1)`, measured in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, is at most `1 / 2π` times the derivative
of `w ∘ φ'_q` at `ζ`. -/
theorem norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div (q : Puncture)
    (w : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
        fderiv ℝ w (positiveEndChart q ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (2 * π) := by
  have h := (positiveEndBandChart q).norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div w ζ
    (Real.sqrt_nonneg (cylindricalWeight ((positiveEndBandChart q).chart ζ)))
  have hρ := two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ
  rw [positiveEndBandChart_chart] at h hρ
  exact h.trans (div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hρ)

/-- **The derivative in an end chart is bounded by the derivative in the cylindrical metric.** If
the derivative of `w` at the point `φ'_q(ζ)` of the end `q`, with `ζ.1 ≥ 0`, is at most `B` in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, then the derivative of `w ∘ φ'_q` at `ζ`
is at most `10π B`. -/
theorem norm_fderiv_comp_positiveEndChart_le (q : Puncture) {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) (hw : DifferentiableAt ℝ w (positiveEndChart q ζ)) {B : ℝ}
    (hB : ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
      fderiv ℝ w (positiveEndChart q ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ ≤ 10 * π * B := by
  have h := (positiveEndBandChart q).norm_fderiv_comp_chart_le (ζ := ζ) (B := B)
    (by rwa [positiveEndBandChart_chart]) (sqrt_cylindricalWeight_positiveEndChart_pos q ζ)
    (by rwa [positiveEndBandChart_chart])
  have hρr := positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi q hζ
  rw [positiveEndBandChart_chart, positiveEndBandChart_scale] at h hρr
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  calc _ ≤ _ := h
    _ ≤ 2 * B * (5 * π) := by gcongr
    _ = 10 * π * B := by ring

end Chart

end TauCeti.Floer
