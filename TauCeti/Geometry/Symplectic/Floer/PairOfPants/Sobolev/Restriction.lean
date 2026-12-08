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
Conversely `ρ r² ≤ 20π²` on the part `s ≥ 0` of the end, so a derivative bounded by `B` in the
metric is bounded by `10π B` in the end chart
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

/-- On the whole end `q`, the conformal scale of the positive end chart and the cylindrical weight
satisfy `r √ρ ≥ 1`, read through the positive end chart as a band chart: indeed `r √ρ ≥ 2π`
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`). -/
theorem one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight (q : Puncture)
    (ζ : ℝ × ℝ) :
    1 ≤ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) := by
  linarith [two_le_pi, two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ]

/-- **The `t`-derivative in the cylindrical metric, read in an end chart.** At the point
`φ'_q(ζ)` of the end `q`, the derivative of any map `w` in the direction `(0, 1)`, measured in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, is at most `1 / 2π` times the derivative
of `w ∘ φ'_q` at `ζ`. -/
theorem norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div (q : Puncture)
    (w : ℝ × ℝ → V) (ζ : ℝ × ℝ) :
    ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
        fderiv ℝ w (positiveEndChart q ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (2 * π) := by
  by_cases hw : DifferentiableAt ℝ w (positiveEndChart q ζ)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hw, zero_apply, smul_zero, norm_zero]
    positivity
  set r := positiveEndChartScale q ζ
  set ρ := cylindricalWeight (positiveEndChart q ζ)
  obtain ⟨y, hy, hyr⟩ := exists_fderiv_positiveEndChart_eq_zero_one q ζ
  have heq : fderiv ℝ w (positiveEndChart q ζ) (0, 1) = fderiv ℝ (w ∘ positiveEndChart q) ζ y := by
    rw [fderiv_comp ζ hw (hasFDerivAt_positiveEndChart q ζ).differentiableAt,
      ContinuousLinearMap.comp_apply, hy]
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hρ : 2 * π ≤ r * √ρ := by
    simpa only [positiveEndBandChart_scale, positiveEndBandChart_chart] using
      two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ
  have hsq : 0 < √ρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hsq.le)]
  calc (√ρ)⁻¹ * ‖fderiv ℝ (w ∘ positiveEndChart q) ζ y‖ ≤
      (√ρ)⁻¹ * (‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ * r⁻¹) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ = ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (r * √ρ) := by field_simp
    _ ≤ ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ / (2 * π) := by gcongr

/-- **The derivative in an end chart is bounded by the derivative in the cylindrical metric.** If
the derivative of `w` at the point `φ'_q(ζ)` of the end `q`, with `ζ.1 ≥ 0`, is at most `B` in the
cylindrical metric `ρ (ds² + dt²)` of the pair of pants, then the derivative of `w ∘ φ'_q` at `ζ`
is at most `10π B`. -/
theorem norm_fderiv_comp_positiveEndChart_le (q : Puncture) {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) (hw : DifferentiableAt ℝ w (positiveEndChart q ζ)) {B : ℝ}
    (hB : ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ •
      fderiv ℝ w (positiveEndChart q ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ positiveEndChart q) ζ‖ ≤ 10 * π * B := by
  set r := positiveEndChartScale q ζ
  set ρ := cylindricalWeight (positiveEndChart q ζ)
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hB0 : 0 ≤ B := (norm_nonneg _).trans hB
  -- On the end `ρ r² ≤ 20π²`, so `r √ρ ≤ 5π`.
  have hρr : r * √ρ ≤ 5 * π := by
    have h := cylindricalWeight_positiveEndChart_mul_sq_positiveEndChartScale_le q hζ
    have hρ0 : 0 ≤ ρ := cylindricalWeight_nonneg _
    rw [← Real.sqrt_le_sqrt_iff (by positivity), Real.sqrt_mul hρ0, Real.sqrt_sq hr.le] at h
    calc r * √ρ = √ρ * r := mul_comm _ _
      _ ≤ √(20 * π ^ 2) := h
      _ ≤ √((5 * π) ^ 2) := Real.sqrt_le_sqrt (by nlinarith [Real.pi_pos])
      _ = 5 * π := Real.sqrt_sq (by positivity)
  have hdw : ‖fderiv ℝ w (positiveEndChart q ζ)‖ ≤ √ρ * B := by
    have hρpos : 0 < √ρ := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hρpos.le)] at hB
    calc ‖fderiv ℝ w (positiveEndChart q ζ)‖ =
          √ρ * ((√ρ)⁻¹ * ‖fderiv ℝ w (positiveEndChart q ζ)‖) := by field_simp
      _ ≤ √ρ * B := by gcongr
  rw [fderiv_comp ζ hw (hasFDerivAt_positiveEndChart q ζ).differentiableAt]
  calc ‖(fderiv ℝ w (positiveEndChart q ζ)).comp (fderiv ℝ (positiveEndChart q) ζ)‖ ≤
        ‖fderiv ℝ w (positiveEndChart q ζ)‖ * ‖fderiv ℝ (positiveEndChart q) ζ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (√ρ * B) * (2 * r) := by gcongr; exact norm_fderiv_positiveEndChart_le q ζ
    _ = 2 * B * (r * √ρ) := by ring
    _ ≤ 2 * B * (5 * π) := by gcongr
    _ = 10 * π * B := by ring

end Chart

end TauCeti.Floer
