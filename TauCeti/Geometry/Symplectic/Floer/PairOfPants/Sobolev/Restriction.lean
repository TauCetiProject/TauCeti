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
(`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`). The kernel
bound for long necks
(`TauCeti.Floer.exists_forall_ge_finiteDimensional_and_finrank_ker_endGluing_le`) and the
pre-gluing error estimate use this bound. So the `t`-derivative of a map in the cylindrical metric
is at most `1 / 2π` times its derivative read in the end chart
(`TauCeti.Floer.norm_inv_sqrt_smul_fderiv_apply_le_norm_fderiv_comp_positiveEndChart_div`).
Conversely `ρ r² ≤ 20π²` on the part `s ≥ 0` of the end, so `r √ρ ≤ 5π` there
(`TauCeti.Floer.positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_le_five_mul_pi`), and a
derivative bounded by `B` in the metric is bounded by `10π B` in the end chart
(`TauCeti.Floer.norm_fderiv_comp_positiveEndChart_le`).

Far out on an end, `r √ρ` has a limit, uniformly in the angular coordinate: `2π` on the input ends
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf`), where
the weight is dominated by `|w - c_q|⁻²`, and `2π √2` on the output end
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf`), where
`r √ρ = 2π √(|w|² ρ(w))` and `|w|² ρ(w)` tends to `2`
(`TauCeti.Floer.tendsto_normSq_mul_cylindricalWeight_add`). The `W^{1,p}` jet coefficient of the
transfer along the chart is `(r √ρ) ^ (2 / p - 1)` times that of the `W^{1,2}` transfer
(`TauCeti.ConformalBandChart.areaTransferCoeff`), so these limits turn comparisons of the ends of
operators on `W^{1,2}` into comparisons on `W^{1,p}`.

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

/-! ### The conformal factor far out on an end -/

section Limit

/-- The weighted conformal scale `r √ρ` of the end chart is `2π √(d² ρ)`, where `d` is the distance
from the point `φ'_q(ζ)` to the center of the end. -/
private theorem positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_eq (q : Puncture)
    (ζ : ℝ × ℝ) :
    (positiveEndBandChart q).scale ζ * √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) =
      2 * π * √(‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 *
        cylindricalWeight (positiveEndChart q ζ)) := by
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart, positiveEndChartScale_apply,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), mul_assoc]

/-- **The conformal factor on an input end.** Far out on an input end `q ≠ ∞`, the weighted
conformal scale `r √ρ` of the end chart, the conformal factor of the cylindrical metric
`ρ (ds² + dt²)` read in the chart, tends to `2π`, uniformly in the angular coordinate. -/
theorem tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf {q : Puncture}
    (hq : q ≠ inf) :
    Tendsto (fun ζ ↦ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π)) := by
  simp_rw [positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_eq]
  have hw := tendsto_equivRealProdCLM_symm_positiveEndChart_of_ne_inf hq
  -- Writing `w` for the point of the end, `d² ρ` is `1` plus the ratio of the squared distances to
  -- the center of the end and to the other input, which tends to `0`.
  suffices h : Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) -
      q.endCenter‖ ^ 2 * cylindricalWeight (positiveEndChart q ζ)) (comap Prod.fst atTop) (𝓝 1) by
    simpa using (h.sqrt).const_mul (2 * π)
  cases q with
  | inf => exact absurd rfl hq
  | zero =>
    have hl : Tendsto (fun ζ ↦ 1 + ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ)‖ ^ 2 /
        ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ) - 1‖ ^ 2)
          (comap Prod.fst atTop) (𝓝 1) := by
      simp only [endCenter_zero] at hw
      simpa using tendsto_const_nhds.add ((hw.norm.pow 2).div ((hw.sub_const 1).norm.pow 2)
        (by norm_num))
    refine hl.congr fun ζ ↦ ?_
    have h0 := equivRealProdCLM_symm_positiveEndChart_ne_zero (q := zero) (by decide) ζ
    rw [cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      endCenter_zero, sub_zero]
    field_simp
  | one =>
    have hl : Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart one ζ) - 1‖ ^ 2 /
        ‖Complex.equivRealProdCLM.symm (positiveEndChart one ζ)‖ ^ 2 + 1)
          (comap Prod.fst atTop) (𝓝 1) := by
      simp only [endCenter_one] at hw
      simpa using ((hw.sub_const 1).norm.pow 2).div (hw.norm.pow 2) (by norm_num) |>.add
        tendsto_const_nhds
    refine hl.congr fun ζ ↦ ?_
    have h1 := sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ)
    rw [endCenter_one] at h1
    rw [cylindricalWeight_apply, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq,
      endCenter_one]
    field_simp

/-- The quantity `|Z|² ρ(Z)` for the cylindrical weight `ρ(Z) = |Z|⁻² + |Z - 1|⁻²` of the pair of
pants in complex coordinates. Far out it tends to `2`
(`TauCeti.Floer.tendsto_normSqMulCylindricalWeight_cobounded`), and the weighted conformal scale
`r √ρ` of the output end chart is `2π` times its square root
(`TauCeti.Floer.positiveEndChartScale_inf_mul_sqrt_cylindricalWeight`). -/
def normSqMulCylindricalWeight (Z : ℂ) : ℝ := ‖Z‖ ^ 2 * ((‖Z‖ ^ 2)⁻¹ + (‖Z - 1‖ ^ 2)⁻¹)

theorem normSqMulCylindricalWeight_apply (Z : ℂ) :
    normSqMulCylindricalWeight Z = ‖Z‖ ^ 2 * ((‖Z‖ ^ 2)⁻¹ + (‖Z - 1‖ ^ 2)⁻¹) := (rfl)

/-- In terms of the point `z` of the plane, `|Z|² ρ(Z)` is `Complex.normSq Z * ρ(z)`. -/
theorem normSqMulCylindricalWeight_equivRealProdCLM_symm (z : ℝ × ℝ) :
    normSqMulCylindricalWeight (Complex.equivRealProdCLM.symm z) =
      Complex.normSq (Complex.equivRealProdCLM.symm z) * cylindricalWeight z := by
  rw [normSqMulCylindricalWeight_apply, cylindricalWeight_apply, Complex.normSq_eq_norm_sq,
    Complex.normSq_eq_norm_sq]

/-- In terms of the point `z` of the plane, `√(|Z|² ρ(Z)) = |Z| √ρ(z)`. -/
theorem sqrt_normSqMulCylindricalWeight_eq (z : ℝ × ℝ) :
    √(normSqMulCylindricalWeight (Complex.equivRealProdCLM.symm z)) =
      ‖Complex.equivRealProdCLM.symm z‖ * √(cylindricalWeight z) := by
  rw [normSqMulCylindricalWeight_equivRealProdCLM_symm, Complex.normSq_eq_norm_sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- Away from `0`, `|Z|² ρ(Z) = 1 + |Z|² / |Z - 1|²` is at least `1`. -/
theorem one_le_normSqMulCylindricalWeight {Z : ℂ} (hZ : Z ≠ 0) :
    1 ≤ normSqMulCylindricalWeight Z := by
  rw [normSqMulCylindricalWeight_apply, mul_add,
    mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 hZ))]
  exact le_add_of_nonneg_right (by positivity)

/-- Far out, `|Z|² ρ(Z)` tends to `2`: near `∞` the cylindrical weight `|Z|⁻² + |Z - 1|⁻²` is about
`2 |Z|⁻²`. -/
theorem tendsto_normSqMulCylindricalWeight_cobounded :
    Tendsto normSqMulCylindricalWeight (Bornology.cobounded ℂ) (𝓝 2) := by
  have he : Tendsto Complex.equivRealProdCLM (Bornology.cobounded ℂ) (cocompact (ℝ × ℝ)) := by
    rw [Metric.cobounded_eq_cocompact, ← Complex.equivRealProdCLM.toHomeomorph.map_cocompact]
    exact tendsto_map
  have h := (tendsto_normSq_mul_cylindricalWeight_add 0).comp he
  simp only [add_zero, comp_def, ← normSqMulCylindricalWeight_equivRealProdCLM_symm,
    ContinuousLinearEquiv.symm_apply_apply] at h
  exact h

/-- The weighted conformal scale `r √ρ` of the output end chart is `2π √(|Z|² ρ(Z))`. -/
theorem positiveEndChartScale_inf_mul_sqrt_cylindricalWeight (ζ : ℝ × ℝ) :
    positiveEndChartScale inf ζ * √(cylindricalWeight (positiveEndChart inf ζ)) =
      2 * π * √(normSqMulCylindricalWeight
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))) := by
  rw [positiveEndChartScale_apply, endCenter_inf, sub_zero, sqrt_normSqMulCylindricalWeight_eq]
  ring

/-- Far out, `|Z|² ρ(Z)` is `1 + |(1 - Z⁻¹)⁻¹|²`, a continuous function of `Z⁻¹` near `0`. -/
theorem normSqMulCylindricalWeight_eq_one_add {Z : ℂ} (hZ : Z ≠ 0) (hZ1 : Z ≠ 1) :
    normSqMulCylindricalWeight Z = 1 + ‖(1 - Z⁻¹)⁻¹‖ ^ 2 := by
  have h1 : (1 - Z⁻¹)⁻¹ = Z / (Z - 1) := by
    field_simp [sub_ne_zero.2 hZ1]
  have hZn : ‖Z‖ ≠ 0 := norm_ne_zero_iff.2 hZ
  rw [normSqMulCylindricalWeight_apply, h1, norm_div, mul_add, mul_inv_cancel₀ (pow_ne_zero 2 hZn),
    div_pow, div_eq_mul_inv]

/-- **The conformal factor on the output end.** Far out on the output end `∞`, the weighted
conformal scale `r √ρ` of the end chart, the conformal factor of the cylindrical metric
`ρ (ds² + dt²)` read in the chart, tends to `2π √2`, uniformly in the angular coordinate: near
`∞` the cylindrical weight `|w|⁻² + |w - 1|⁻²` is about `2 |w|⁻²`. -/
theorem tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf :
    Tendsto (fun ζ ↦ (positiveEndBandChart inf).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart inf).chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π * √2)) := by
  simp_rw [positiveEndBandChart_scale, positiveEndBandChart_chart,
    positiveEndChartScale_inf_mul_sqrt_cylindricalWeight]
  refine Tendsto.const_mul (2 * π) ?_
  -- The point of the end tends to `∞`, where `|w|² ρ(w) → 2`.
  have h := tendsto_norm_atTop_iff_cobounded.1
    tendsto_norm_equivRealProdCLM_symm_positiveEndChart_inf
  exact (tendsto_normSqMulCylindricalWeight_cobounded.comp h).sqrt

end Limit

end TauCeti.Floer
