/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Analysis.Sobolev.Cylinder
public import TauCeti.Analysis.Sobolev.JetOperator
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.Algebra.Order.Floor.Ring
import TauCeti.LinearAlgebra.Determinant.Prod
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Transfer between the cylinder and a planar domain along a conformal band chart

Operators on a punctured Riemann surface with cylindrical ends are compared with operators on the
cylinder `ℝ × S¹` through the charts of the ends. This file treats one such chart, written in a
coordinate of the plane: a **conformal band chart** of a domain `U ⊆ ℝ × ℝ`
(`TauCeti.ConformalBandChart`) is a `C¹` map `φ` from the cylinder, of period one in the angular
coordinate, whose derivative is everywhere a rotation followed by multiplication by a positive
continuous **conformal scale** `r`, and which maps the band `ℝ × [0, 1)` bijectively onto the plane
with one point, the **center** `c`, removed. Its inverse on the band is given by the **band
coordinates** `ψ`, normalised to send the center to `0`, and `U` has full measure. The end lifts
of the PSS planes and the end charts of the pair of pants are conformal band charts.

* **The `L²` isometry.** By the change of variables formula
  (`TauCeti.ConformalBandChart.lintegral_eq`), `h ↦ (h / r) ∘ ψ` is a linear isometric
  equivalence `TauCeti.ConformalBandChart.lpEquiv` from `L²` of the strip `ℝ × [0, 1]` onto `L²(U)`,
  with inverse `g ↦ r · (g ∘ φ)`. Since the `L²` norm of `D ξ` for a first-order operator
  `D = ∂s + J ∂t + C` is conformally invariant, this is the change of variables for the values of
  first-order operators. It carries the part of the strip beyond a height `a` to the part of `U`
  whose first band coordinate is at least `a`
  (`TauCeti.ConformalBandChart.lpEquiv_indicatorMultiplication`). More generally, for a measure
  `μ` on `U` that pulls back along the chart to the density `|a|ᵖ` on the strip, an **`Lᵖ` scale**
  `a` (`TauCeti.ConformalBandChart.IsLpScale`), `h ↦ (h / a) ∘ ψ` is a linear isometric
  equivalence `TauCeti.ConformalBandChart.IsLpScale.lpEquiv` from `Lᵖ` of the strip onto
  `Lᵖ(U, μ)`; the `L²` isometry is the one of the conformal scale
  (`TauCeti.ConformalBandChart.isLpScale_scale`).
* **Transfer of sections.** For a cutoff `β` on the plane, a test section `ξ` of the cylinder
  becomes the section `β · (ξ ∘ ψ)` of `U`, set to `0` at the center
  (`TauCeti.ConformalBandChart.transferSection`). By the chain rule its conformal jet
  `(√ρ ξ', ∂s ξ', ∂t ξ')` at `φ(ζ)` is `1 / r(ζ)` times a linear image of the jet
  `(ξ, ∂s ξ, ∂t ξ)` of `ξ` at `ζ`, under the **jet coefficient of the transfer**
  `TauCeti.ConformalBandChart.transferCoeff`
  (`TauCeti.ConformalBandChart.jet_smul_comp_bandCoord_chart`).
  This coefficient is `β(φ)` times the one for the cutoff `1`, plus a term that only reads the
  value of a jet and involves the derivative of `β`
  (`TauCeti.ConformalBandChart.transferCoeff_apply_eq_smul_add`), so where `β` is `1` to first
  order it is the one for the cutoff `1` (`TauCeti.ConformalBandChart.transferCoeff_eq_of_eq_one`),
  and where `β` vanishes to first order it vanishes
  (`TauCeti.ConformalBandChart.transferCoeff_eq_zero_of_eq_zero`).
  The weight enters it only through the factor `r √ρ` in front of the value of a jet, and the
  coefficient field of a first-order operator on the conformal jets of `ρ` only through the factor
  `ρ^(-1/2)` in front of its zeroth-order part, so their composite does not depend on the weight
  (`TauCeti.ConformalBandChart.firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq`).
  Its norm is at most `r √ρ |β| + r ‖dβ‖ + 2 |β|`
  (`TauCeti.ConformalBandChart.norm_transferCoeff_le`), and where `r √ρ ≥ 1` the coefficient for
  the cutoff `1` loses at most a factor `2`
  (`TauCeti.ConformalBandChart.norm_le_two_mul_norm_transferCoeff_one`).
* **Transfer of `W^{1,2}`.** If the band coordinates read smooth sections of the cylinder as
  smooth maps away from the center, the transfer of a test section of the cylinder is a test
  section of `U` (`TauCeti.ConformalBandChart.transferSection_mem_testSection`). For an essentially
  bounded jet coefficient, its first-order operator followed by the `L²` isometry,
  `TauCeti.ConformalBandChart.transfer`, sends the jet of every test section of the cylinder to
  the conformal jet of its transfer (`TauCeti.ConformalBandChart.transfer_jetLp_ae_eq`). Hence it
  maps `W^{1,2}(ℝ × S¹, V)` into `W^{1,2}_0(U, V)`
  (`TauCeti.ConformalBandChart.transfer_mem_H1`), as the bounded operator
  `TauCeti.ConformalBandChart.transferH1`. The transfer is bounded by any bound of its jet
  coefficient (`TauCeti.ConformalBandChart.norm_transfer_apply_le`).
* **Operators along the transfer.** A first-order operator on `U` with an essentially bounded
  coefficient field `M` on conformal jets, applied after the transfer, is the `L²` isometry applied
  after the first-order operator on the strip with coefficient field
  `ζ ↦ M(φ(ζ)) ∘ transferCoeff ρ β ζ` (`TauCeti.ConformalBandChart.jetOperator_transfer`).
  Conversely, the operator on `U` applied to an `L²` jet and read back along the chart by the
  inverse isometry is the operator of `M ∘ φ` on the read jet
  (`TauCeti.ConformalBandChart.lpEquiv_symm_jetOperator`). Both hold for the `Lᵖ` isometry of
  any `Lᵖ` scale (`TauCeti.ConformalBandChart.IsLpScale.jetOperator_lpEquiv_jetOperator`,
  `TauCeti.ConformalBandChart.IsLpScale.lpEquiv_symm_jetOperator`).

## Main definitions

* `TauCeti.ConformalBandChart`: a conformal band chart of a domain of the plane.
* `TauCeti.ConformalBandChart.IsLpScale`: a scale for `Lᵖ` of a measure on the domain along the
  chart.
* `TauCeti.ConformalBandChart.IsLpScale.lpEquiv`: the `Lᵖ` isometry of an `Lᵖ` scale between the
  strip and the domain.
* `TauCeti.ConformalBandChart.lpEquiv`: the `L²` isometry between the strip and the domain.
* `TauCeti.ConformalBandChart.transferCoeff`: the jet coefficient of the transfer.
* `TauCeti.ConformalBandChart.transfer`: the transfer of `L²` jets along the chart.
* `TauCeti.ConformalBandChart.transferH1`: the transfer as an operator from `W^{1,2}` of the
  cylinder to `W^{1,2}_0(U)`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

namespace TauCeti

/-- A **conformal band chart** of a domain `U` of the plane `ℝ × ℝ`: a `C¹` map `φ` from the
cylinder, of period one in the angular coordinate, whose derivative at every point is a rotation
followed by multiplication by a positive continuous conformal scale `r`, and which maps the band
`ℝ × [0, 1)` bijectively onto the plane with one point, the center `c`, removed, with inverse the
band coordinates `ψ`, which send the center to `0`. The domain `U` has full measure. Since the
derivative of `φ` is a rotation followed by multiplication by `r`, the Jacobian of `φ` is `r²`
(`ConformalBandChart.det_fderiv_chart`). -/
structure ConformalBandChart (U : Set (ℝ × ℝ)) where
  /-- The chart `φ`, from the cylinder to the plane. -/
  chart : ℝ × ℝ → ℝ × ℝ
  /-- The conformal scale `r = |dφ|`. -/
  scale : ℝ × ℝ → ℝ
  /-- The band coordinates `ψ`, the inverse of the chart on the band `ℝ × [0, 1)`. -/
  bandCoord : ℝ × ℝ → ℝ × ℝ
  /-- The center: the point of the plane that the chart misses. -/
  center : ℝ × ℝ
  contDiff_chart : ContDiff ℝ 1 chart
  chart_add_one (s t : ℝ) : chart (s, t + 1) = chart (s, t)
  continuous_scale : Continuous scale
  scale_pos (ζ : ℝ × ℝ) : 0 < scale ζ
  /-- The derivative of the chart along `(0, 1)` is `dφ(ζ)(1, 0)` turned by a right angle. -/
  fderiv_chart_zero_one (ζ : ℝ × ℝ) : fderiv ℝ chart ζ (0, 1) =
    (-(fderiv ℝ chart ζ (1, 0)).2, (fderiv ℝ chart ζ (1, 0)).1)
  sq_scale (ζ : ℝ × ℝ) :
    scale ζ ^ 2 = (fderiv ℝ chart ζ (1, 0)).1 ^ 2 + (fderiv ℝ chart ζ (1, 0)).2 ^ 2
  chart_ne_center (ζ : ℝ × ℝ) : chart ζ ≠ center
  measurable_bandCoord : Measurable bandCoord
  bandCoord_mem (z : ℝ × ℝ) : bandCoord z ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1
  chart_bandCoord {z : ℝ × ℝ} (hz : z ≠ center) : chart (bandCoord z) = z
  bandCoord_chart {ζ : ℝ × ℝ} (hζ : ζ.2 ∈ Ico (0 : ℝ) 1) : bandCoord (chart ζ) = ζ
  /-- The band coordinates of the center, which the chart misses, are normalised to `0`. -/
  bandCoord_center : bandCoord center = 0
  ae_mem : ∀ᵐ z, z ∈ U

namespace ConformalBandChart

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U)

/-! ### The chart and its band coordinates -/

theorem continuous_chart : Continuous Φ.chart :=
  Φ.contDiff_chart.continuous

theorem differentiable_chart : Differentiable ℝ Φ.chart :=
  Φ.contDiff_chart.differentiable one_ne_zero

/-- **The Jacobian of a conformal band chart** is the square of its conformal scale: the
derivative `dφ(ζ)` has the matrix `[[a, -b], [b, a]]` for `(a, b) = dφ(ζ)(1, 0)`, and
`r² = a² + b²`. -/
theorem det_fderiv_chart (ζ : ℝ × ℝ) : (fderiv ℝ Φ.chart ζ).det = Φ.scale ζ ^ 2 := by
  rw [ContinuousLinearMap.det, LinearMap.det_finTwoProd, ContinuousLinearMap.coe_coe,
    Φ.fderiv_chart_zero_one, Φ.sq_scale]
  ring

/-- Each component of `dφ(ζ)(1, 0)` is at most the conformal scale in absolute value. -/
theorem abs_fst_fderiv_chart_le (ζ : ℝ × ℝ) : |(fderiv ℝ Φ.chart ζ (1, 0)).1| ≤ Φ.scale ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (Φ.sq_scale ζ).symm)
    (Φ.scale_pos ζ).le

/-- Each component of `dφ(ζ)(1, 0)` is at most the conformal scale in absolute value. -/
theorem abs_snd_fderiv_chart_le (ζ : ℝ × ℝ) : |(fderiv ℝ Φ.chart ζ (1, 0)).2| ≤ Φ.scale ζ :=
  abs_le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (Φ.sq_scale ζ).symm)
    (Φ.scale_pos ζ).le

/-- The derivative `∂s φ` of a conformal band chart, read in `ℂ`, has norm its conformal scale. -/
theorem norm_equivRealProdCLM_symm_fderiv_chart (ζ : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0))‖ = Φ.scale ζ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Φ.scale_pos ζ).le, Φ.sq_scale, Complex.sq_norm,
    Complex.normSq_apply]
  simp only [Complex.equivRealProdCLM_symm_apply_re, Complex.equivRealProdCLM_symm_apply_im]
  ring

/-- **The coefficient field is bounded by the field read along the chart.** Where the weighted
conformal scale `r √ρ` is at least `1`, the zeroth-order term `(√ρ)⁻¹ x` on conformal jets is at
most the term `i conj(φ') x` read along the chart `φ`. -/
theorem norm_inv_sqrt_smul_le_norm_I_mul_conj_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (hρ : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) (x : E) :
    ‖(√(ρ (Φ.chart ζ)))⁻¹ • x‖ ≤
      ‖(Complex.I * conj (Complex.equivRealProdCLM.symm (fderiv ℝ Φ.chart ζ (1, 0)))) • x‖ := by
  have hs : 0 < √(ρ (Φ.chart ζ)) := pos_of_mul_pos_right (one_pos.trans_le hρ) (Φ.scale_pos ζ).le
  rw [norm_smul, norm_smul, norm_mul, Complex.norm_I, one_mul, RCLike.norm_conj,
    Φ.norm_equivRealProdCLM_symm_fderiv_chart, Real.norm_of_nonneg (by positivity)]
  gcongr
  exact (inv_le_iff_one_le_mul₀ hs).2 hρ

/-- The derivative of the chart sends `(1, 0)` to a vector of norm at most the conformal scale. -/
theorem norm_fderiv_chart_apply_one_zero_le (ζ : ℝ × ℝ) :
    ‖fderiv ℝ Φ.chart ζ (1, 0)‖ ≤ Φ.scale ζ := by
  rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact max_le (Φ.abs_fst_fderiv_chart_le ζ) (Φ.abs_snd_fderiv_chart_le ζ)

/-- The derivative of the chart sends `(0, 1)` to a vector of norm at most the conformal scale. -/
theorem norm_fderiv_chart_apply_zero_one_le (ζ : ℝ × ℝ) :
    ‖fderiv ℝ Φ.chart ζ (0, 1)‖ ≤ Φ.scale ζ := by
  rw [Φ.fderiv_chart_zero_one, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]
  exact max_le (Φ.abs_snd_fderiv_chart_le ζ) (Φ.abs_fst_fderiv_chart_le ζ)

/-- **The derivative of the chart has norm at most twice its conformal scale.** -/
theorem norm_fderiv_chart_le (ζ : ℝ × ℝ) : ‖fderiv ℝ Φ.chart ζ‖ ≤ 2 * Φ.scale ζ := by
  have hr := (Φ.scale_pos ζ).le
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ ?_
  have hy : fderiv ℝ Φ.chart ζ y =
      y.1 • fderiv ℝ Φ.chart ζ (1, 0) + y.2 • fderiv ℝ Φ.chart ζ (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have h10 := Φ.norm_fderiv_chart_apply_one_zero_le ζ
  have h01 := Φ.norm_fderiv_chart_apply_zero_one_le ζ
  have hy1 : ‖y.1‖ ≤ ‖y‖ := norm_fst_le y
  have hy2 : ‖y.2‖ ≤ ‖y‖ := norm_snd_le y
  rw [hy]
  calc ‖y.1 • fderiv ℝ Φ.chart ζ (1, 0) + y.2 • fderiv ℝ Φ.chart ζ (0, 1)‖ ≤
        ‖y.1‖ * Φ.scale ζ + ‖y.2‖ * Φ.scale ζ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;> gcongr
    _ ≤ 2 * Φ.scale ζ * ‖y‖ := by nlinarith

/-- **The derivative of the chart is onto, with a bounded inverse along `(0, 1)`.** It is
multiplication by `a + i b`, of modulus the conformal scale `r`: it sends the vector
`(b, a) / r²`, of norm at most `1 / r`, to `(0, 1)`. -/
theorem exists_fderiv_chart_eq_zero_one (ζ : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, fderiv ℝ Φ.chart ζ y = (0, 1) ∧ ‖y‖ ≤ (Φ.scale ζ)⁻¹ := by
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  set r := Φ.scale ζ
  have hr : 0 < r := Φ.scale_pos ζ
  have hab : a ^ 2 + b ^ 2 = r ^ 2 := (Φ.sq_scale ζ).symm
  refine ⟨(r ^ 2)⁻¹ • (b, a), ?_, ?_⟩
  · have hsplit : ((r ^ 2)⁻¹ • (b, a) : ℝ × ℝ) =
        ((r ^ 2)⁻¹ * b) • ((1 : ℝ), (0 : ℝ)) + ((r ^ 2)⁻¹ * a) • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, map_smul, Φ.fderiv_chart_zero_one]
    ext
    · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
      field_simp
      linarith
  · -- `(b, a)` has the norm of the image `(-b, a)` of `(0, 1)`.
    have hmax : ‖((b, a) : ℝ × ℝ)‖ ≤ r := by
      have h := Φ.norm_fderiv_chart_apply_zero_one_le ζ
      rw [Φ.fderiv_chart_zero_one, Prod.norm_def, norm_neg] at h
      rw [Prod.norm_def]
      exact h
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (r ^ 2)⁻¹ * ‖((b, a) : ℝ × ℝ)‖ ≤ (r ^ 2)⁻¹ * r := by gcongr
      _ = r⁻¹ := by field_simp

/-- **The derivative of the chart has a bounded inverse along `(1, 0)`.** It is multiplication by
`a + i b`, so it commutes with the rotation `(u, v) ↦ (v, -u)`: the rotation of the preimage `y` of
`(0, 1)` from `TauCeti.ConformalBandChart.exists_fderiv_chart_eq_zero_one`, of the same norm, is a
preimage of `(1, 0)`. -/
theorem exists_fderiv_chart_eq_one_zero (ζ : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, fderiv ℝ Φ.chart ζ y = (1, 0) ∧ ‖y‖ ≤ (Φ.scale ζ)⁻¹ := by
  obtain ⟨y, hy, hyr⟩ := Φ.exists_fderiv_chart_eq_zero_one ζ
  refine ⟨(y.2, -y.1), ?_, ?_⟩
  · have hsplit (u : ℝ × ℝ) : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit y, map_add, map_smul, map_smul, Φ.fderiv_chart_zero_one] at hy
    rw [hsplit (y.2, -y.1), map_add, map_smul, map_smul, Φ.fderiv_chart_zero_one]
    obtain ⟨hy₁, hy₂⟩ := Prod.ext_iff.1 hy
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hy₁ hy₂
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
      linarith
  · rwa [Prod.norm_def, norm_neg, max_comm, ← Prod.norm_def]

/-- **The derivative of the chart is onto, with a bounded inverse.** Every vector `e` is the image
under `dφ(ζ)` of a vector of norm at most `2 ‖e‖ / r(ζ)`: combine the preimages of `(1, 0)` and
`(0, 1)`. -/
theorem exists_fderiv_chart_eq (ζ e : ℝ × ℝ) :
    ∃ y : ℝ × ℝ, fderiv ℝ Φ.chart ζ y = e ∧ ‖y‖ ≤ 2 * ‖e‖ / Φ.scale ζ := by
  have hr := Φ.scale_pos ζ
  obtain ⟨y₁, hy₁, hy₁r⟩ := Φ.exists_fderiv_chart_eq_one_zero ζ
  obtain ⟨y₂, hy₂, hy₂r⟩ := Φ.exists_fderiv_chart_eq_zero_one ζ
  refine ⟨e.1 • y₁ + e.2 • y₂, ?_, ?_⟩
  · rw [map_add, map_smul, map_smul, hy₁, hy₂]
    ext <;> simp
  · calc ‖e.1 • y₁ + e.2 • y₂‖ ≤ ‖e.1‖ * (Φ.scale ζ)⁻¹ + ‖e.2‖ * (Φ.scale ζ)⁻¹ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul] <;> gcongr
      _ ≤ ‖e‖ * (Φ.scale ζ)⁻¹ + ‖e‖ * (Φ.scale ζ)⁻¹ := by
          gcongr
          exacts [norm_fst_le e, norm_snd_le e]
      _ = 2 * ‖e‖ / Φ.scale ζ := by ring

/-- **An upper bound on the weighted conformal scale.** If the area factor `ρ r(ζ)²` of a metric
`ρ (ds² + dt²)` read in the chart is at most `c²`, with `c ≥ 0`, then its weighted conformal scale
`r(ζ) √ρ` is at most `c`. -/
theorem scale_mul_sqrt_le_of_mul_sq_le {ζ : ℝ × ℝ} {ρ c : ℝ} (hc : 0 ≤ c)
    (h : ρ * Φ.scale ζ ^ 2 ≤ c ^ 2) : Φ.scale ζ * √ρ ≤ c :=
  calc Φ.scale ζ * √ρ = √(ρ * Φ.scale ζ ^ 2) := by
        rw [Real.sqrt_mul' _ (sq_nonneg _), Real.sqrt_sq (Φ.scale_pos ζ).le, mul_comm]
    _ ≤ √(c ^ 2) := Real.sqrt_le_sqrt h
    _ = c := Real.sqrt_sq hc

/-- **An upper bound on the area factor.** If the weighted conformal scale `r(ζ) √ρ` of a metric
`ρ (ds² + dt²)` read in the chart is at most `c`, then its area factor `ρ r(ζ)²` is at most `c²`.
This is the converse of `scale_mul_sqrt_le_of_mul_sq_le`. -/
theorem mul_sq_scale_le_sq_of_scale_mul_sqrt_le {ζ : ℝ × ℝ} {ρ c : ℝ}
    (h : Φ.scale ζ * √ρ ≤ c) : ρ * Φ.scale ζ ^ 2 ≤ c ^ 2 := by
  rcases le_or_gt 0 ρ with hρ | hρ
  · calc ρ * Φ.scale ζ ^ 2 = (Φ.scale ζ * √ρ) ^ 2 := by rw [mul_pow, Real.sq_sqrt hρ, mul_comm]
      _ ≤ c ^ 2 := pow_le_pow_left₀ (mul_nonneg (Φ.scale_pos ζ).le (Real.sqrt_nonneg _)) h 2
  · exact (mul_nonpos_of_nonpos_of_nonneg hρ.le (sq_nonneg _)).trans (sq_nonneg c)

section Weighted

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The weighted `t`-derivative is bounded by the derivative in the chart.** For `a ≥ 0`, the
derivative of any map `w` at `φ(ζ)` in the direction `(0, 1)`, divided by `a`, is at most the
derivative of `w ∘ φ` at `ζ` divided by `r(ζ) a`. For a weight `ρ` on the domain and
`a = √ρ(φ(ζ))`, the left side is the derivative along `(0, 1)` in the metric `ρ (ds² + dt²)`. -/
theorem norm_inv_smul_fderiv_apply_le_norm_fderiv_comp_chart_div (w : ℝ × ℝ → V) (ζ : ℝ × ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    ‖a⁻¹ • fderiv ℝ w (Φ.chart ζ) (0, 1)‖ ≤
      ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / (Φ.scale ζ * a) := by
  by_cases hw : DifferentiableAt ℝ w (Φ.chart ζ)
  swap
  · rw [fderiv_zero_of_not_differentiableAt hw, zero_apply, smul_zero, norm_zero]
    have := Φ.scale_pos ζ
    positivity
  obtain ⟨y, hy, hyr⟩ := Φ.exists_fderiv_chart_eq_zero_one ζ
  have heq : fderiv ℝ w (Φ.chart ζ) (0, 1) = fderiv ℝ (w ∘ Φ.chart) ζ y := by
    rw [fderiv_comp ζ hw (Φ.differentiable_chart ζ), ContinuousLinearMap.comp_apply, hy]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha), div_eq_mul_inv, mul_inv]
  calc a⁻¹ * ‖fderiv ℝ (w ∘ Φ.chart) ζ y‖ ≤
      a⁻¹ * (‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * (Φ.scale ζ)⁻¹) := by
        gcongr
        exact (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr)
    _ = ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * ((Φ.scale ζ)⁻¹ * a⁻¹) := by ring

/-- **The derivative in the chart is bounded by the weighted derivative.** For `a > 0`, if the
derivative of `w` at `φ(ζ)` divided by `a` is at most `B`, then the derivative of `w ∘ φ` at `ζ` is
at most `2 B r(ζ) a`. For a weight `ρ` on the domain and `a = √ρ(φ(ζ))`, the hypothesis bounds the
derivative of `w` in the metric `ρ (ds² + dt²)`. -/
theorem norm_fderiv_comp_chart_le {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (Φ.chart ζ)) {a B : ℝ} (ha : 0 < a)
    (hB : ‖a⁻¹ • fderiv ℝ w (Φ.chart ζ)‖ ≤ B) :
    ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ ≤ 2 * B * (Φ.scale ζ * a) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha.le), inv_mul_le_iff₀ ha] at hB
  rw [fderiv_comp ζ hw (Φ.differentiable_chart ζ)]
  calc ‖(fderiv ℝ w (Φ.chart ζ)).comp (fderiv ℝ Φ.chart ζ)‖ ≤
        ‖fderiv ℝ w (Φ.chart ζ)‖ * ‖fderiv ℝ Φ.chart ζ‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (a * B) * (2 * Φ.scale ζ) :=
        mul_le_mul hB (Φ.norm_fderiv_chart_le ζ) (norm_nonneg _) ((norm_nonneg _).trans hB)
    _ = 2 * B * (Φ.scale ζ * a) := by ring

/-- **The derivative is bounded by the derivative in the chart.** The derivative of a map `w`
differentiable at `φ(ζ)` is at most twice the derivative of `w ∘ φ` at `ζ` divided by the conformal
scale `r(ζ)`: every vector `v` is the image under `dφ(ζ)` of a vector of norm at most
`2 ‖v‖ / r(ζ)`. -/
theorem norm_fderiv_le_two_mul_norm_fderiv_comp_chart_div {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (Φ.chart ζ)) :
    ‖fderiv ℝ w (Φ.chart ζ)‖ ≤ 2 * ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / Φ.scale ζ := by
  have hr := Φ.scale_pos ζ
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  obtain ⟨y, hy, hyr⟩ := Φ.exists_fderiv_chart_eq ζ v
  calc ‖fderiv ℝ w (Φ.chart ζ) v‖ = ‖fderiv ℝ (w ∘ Φ.chart) ζ y‖ := by
        rw [← hy, ← ContinuousLinearMap.comp_apply, ← fderiv_comp ζ hw (Φ.differentiable_chart ζ)]
    _ ≤ ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ * (2 * ‖v‖ / Φ.scale ζ) := by gcongr
    _ = 2 * ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / Φ.scale ζ * ‖v‖ := by ring

/-- **The weighted derivative is bounded by the derivative in the chart.** For `a ≥ 0`, the
derivative of a map `w` differentiable at `φ(ζ)`, divided by `a`, is at most twice the derivative of
`w ∘ φ` at `ζ` divided by `r(ζ) a`. For a weight `ρ` on the domain and `a = √ρ(φ(ζ))`, the left side
is the derivative of `w` in the metric `ρ (ds² + dt²)`. -/
theorem norm_inv_smul_fderiv_le_two_mul_norm_fderiv_comp_chart_div {w : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hw : DifferentiableAt ℝ w (Φ.chart ζ)) {a : ℝ} (ha : 0 ≤ a) :
    ‖a⁻¹ • fderiv ℝ w (Φ.chart ζ)‖ ≤
      2 * ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / (Φ.scale ζ * a) := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ha)]
  calc _ ≤ a⁻¹ * (2 * ‖fderiv ℝ (w ∘ Φ.chart) ζ‖ / Φ.scale ζ) := by
        gcongr
        exact Φ.norm_fderiv_le_two_mul_norm_fderiv_comp_chart_div hw
    _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring

end Weighted

/-- A map of period one in the angular coordinate, read in the band coordinates and then in the
chart, is the map itself. -/
theorem apply_bandCoord_chart {α : Type*} {ξ : ℝ × ℝ → α} (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (ζ : ℝ × ℝ) : ξ (Φ.bandCoord (Φ.chart ζ)) = ξ ζ := by
  obtain ⟨s, t⟩ := ζ
  have hφ : Φ.chart (s, Int.fract t) = Φ.chart (s, t) :=
    Periodic.apply_fract (f := fun t ↦ Φ.chart (s, t)) (fun t ↦ Φ.chart_add_one s t) t
  rw [← hφ, Φ.bandCoord_chart ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩]
  exact Periodic.apply_fract (f := fun t ↦ ξ (s, t)) (fun t ↦ hξp s t) t

/-- A map of period one in the angular coordinate, read in the band coordinates and then in the
chart, is the map itself. -/
theorem comp_bandCoord_comp_chart {α : Type*} {ξ : ℝ × ℝ → α}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) : (ξ ∘ Φ.bandCoord) ∘ Φ.chart = ξ :=
  funext (Φ.apply_bandCoord_chart hξp)

/-- The band coordinates recover the height of a point of the cylinder from its image under the
chart. -/
@[simp]
theorem fst_bandCoord_chart (ζ : ℝ × ℝ) : (Φ.bandCoord (Φ.chart ζ)).1 = ζ.1 :=
  Φ.apply_bandCoord_chart (ξ := Prod.fst) (fun _ _ ↦ rfl) ζ

/-- The part of `U` beyond the height `R` of the chart, the points whose first band coordinate is
at least `R`, is measurable. -/
theorem measurableSet_le_fst_bandCoord (R : ℝ) :
    MeasurableSet {z : ℝ × ℝ | R ≤ (Φ.bandCoord z).1} :=
  measurableSet_le measurable_const Φ.measurable_bandCoord.fst

/-- The chart is injective on the band `ℝ × [0, 1)`. -/
theorem injOn_chart : InjOn Φ.chart ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) := fun ζ hζ η hη h ↦ by
  rw [← Φ.bandCoord_chart hζ.2, h, Φ.bandCoord_chart hη.2]

/-- The chart maps the band `ℝ × [0, 1)` onto the plane with the center removed. -/
theorem image_chart : Φ.chart '' ((univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1) = {z | z ≠ Φ.center} :=
  Set.ext fun z ↦ ⟨fun ⟨ζ, _, hζ⟩ ↦ hζ ▸ Φ.chart_ne_center ζ,
    fun hz ↦ ⟨Φ.bandCoord z, Φ.bandCoord_mem z, Φ.chart_bandCoord hz⟩⟩

/-! ### The change of variables along the chart -/

/-- Lebesgue measure on `U` is Lebesgue measure on the plane with the center removed. -/
theorem volume_restrict_eq : volume.restrict U = volume.restrict {z | z ≠ Φ.center} := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [Measure.restrict_eq_self_of_ae_mem Φ.ae_mem,
    Measure.restrict_eq_self_of_ae_mem (Measure.ae_ne volume Φ.center)]

/-- Almost every point of `U` is not the center. -/
theorem ae_ne_center : ∀ᵐ z ∂(volume.restrict U), z ≠ Φ.center := by
  rw [Φ.volume_restrict_eq]
  exact ae_restrict_mem (isOpen_ne_fun continuous_id continuous_const).measurableSet

/-- **Change of variables along a conformal band chart.** The integral of a function over `U` is
the integral over the strip `ℝ × [0, 1]` of the function read in the chart `φ`, times the Jacobian
`r²` of `φ`. -/
theorem lintegral_eq (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z in U, G z =
      ∫⁻ ζ, ENNReal.ofReal (Φ.scale ζ ^ 2) * G (Φ.chart ζ) ∂StripSobolev.stripMeasure := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  rw [Φ.volume_restrict_eq, ← Φ.image_chart,
    lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (MeasurableSet.univ.prod measurableSet_Ico)
      (fun ζ _ ↦ (Φ.differentiable_chart ζ).hasFDerivAt.hasFDerivWithinAt) Φ.injOn_chart,
    StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
  refine lintegral_congr fun ζ ↦ ?_
  rw [Φ.det_fderiv_chart, abs_of_pos (pow_pos (Φ.scale_pos ζ) 2)]

/-- The chart is quasi-measure-preserving from the strip to `U`. -/
theorem quasiMeasurePreserving_chart :
    QuasiMeasurePreserving Φ.chart StripSobolev.stripMeasure (volume.restrict U) := by
  have hm : Measurable Φ.chart := Φ.continuous_chart.measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply hm hA]
  have h := Φ.lintegral_eq (A.indicator 1)
  rw [lintegral_indicator_one hA, h0] at h
  have hmeas : Measurable fun ζ ↦ ENNReal.ofReal (Φ.scale ζ ^ 2) * A.indicator 1 (Φ.chart ζ) :=
    (ENNReal.measurable_ofReal.comp (Φ.continuous_scale.pow 2).measurable).mul
      ((measurable_one.indicator hA).comp hm)
  refine measure_eq_zero_iff_ae_notMem.2 (((lintegral_eq_zero_iff hmeas).1 h.symm).mono
    fun ζ hζ hζA ↦ ?_)
  rw [Pi.zero_apply, mul_eq_zero, ENNReal.ofReal_eq_zero,
    indicator_of_mem (mem_preimage.1 hζA), Pi.one_apply] at hζ
  exact hζ.elim (pow_pos (Φ.scale_pos ζ) 2).not_ge one_ne_zero

/-- The band coordinates are quasi-measure-preserving from `U` to the strip. -/
theorem quasiMeasurePreserving_bandCoord :
    QuasiMeasurePreserving Φ.bandCoord (volume.restrict U) StripSobolev.stripMeasure := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  refine ⟨Φ.measurable_bandCoord.aemeasurable, Measure.AbsolutelyContinuous.mk fun A hA h0 ↦ ?_⟩
  rw [Measure.map_apply Φ.measurable_bandCoord hA, Measure.restrict_eq_self_of_ae_mem Φ.ae_mem]
  set B : Set (ℝ × ℝ) := (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1
  have hAB : volume (A ∩ B) = 0 := by
    rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico, Measure.restrict_apply hA] at h0
    exact h0
  have himage : volume (Φ.chart '' (A ∩ B)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun ζ _ ↦ (Φ.differentiable_chart ζ).differentiableWithinAt) hAB
  refine measure_mono_null (t := Φ.chart '' (A ∩ B) ∪ {Φ.center}) (fun z hz ↦ ?_)
    (measure_union_null himage (measure_singleton _))
  by_cases hzc : z = Φ.center
  · exact Or.inr hzc
  · exact Or.inl ⟨Φ.bandCoord z, ⟨hz, Φ.bandCoord_mem z⟩, Φ.chart_bandCoord hzc⟩

/-! ### `Lᵖ` isometries between the strip and the domain -/

section Lp

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A **scale for `Lᵖ` along a conformal band chart**, for a measure `μ` on `U` and an exponent
`0 < p < ∞`: an almost everywhere measurable and nonzero function `a` on the strip such that the
integral for `μ` is the integral on the strip, with the density `|a|ᵖ`, of the integrand read in
the chart. The measure `μ` is absolutely continuous for Lebesgue measure on `U`, and the chart is
quasi-measure-preserving from the strip to `μ`. Then `h ↦ (h / a) ∘ ψ` is a linear isometric
equivalence from `Lᵖ` of the strip onto `Lᵖ(U, μ)` (`ConformalBandChart.IsLpScale.lpEquiv`). The
conformal scale is a scale for `L²` and Lebesgue measure on `U`
(`ConformalBandChart.isLpScale_scale`). -/
structure IsLpScale (μ : Measure (ℝ × ℝ)) (p : ℝ≥0∞) (a : ℝ × ℝ → ℝ) : Prop where
  ne_zero : p ≠ 0
  ne_top : p ≠ ∞
  absolutelyContinuous : μ ≪ volume.restrict U
  quasiMeasurePreserving_chart : QuasiMeasurePreserving Φ.chart StripSobolev.stripMeasure μ
  aemeasurable : AEMeasurable a StripSobolev.stripMeasure
  ae_ne_zero : ∀ᵐ ζ ∂StripSobolev.stripMeasure, a ζ ≠ 0
  lintegral_eq (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z, G z ∂μ = ∫⁻ ζ, ‖a ζ‖ₑ ^ p.toReal * G (Φ.chart ζ) ∂StripSobolev.stripMeasure

namespace IsLpScale

variable {Φ} {μ : Measure (ℝ × ℝ)} {p : ℝ≥0∞} {a : ℝ × ℝ → ℝ} (ha : Φ.IsLpScale μ p a)
include ha

/-- The band coordinates are quasi-measure-preserving from `U`, with the measure of an `Lᵖ` scale,
to the strip. -/
theorem quasiMeasurePreserving_bandCoord :
    QuasiMeasurePreserving Φ.bandCoord μ StripSobolev.stripMeasure :=
  Φ.quasiMeasurePreserving_bandCoord.mono_left ha.absolutelyContinuous

/-- Almost every point of `U` is not the center, for the measure of an `Lᵖ` scale. -/
theorem ae_ne_center : ∀ᵐ z ∂μ, z ≠ Φ.center :=
  ha.absolutelyContinuous.ae_le Φ.ae_ne_center

/-- Reading a function on `U` in the chart and multiplying by an `Lᵖ` scale carries its `Lᵖ(μ)`
norm to its `Lᵖ` norm on the strip. -/
theorem eLpNorm_smul_comp_chart {g : ℝ × ℝ → W} (hg : AEStronglyMeasurable g μ) :
    eLpNorm (fun ζ ↦ a ζ • g (Φ.chart ζ)) p StripSobolev.stripMeasure = eLpNorm g p μ := by
  have hm : AEStronglyMeasurable (fun ζ ↦ a ζ • g (Φ.chart ζ)) StripSobolev.stripMeasure :=
    ha.aemeasurable.aestronglyMeasurable.smul
      (hg.comp_quasiMeasurePreserving ha.quasiMeasurePreserving_chart)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hg, ha.lintegral_eq]
  congr 1
  refine lintegral_congr fun ζ ↦ ?_
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg]

/-- Reading a function on the strip in the band coordinates and dividing by an `Lᵖ` scale carries
its `Lᵖ` norm on the strip to its `Lᵖ(μ)` norm. -/
theorem eLpNorm_inv_smul_comp_bandCoord {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h StripSobolev.stripMeasure) :
    eLpNorm (fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) p μ =
      eLpNorm h p StripSobolev.stripMeasure := by
  have hm : AEStronglyMeasurable (fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) μ :=
    (ha.aemeasurable.comp_quasiMeasurePreserving
      ha.quasiMeasurePreserving_bandCoord).inv.aestronglyMeasurable.smul
      (hh.comp_quasiMeasurePreserving ha.quasiMeasurePreserving_bandCoord)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal ha.ne_zero ha.ne_top hh, ha.lintegral_eq]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ha.ae_ne_zero, StripSobolev.ae_mem_openStrip] with ζ hζ hζI
  rw [Φ.bandCoord_chart (Ioo_subset_Ico_self hζI.2),
    ← ENNReal.mul_rpow_of_nonneg _ _ ENNReal.toReal_nonneg, ← eNorm_smul, smul_inv_smul₀ hζ]

/-- Reading an `Lᵖ(μ)` function on `U` in the chart and multiplying by an `Lᵖ` scale gives an
`Lᵖ` function on the strip. -/
theorem memLp_smul_comp_chart {g : ℝ × ℝ → W} (hg : MemLp g p μ) :
    MemLp (fun ζ ↦ a ζ • g (Φ.chart ζ)) p StripSobolev.stripMeasure := by
  rw [memLp_iff_eLpNorm_of_ne_zero ha.ne_zero, ha.eLpNorm_smul_comp_chart hg.aestronglyMeasurable]
  exact hg.eLpNorm_lt_top

/-- Reading an `Lᵖ` function on the strip in the band coordinates and dividing by an `Lᵖ` scale
gives an `Lᵖ(μ)` function on `U`. -/
theorem memLp_inv_smul_comp_bandCoord {h : ℝ × ℝ → W} (hh : MemLp h p StripSobolev.stripMeasure) :
    MemLp (fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) p μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero ha.ne_zero,
    ha.eLpNorm_inv_smul_comp_bandCoord hh.aestronglyMeasurable]
  exact hh.eLpNorm_lt_top

variable [Fact (1 ≤ p)]

/-- Reading an `Lᵖ(μ)` function on `U` in the chart, multiplied by an `Lᵖ` scale, as a linear
isometry into `Lᵖ` of the strip. Its inverse is `ConformalBandChart.IsLpScale.lpEquiv`. -/
private def pullLp : Lp W p μ →ₗᵢ[ℝ] Lp W p StripSobolev.stripMeasure where
  toFun g := (ha.memLp_smul_comp_chart (Lp.memLp g)).toLp _
  map_add' g h := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp (g + h))),
      Lp.coeFn_add ((ha.memLp_smul_comp_chart (Lp.memLp g)).toLp _)
        ((ha.memLp_smul_comp_chart (Lp.memLp h)).toLp _),
      MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp g)),
      MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp h)),
      ha.quasiMeasurePreserving_chart.ae (Lp.coeFn_add g h)] with ζ h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₂, Pi.add_apply, h₃, h₄, h₅, Pi.add_apply, smul_add]
  map_smul' c g := by
    refine Lp.ext ?_
    filter_upwards [MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp (c • g))),
      Lp.coeFn_smul c ((ha.memLp_smul_comp_chart (Lp.memLp g)).toLp _),
      MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp g)),
      ha.quasiMeasurePreserving_chart.ae (Lp.coeFn_smul c g)] with ζ h₁ h₂ h₃ h₄
    rw [RingHom.id_apply, h₂, h₁, Pi.smul_apply, h₃, h₄, Pi.smul_apply, smul_comm]
  norm_map' g := by
    rw [LinearMap.coe_mk, AddHom.coe_mk, Lp.norm_toLp,
      ha.eLpNorm_smul_comp_chart (Lp.aestronglyMeasurable g), Lp.norm_def]

private theorem coeFn_pullLp (g : Lp W p μ) :
    ha.pullLp g =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ a ζ • g (Φ.chart ζ) :=
  MemLp.coeFn_toLp (ha.memLp_smul_comp_chart (Lp.memLp g))

private theorem pullLp_toLp (h : Lp W p StripSobolev.stripMeasure) :
    ha.pullLp ((ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h)).toLp _) = h := by
  refine Lp.ext ?_
  filter_upwards [ha.coeFn_pullLp ((ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h)).toLp _),
    ha.quasiMeasurePreserving_chart.ae
      (MemLp.coeFn_toLp (ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h))),
    ha.ae_ne_zero, StripSobolev.ae_mem_openStrip] with ζ h₁ h₂ hζ hζI
  rw [h₁, h₂, Φ.bandCoord_chart (Ioo_subset_Ico_self hζI.2), smul_inv_smul₀ hζ]

/-- **The `Lᵖ` isometry of an `Lᵖ` scale along a conformal band chart.** For `1 ≤ p < ∞` and an
`Lᵖ` scale `a` for the measure `μ` on `U`, the chart `φ` identifies `Lᵖ` of the strip `ℝ × [0, 1]`
isometrically with `Lᵖ(U, μ)`: a function `h` on the strip goes to `z ↦ h(ζ) / a(ζ)` for the band
coordinates `ζ` of `z` (`ConformalBandChart.IsLpScale.coeFn_lpEquiv`), and the inverse multiplies
a function on `U` read in the chart by `a` (`ConformalBandChart.IsLpScale.coeFn_lpEquiv_symm`). -/
def lpEquiv : Lp W p StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W p μ :=
  (LinearIsometryEquiv.ofSurjective ha.pullLp fun h ↦ ⟨_, ha.pullLp_toLp h⟩).symm

/-- The inverse of the `Lᵖ` isometry of an `Lᵖ` scale reads a function on `U` in the chart and
multiplies it by the scale. -/
theorem coeFn_lpEquiv_symm (g : Lp W p μ) :
    ha.lpEquiv.symm g =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ a ζ • g (Φ.chart ζ) := by
  rw [lpEquiv, LinearIsometryEquiv.symm_symm]
  exact ha.coeFn_pullLp g

/-- The `Lᵖ` isometry of an `Lᵖ` scale reads a function on the strip in the band coordinates and
divides it by the scale. -/
theorem coeFn_lpEquiv (h : Lp W p StripSobolev.stripMeasure) :
    ha.lpEquiv h =ᵐ[μ] fun z ↦ (a (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z) := by
  have heq : ha.lpEquiv h = (ha.memLp_inv_smul_comp_bandCoord (Lp.memLp h)).toLp _ := by
    refine ha.lpEquiv.symm.injective ?_
    rw [LinearIsometryEquiv.symm_apply_apply, lpEquiv, LinearIsometryEquiv.symm_symm]
    exact (ha.pullLp_toLp h).symm
  rw [heq]
  exact MemLp.coeFn_toLp _

section JetOperator

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A first-order operator on the strip with an essentially bounded coefficient field `N`, followed
by the `Lᵖ` isometry of an `Lᵖ` scale, reads its argument in the band coordinates. -/
theorem coeFn_lpEquiv_jetOperator {N : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hN : MemLp N ∞ StripSobolev.stripMeasure) (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    ha.lpEquiv (jetOperator p StripSobolev.stripMeasure N f) =ᵐ[μ]
      fun z ↦ (a (Φ.bandCoord z))⁻¹ • N (Φ.bandCoord z) (f (Φ.bandCoord z)) := by
  filter_upwards [ha.coeFn_lpEquiv (jetOperator p StripSobolev.stripMeasure N f),
    ha.quasiMeasurePreserving_bandCoord.ae (coeFn_jetOperator hN f)] with z h₁ h₂
  rw [h₁, h₂]

/-- **First-order operators read along the `Lᵖ` isometry of an `Lᵖ` scale.** A first-order
operator on `U` with a coefficient field `M` essentially bounded for `μ`, applied after the `Lᵖ`
isometry to the value of a first-order operator on the strip with an essentially bounded
coefficient field `N`, is the `Lᵖ` isometry applied to the first-order operator on the strip whose
coefficient field at `ζ` is `M(φ(ζ))` composed with `N(ζ)`. -/
theorem jetOperator_lpEquiv_jetOperator {N : ℝ × ℝ → V × V × V →L[ℝ] V × V × V}
    (hN : MemLp N ∞ StripSobolev.stripMeasure) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ μ) (f : Lp (V × V × V) p StripSobolev.stripMeasure) :
    jetOperator p μ M (ha.lpEquiv (jetOperator p StripSobolev.stripMeasure N f)) =
      ha.lpEquiv (jetOperator p StripSobolev.stripMeasure
        (fun ζ ↦ (M (Φ.chart ζ)).comp (N ζ)) f) := by
  have hMφ : MemLp (fun ζ ↦ (M (Φ.chart ζ)).comp (N ζ)) ∞ StripSobolev.stripMeasure :=
    (hM.comp_quasiMeasurePreserving_top ha.quasiMeasurePreserving_chart).clm_comp ∞ hN
  refine Lp.ext ?_
  filter_upwards [coeFn_jetOperator hM (ha.lpEquiv (jetOperator p StripSobolev.stripMeasure N f)),
    ha.coeFn_lpEquiv_jetOperator hN f, ha.coeFn_lpEquiv_jetOperator hMφ f, ha.ae_ne_center]
    with z h₁ h₂ h₃ hz
  rw [h₁, h₂, h₃, map_smul, ContinuousLinearMap.comp_apply, Φ.chart_bandCoord hz]

/-- **First-order operators read back along the `Lᵖ` isometry of an `Lᵖ` scale.** The value of a
first-order operator on `U` with a coefficient field `M` essentially bounded for `μ`, read back
along the chart by the inverse `Lᵖ` isometry, is the first-order operator on the strip with the
coefficient field `M ∘ φ` applied to the jet read back along the chart. -/
theorem lpEquiv_symm_jetOperator {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ μ)
    (f : Lp (V × V × V) p μ) :
    ha.lpEquiv.symm (jetOperator p μ M f) =
      jetOperator p StripSobolev.stripMeasure (fun ζ ↦ M (Φ.chart ζ)) (ha.lpEquiv.symm f) := by
  have hMφ : MemLp (fun ζ ↦ M (Φ.chart ζ)) ∞ StripSobolev.stripMeasure :=
    hM.comp_quasiMeasurePreserving_top ha.quasiMeasurePreserving_chart
  refine Lp.ext ?_
  filter_upwards [ha.coeFn_lpEquiv_symm (jetOperator p μ M f),
    coeFn_jetOperator hMφ (ha.lpEquiv.symm f), ha.coeFn_lpEquiv_symm f,
    ha.quasiMeasurePreserving_chart.ae (coeFn_jetOperator hM f)] with ζ h₁ h₂ h₃ h₄
  rw [h₁, h₂, h₃, h₄, map_smul]

end JetOperator

end IsLpScale

/-- The conformal scale is a scale for `L²` and Lebesgue measure on `U`: by the change of variables
formula, the integral over `U` is the integral over the strip, with the Jacobian `r²` of the chart,
of the integrand read in the chart. -/
theorem isLpScale_scale : Φ.IsLpScale (volume.restrict U) 2 Φ.scale where
  ne_zero := two_ne_zero
  ne_top := ENNReal.ofNat_ne_top
  absolutelyContinuous := Measure.AbsolutelyContinuous.rfl
  quasiMeasurePreserving_chart := Φ.quasiMeasurePreserving_chart
  aemeasurable := Φ.continuous_scale.measurable.aemeasurable
  ae_ne_zero := ae_of_all _ fun ζ ↦ (Φ.scale_pos ζ).ne'
  lintegral_eq G := by
    rw [Φ.lintegral_eq]
    refine lintegral_congr fun ζ ↦ ?_
    simp [Real.eNorm_eq_ofReal (Φ.scale_pos ζ).le, ENNReal.ofReal_pow (Φ.scale_pos ζ).le]

/-- Reading a function on `U` in the chart and multiplying by the conformal scale preserves its
`L²` norm. -/
theorem eLpNorm_smul_comp_chart {g : ℝ × ℝ → W} (hg : AEStronglyMeasurable g (volume.restrict U)) :
    eLpNorm (fun ζ ↦ Φ.scale ζ • g (Φ.chart ζ)) 2 StripSobolev.stripMeasure =
      eLpNorm g 2 (volume.restrict U) :=
  Φ.isLpScale_scale.eLpNorm_smul_comp_chart hg

/-- Reading a function on the strip in the band coordinates and dividing by the conformal scale
preserves its `L²` norm. -/
theorem eLpNorm_inv_smul_comp_bandCoord {h : ℝ × ℝ → W}
    (hh : AEStronglyMeasurable h StripSobolev.stripMeasure) :
    eLpNorm (fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) 2 (volume.restrict U) =
      eLpNorm h 2 StripSobolev.stripMeasure :=
  Φ.isLpScale_scale.eLpNorm_inv_smul_comp_bandCoord hh

/-- Reading an `L²` function on `U` in the chart and multiplying by the conformal scale gives an
`L²` function on the strip. -/
theorem memLp_smul_comp_chart {g : ℝ × ℝ → W} (hg : MemLp g 2 (volume.restrict U)) :
    MemLp (fun ζ ↦ Φ.scale ζ • g (Φ.chart ζ)) 2 StripSobolev.stripMeasure :=
  Φ.isLpScale_scale.memLp_smul_comp_chart hg

/-- Reading an `L²` function on the strip in the band coordinates and dividing by the conformal
scale gives an `L²` function on `U`. -/
theorem memLp_inv_smul_comp_bandCoord {h : ℝ × ℝ → W} (hh : MemLp h 2 StripSobolev.stripMeasure) :
    MemLp (fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z)) 2 (volume.restrict U) :=
  Φ.isLpScale_scale.memLp_inv_smul_comp_bandCoord hh

/-- **The `L²` isometry along a conformal band chart.** The chart `φ` identifies `L²` of the strip
`ℝ × [0, 1]` isometrically with `L²(U)`: a function `h` on the strip goes to `z ↦ h(ζ) / r(ζ)`
for the band coordinates `ζ` of `z` (`coeFn_lpEquiv`), and the inverse multiplies a function on `U`
read in the chart by the conformal scale `r` (`coeFn_lpEquiv_symm`). This is the change of variables
for the values of first-order operators, whose `L²` norm is conformally invariant. It is the `Lᵖ`
isometry of the conformal scale (`ConformalBandChart.isLpScale_scale`). -/
def lpEquiv : Lp W 2 StripSobolev.stripMeasure ≃ₗᵢ[ℝ] Lp W 2 (volume.restrict U) :=
  Φ.isLpScale_scale.lpEquiv

/-- The `L²` isometry along the chart is the `Lᵖ` isometry of the conformal scale. -/
theorem lpEquiv_def : Φ.lpEquiv (W := W) = Φ.isLpScale_scale.lpEquiv :=
  (rfl)

/-- The inverse of the `L²` isometry along the chart reads a function on `U` in the chart and
multiplies it by the conformal scale. -/
theorem coeFn_lpEquiv_symm (g : Lp W 2 (volume.restrict U)) :
    Φ.lpEquiv.symm g =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ Φ.scale ζ • g (Φ.chart ζ) :=
  Φ.isLpScale_scale.coeFn_lpEquiv_symm g

/-- The `L²` isometry along the chart reads a function on the strip in the band coordinates and
divides it by the conformal scale. -/
theorem coeFn_lpEquiv (h : Lp W 2 StripSobolev.stripMeasure) :
    Φ.lpEquiv h =ᵐ[volume.restrict U] fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ • h (Φ.bandCoord z) :=
  Φ.isLpScale_scale.coeFn_lpEquiv h

/-- Multiplication by a function `β` on `U` is, through the `L²` isometry along the chart,
multiplication by `β` read in the chart. -/
theorem lpEquiv_ae_eq_smul {β : ℝ × ℝ → ℝ} (g : Lp W 2 (volume.restrict U))
    {f : Lp W 2 StripSobolev.stripMeasure}
    (hf : f =ᵐ[StripSobolev.stripMeasure] fun ζ ↦ β (Φ.chart ζ) • Φ.lpEquiv.symm g ζ) :
    Φ.lpEquiv f =ᵐ[volume.restrict U] fun z ↦ β z • g z := by
  filter_upwards [Φ.coeFn_lpEquiv f, Φ.quasiMeasurePreserving_bandCoord.ae hf,
    Φ.quasiMeasurePreserving_bandCoord.ae (Φ.coeFn_lpEquiv_symm g), Φ.ae_ne_center]
    with z h₁ h₂ h₃ hz
  rw [h₁, h₂, h₃, Φ.chart_bandCoord hz, smul_comm, inv_smul_smul₀ (Φ.scale_pos _).ne']

/-- Cutting a strip function off to the part beyond the height `a` and reading it along the chart
is cutting its reading along the chart off to the part of `U` beyond the height `a`. -/
theorem lpEquiv_indicatorMultiplication (a : ℝ) (f : Lp W 2 StripSobolev.stripMeasure) :
    Φ.lpEquiv (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f) =
      Lp.indicatorMultiplication ℝ 2 (Φ.measurableSet_le_fst_bandCoord a) (Φ.lpEquiv f) := by
  have hpull := Φ.lpEquiv_ae_eq_smul (β := {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1}.indicator 1)
    (Φ.lpEquiv f) (by
      rw [LinearIsometryEquiv.symm_apply_apply]
      filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ)
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f] with ζ hζ
      rw [hζ]
      by_cases hζa : a ≤ ζ.1
      · rw [indicator_of_mem (show ζ ∈ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_mem (show Φ.chart ζ ∈ {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1} by
            simpa [fst_bandCoord_chart] using hζa), Pi.one_apply, one_smul]
      · rw [indicator_of_notMem (show ζ ∉ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_notMem (show Φ.chart ζ ∉ {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1} by
            simpa [fst_bandCoord_chart] using hζa), zero_smul])
  refine Lp.ext ?_
  filter_upwards [hpull, Lp.indicatorMultiplication_ae (𝕜 := ℝ)
    (Φ.measurableSet_le_fst_bandCoord a) (Φ.lpEquiv f)] with z h₁ h₂
  rw [h₁, h₂]
  by_cases hz : z ∈ {z : ℝ × ℝ | a ≤ (Φ.bandCoord z).1}
  · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_smul]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_smul]

end Lp

/-! ### Jets read along the chart -/

section Jet

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **jet coefficient of the transfer along a conformal band chart**, for the weight `ρ`. For a
cutoff `β` on the plane and a point `ζ` of the cylinder, with `w = φ(ζ)`, conformal scale `r` and
`(a, b) = dφ(ζ)(1, 0)`, it sends the jet `(x, y, z) = (ξ, ∂s ξ, ∂t ξ)` of a section `ξ` of the
cylinder at `ζ` to `r` times the conformal jet `(√ρ ξ', ∂s ξ', ∂t ξ')` at `w` of `ξ' = β · (ξ ∘ ψ)`,
for the band coordinates `ψ` (`jet_smul_comp_bandCoord_chart`):

`(r √ρ(w) β(w) x, r ∂sβ(w) x + β(w) (a y - b z) / r, r ∂tβ(w) x + β(w) (b y + a z) / r)`. -/
def transferCoeff (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  let w := Φ.chart ζ
  let r := Φ.scale ζ
  let a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  let b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  let P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let I₀ := ContinuousLinearMap.inl ℝ V (V × V)
  let I₁ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  let I₂ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  (r * (√(ρ w) * β w)) • I₀.comp P₀ +
    ((r * fderiv ℝ β w (1, 0)) • I₁.comp P₀ + (β w * a / r) • I₁.comp P₁ -
      (β w * b / r) • I₁.comp P₂) +
    ((r * fderiv ℝ β w (0, 1)) • I₂.comp P₀ + (β w * b / r) • I₂.comp P₁ +
      (β w * a / r) • I₂.comp P₂)

theorem transferCoeff_apply (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) (v : V × V × V) :
    Φ.transferCoeff ρ β ζ v =
      ((Φ.scale ζ * (√(ρ (Φ.chart ζ)) * β (Φ.chart ζ))) • v.1,
        (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (1, 0)) • v.1 +
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) • v.2.1 -
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) • v.2.2,
        (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (0, 1)) • v.1 +
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) • v.2.1 +
          (β (Φ.chart ζ) * (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) • v.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [transferCoeff]

/-- **The jet coefficient of the transfer splits off the cutoff.** The jet coefficient of the
transfer with a cutoff `β` is `β(w)` times the jet coefficient of the transfer with the cutoff
`1`, plus a term which only reads the value of the jet: at `w = φ(ζ)` with conformal scale `r`,
the jet `(x, y, z)` goes to `(0, r ∂sβ(w) x, r ∂tβ(w) x)`. -/
theorem transferCoeff_apply_eq_smul_add (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) (v : V × V × V) :
    Φ.transferCoeff ρ β ζ v =
      β (Φ.chart ζ) • Φ.transferCoeff ρ (fun _ ↦ 1) ζ v +
        (0, (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (1, 0)) • v.1,
          (Φ.scale ζ * fderiv ℝ β (Φ.chart ζ) (0, 1)) • v.1) := by
  simp only [transferCoeff_apply, fderiv_const_apply, zero_apply,
    mul_zero, zero_smul, zero_add, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, add_zero] <;> module

/-- Where a cutoff `β` is `1` to first order, at `φ(ζ)`, the jet coefficient of the transfer with
`β` at `ζ` is that of the transfer with the cutoff `1`. -/
theorem transferCoeff_eq_of_eq_one {ρ β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (h1 : β (Φ.chart ζ) = 1)
    (h0 : fderiv ℝ β (Φ.chart ζ) = 0) :
    Φ.transferCoeff (V := V) ρ β ζ = Φ.transferCoeff ρ (fun _ ↦ 1) ζ := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [transferCoeff_apply_eq_smul_add, h1, h0]
  simp

/-- Where a cutoff `β` vanishes to first order, at `φ(ζ)`, the jet coefficient of the transfer with
`β` at `ζ` vanishes. -/
theorem transferCoeff_eq_zero_of_eq_zero {ρ β : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ} (h0 : β (Φ.chart ζ) = 0)
    (h0' : fderiv ℝ β (Φ.chart ζ) = 0) :
    Φ.transferCoeff (V := V) ρ β ζ = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [transferCoeff_apply_eq_smul_add, h0, h0']
  simp

/-- **Changing the weight does not change an operator read along the chart.** Let `w = φ(ζ)`. The
coefficient field `∂s + A ∂t + k L` of a first-order operator on conformal jets, composed with the
jet coefficient of the transfer for the weight `ρ`, only sees the weight through the product
`k √ρ(w)`: for two weights `ρ₁`, `ρ₂` and scalars with `k₁ √ρ₁(w) = k₂ √ρ₂(w)` the composites
agree. With `kᵢ = ρᵢ(w)^(-1/2)`, as for the coefficient fields on the conformal jets of `ρᵢ`, this
is the statement that the operator read in the cylindrical coordinates of the chart does not depend
on the weight. -/
theorem firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq (A L : V →L[ℝ] V)
    {ρ₁ ρ₂ β : ℝ × ℝ → ℝ} {k₁ k₂ : ℝ} {ζ : ℝ × ℝ}
    (hk : k₁ * √(ρ₁ (Φ.chart ζ)) = k₂ * √(ρ₂ (Φ.chart ζ))) :
    (firstOrderJetCoeff A (k₁ • L)).comp (Φ.transferCoeff ρ₁ β ζ) =
      (firstOrderJetCoeff A (k₂ • L)).comp (Φ.transferCoeff ρ₂ β ζ) := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, firstOrderJetCoeff_apply, transferCoeff_apply,
    smul_apply, map_smul, smul_smul]
  congr 2
  linear_combination (Φ.scale ζ * β (Φ.chart ζ)) * hk

/-- **Derivatives along a conformal band chart.** Let `ξ` be a section of the cylinder of period
one in the angular coordinate, differentiable at `ζ`, whose reading `ξ ∘ ψ` in the band
coordinates is differentiable at `w = φ(ζ)`. With conformal scale `r` and `(a, b) = dφ(ζ)(1, 0)`,
the partial derivatives of `ξ ∘ ψ` at `w` are `(a ∂s ξ - b ∂t ξ) / r²` and
`(b ∂s ξ + a ∂t ξ) / r²`, the derivatives of `ξ` at `ζ` read through the inverse of the rotation
and dilation `dφ(ζ)`. -/
theorem fderiv_comp_bandCoord_chart {ξ : ℝ × ℝ → V} (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    {ζ : ℝ × ℝ} (hξd : DifferentiableAt ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ)) :
    fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ) (1, 0) =
        (Φ.scale ζ ^ 2)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).1 • fderiv ℝ ξ ζ (1, 0) -
          (fderiv ℝ Φ.chart ζ (1, 0)).2 • fderiv ℝ ξ ζ (0, 1)) ∧
      fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ) (0, 1) =
        (Φ.scale ζ ^ 2)⁻¹ • ((fderiv ℝ Φ.chart ζ (1, 0)).2 • fderiv ℝ ξ ζ (1, 0) +
          (fderiv ℝ Φ.chart ζ (1, 0)).1 • fderiv ℝ ξ ζ (0, 1)) := by
  set L := fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ)
  -- The chain rule for `(ξ ∘ ψ) ∘ φ = ξ` expresses the derivatives of `ξ` through `L`.
  have hchain (v : ℝ × ℝ) : fderiv ℝ ξ ζ v = L (fderiv ℝ Φ.chart ζ v) := by
    have h := fderiv_comp ζ hξd (Φ.differentiable_chart ζ)
    rw [Φ.comp_bandCoord_comp_chart hξp] at h
    rw [h, ContinuousLinearMap.comp_apply]
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2
  have hab : fderiv ℝ Φ.chart ζ (1, 0) = (a, b) := Prod.mk.eta.symm
  have hr2 : Φ.scale ζ ^ 2 = a ^ 2 + b ^ 2 := Φ.sq_scale ζ
  have h2 : a ^ 2 + b ^ 2 ≠ 0 := hr2 ▸ pow_ne_zero 2 (Φ.scale_pos ζ).ne'
  have hlin (c d : ℝ) : L (c, d) = c • L (1, 0) + d • L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
  have hs : fderiv ℝ ξ ζ (1, 0) = a • L (1, 0) + b • L (0, 1) := by
    rw [hchain, hab, hlin]
  have ht : fderiv ℝ ξ ζ (0, 1) = -b • L (1, 0) + a • L (0, 1) := by
    rw [hchain, Φ.fderiv_chart_zero_one, hlin]
  rw [hs, ht, hr2]
  constructor <;> rw [eq_inv_smul_iff₀ h2] <;> module

/-- **Jets along a conformal band chart.** Let `ξ` be a section of the cylinder of period one in
the angular coordinate, differentiable at `ζ`, whose reading `ξ ∘ ψ` in the band coordinates is
differentiable at `w = φ(ζ)`, and `β` a function differentiable at `w`. Then the conformal jet of
`β · (ξ ∘ ψ)` at `w` is the image of the jet of `ξ` at `ζ` under the jet coefficient of the
transfer, divided by the conformal scale. -/
theorem jet_smul_comp_bandCoord_chart (ρ : ℝ × ℝ → ℝ) {β : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V}
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {ζ : ℝ × ℝ}
    (hξd : DifferentiableAt ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ))
    (hβ : DifferentiableAt ℝ β (Φ.chart ζ)) :
    ConformalSobolev.jet ρ (fun z ↦ β z • ξ (Φ.bandCoord z)) (Φ.chart ζ) =
      (Φ.scale ζ)⁻¹ • Φ.transferCoeff ρ β ζ (StripSobolev.jet ξ ζ) := by
  have hFw : ξ (Φ.bandCoord (Φ.chart ζ)) = ξ ζ := Φ.apply_bandCoord_chart hξp ζ
  -- The Leibniz rule for `β · (ξ ∘ ψ)`.
  have hβF (v : ℝ × ℝ) :
      fderiv ℝ (fun z ↦ β z • ξ (Φ.bandCoord z)) (Φ.chart ζ) v =
        fderiv ℝ β (Φ.chart ζ) v • ξ ζ +
          β (Φ.chart ζ) • fderiv ℝ (ξ ∘ Φ.bandCoord) (Φ.chart ζ) v := by
    rw [fderiv_fun_smul (f := fun z ↦ ξ (Φ.bandCoord z)) hβ hξd, ← hFw]
    simp [add_comm, Function.comp_def]
  obtain ⟨hX, hY⟩ := Φ.fderiv_comp_bandCoord_chart hξp hξd
  have hr : Φ.scale ζ ≠ 0 := (Φ.scale_pos ζ).ne'
  rw [ConformalSobolev.jet_apply, StripSobolev.jet_apply, transferCoeff_apply, hβF, hβF, hX, hY,
    hFw]
  simp only [Prod.smul_mk, smul_add, smul_sub, smul_smul, inv_mul_cancel_left₀ hr]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> module

/-- A bound on the jet coefficient of the transfer along a conformal band chart, at `w = φ(ζ)`
with conformal scale `r`: `r √ρ(w) |β(w)| + r ‖dβ(w)‖ + 2 |β(w)|`. -/
theorem norm_transferCoeff_le (ρ β : ℝ × ℝ → ℝ) (ζ : ℝ × ℝ) :
    ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤
      Φ.scale ζ * (√(ρ (Φ.chart ζ)) * |β (Φ.chart ζ)|) +
        Φ.scale ζ * ‖fderiv ℝ β (Φ.chart ζ)‖ + 2 * |β (Φ.chart ζ)| := by
  set w := Φ.chart ζ with hw_def
  set r := Φ.scale ζ with hr_def
  have hr : 0 < r := Φ.scale_pos ζ
  have hd (v : ℝ × ℝ) (hv : ‖v‖ = 1) : |r * fderiv ℝ β w v| ≤ r * ‖fderiv ℝ β w‖ := by
    rw [abs_mul, abs_of_pos hr]
    gcongr
    simpa [hv] using (fderiv ℝ β w).le_opNorm v
  have hcoef (c : ℝ) (hc : |c| ≤ r) : |β w * c / r| ≤ |β w| := by
    rw [abs_div, abs_mul, abs_of_pos hr, div_le_iff₀ hr]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  have hβa := hcoef _ (Φ.abs_fst_fderiv_chart_le ζ)
  have hβb := hcoef _ (Φ.abs_snd_fderiv_chart_le ζ)
  have hκ : 0 ≤ r * (√(ρ w) * |β w|) := by positivity
  have hdβ : 0 ≤ r * ‖fderiv ℝ β w‖ := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  have h₁ : ‖v.1‖ ≤ ‖v‖ := norm_fst_le v
  have h₂ : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have h₃ : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  -- The last two components combine the components of `v` with coefficients bounded by
  -- `r ‖dβ(w)‖`, `|β(w)|` and `|β(w)|`.
  have hcomb (c₁ c₂ c₃ : ℝ) (x y z : V) (hc₁ : |c₁| ≤ r * ‖fderiv ℝ β w‖) (hc₂ : |c₂| ≤ |β w|)
      (hc₃ : |c₃| ≤ |β w|) (hx : ‖x‖ ≤ ‖v‖) (hy : ‖y‖ ≤ ‖v‖) (hz : ‖z‖ ≤ ‖v‖) :
      ‖c₁ • x‖ + ‖c₂ • y‖ + ‖c₃ • z‖ ≤
        (r * (√(ρ w) * |β w|) + r * ‖fderiv ℝ β w‖ + 2 * |β w|) * ‖v‖ := by
    simp only [norm_smul, Real.norm_eq_abs]
    calc |c₁| * ‖x‖ + |c₂| * ‖y‖ + |c₃| * ‖z‖
        ≤ r * ‖fderiv ℝ β w‖ * ‖v‖ + |β w| * ‖v‖ + |β w| * ‖v‖ := by gcongr
      _ ≤ _ := by nlinarith [mul_nonneg hκ (norm_nonneg v)]
  rw [transferCoeff_apply, Prod.norm_def, Prod.norm_def, ← hw_def, ← hr_def]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hr, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left h₁ hκ).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg v))
    linarith [abs_nonneg (β w)]
  · exact (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (hcomb _ _ _ _ _ _ (hd (1, 0) (by simp [Prod.norm_def])) hβa hβb h₁ h₂ h₃))
  · exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (hcomb _ _ _ _ _ _ (hd (0, 1) (by simp [Prod.norm_def])) hβb hβa h₁ h₂ h₃))

/-- **The jet coefficient of the transfer with the cutoff `1` is bounded below**: where
`r √ρ(w) ≥ 1` at `w = φ(ζ)`, with conformal scale `r`, it loses at most a factor `2`. The value
component is multiplied by `r √ρ(w)`, and the two derivative components are rotated by the unit
tangent `(a, b) / r` of the chart, which the inverse rotation undoes up to a factor `2` in the sup
norm. -/
theorem norm_le_two_mul_norm_transferCoeff_one {ρ : ℝ × ℝ → ℝ} {ζ : ℝ × ℝ}
    (hρ : 1 ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) (v : V × V × V) :
    ‖v‖ ≤ 2 * ‖Φ.transferCoeff ρ (fun _ ↦ 1) ζ v‖ := by
  set r := Φ.scale ζ with hr_def
  set a := (fderiv ℝ Φ.chart ζ (1, 0)).1 with ha_def
  set b := (fderiv ℝ Φ.chart ζ (1, 0)).2 with hb_def
  set c := Φ.transferCoeff ρ (fun _ ↦ 1) ζ v with hc_def
  have hr : 0 < r := Φ.scale_pos ζ
  have hab : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hr_def, Φ.sq_scale]
    exact div_self (by rw [← Φ.sq_scale]; positivity)
  have ha : |a / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (b / r)])
  have hb : |b / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (a / r)])
  have hc : c = ((r * √(ρ (Φ.chart ζ))) • v.1,
      (a / r) • v.2.1 - (b / r) • v.2.2, (b / r) • v.2.1 + (a / r) • v.2.2) := by
    simp only [hc_def, transferCoeff_apply, fderiv_const_apply, zero_apply,
      mul_zero, zero_smul, zero_add, mul_one, one_mul, ← hr_def, ← ha_def, ← hb_def]
  have hc1 : ‖c.1‖ ≤ ‖c‖ := norm_fst_le c
  have hc2 : ‖c.2.1‖ ≤ ‖c‖ := (norm_fst_le c.2).trans (norm_snd_le c)
  have hc3 : ‖c.2.2‖ ≤ ‖c‖ := (norm_snd_le c.2).trans (norm_snd_le c)
  -- The inverse rotation recovers the derivative components.
  have hy : v.2.1 = (a / r) • c.2.1 + (b / r) • c.2.2 := by
    rw [hc]
    calc v.2.1 = ((a / r) ^ 2 + (b / r) ^ 2) • v.2.1 := by rw [hab, one_smul]
      _ = _ := by module
  have hz : v.2.2 = -(b / r) • c.2.1 + (a / r) • c.2.2 := by
    rw [hc]
    calc v.2.2 = ((a / r) ^ 2 + (b / r) ^ 2) • v.2.2 := by rw [hab, one_smul]
      _ = _ := by module
  have hrot (u w : ℝ) (hu : |u| ≤ 1) (hw : |w| ≤ 1) : ‖u • c.2.1 + w • c.2.2‖ ≤ 2 * ‖c‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    nlinarith [abs_nonneg u, abs_nonneg w, norm_nonneg c.2.1, norm_nonneg c.2.2]
  refine norm_prod_le_iff.2 ⟨?_, norm_prod_le_iff.2 ⟨hy ▸ hrot _ _ ha hb,
    hz ▸ hrot _ _ (by rwa [abs_neg]) ha⟩⟩
  have h1 : ‖c.1‖ = r * √(ρ (Φ.chart ζ)) * ‖v.1‖ := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith [norm_nonneg v.1, norm_nonneg c]

/-- The jet coefficient of the transfer along a conformal band chart is continuous, for a `C¹`
cutoff `β` such that `√ρ β` read in the chart is continuous. -/
theorem continuous_transferCoeff {ρ β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hκ : Continuous fun ζ ↦ √(ρ (Φ.chart ζ)) * β (Φ.chart ζ)) :
    Continuous (Φ.transferCoeff (V := V) ρ β) := by
  have hφ := Φ.continuous_chart
  have hr := Φ.continuous_scale
  have hr0 (ζ : ℝ × ℝ) : Φ.scale ζ ≠ 0 := (Φ.scale_pos ζ).ne'
  have hdφ : Continuous fun ζ ↦ fderiv ℝ Φ.chart ζ (1, 0) :=
    (Φ.contDiff_chart.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- The weight `ρ` need not be continuous, so `√ρ β` read in the chart enters as one coefficient.
  obtain ⟨κ, hκeq, hκc⟩ : ∃ κ : ℝ × ℝ → ℝ,
      (∀ ζ, √(ρ (Φ.chart ζ)) * β (Φ.chart ζ) = κ ζ) ∧ Continuous κ := ⟨_, fun _ ↦ rfl, hκ⟩
  unfold transferCoeff
  simp only [hκeq]
  fun_prop (disch := first | exact hr0 | exact hr0 _)

/-- For an open set `S` of the plane, a weight `ρ` continuous on `S` and a continuous cutoff `β`
supported in `S` away from the center of the chart, `√ρ β` read in the chart is continuous. This is
the continuity hypothesis of `continuous_transferCoeff`. -/
theorem continuous_sqrt_chart_mul {S : Set (ℝ × ℝ)} {ρ β : ℝ × ℝ → ℝ} (hS : IsOpen S)
    (hρ : ContinuousOn ρ S) (hβ : Continuous β) (hβS : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ S) :
    Continuous fun ζ ↦ √(ρ (Φ.chart ζ)) * β (Φ.chart ζ) := by
  refine continuous_iff_continuousAt.2 fun ζ ↦
    ContinuousAt.comp (g := fun w ↦ √(ρ w) * β w) ?_ Φ.continuous_chart.continuousAt
  by_cases hw : Φ.chart ζ ∈ S
  · exact (Real.continuous_sqrt.continuousAt.comp
      (hρ.continuousAt (hS.mem_nhds hw))).mul hβ.continuousAt
  · have hβw : Φ.chart ζ ∉ tsupport β := fun h ↦ hw (hβS _ h (Φ.chart_ne_center ζ))
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hβw] with y hy
    simp [hy]

end Jet

/-! ### Transfer of sections and jets -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The **transfer of a section along a conformal band chart**: a section `ξ` of the cylinder read
in the band coordinates and cut off by `β`, as a section of the plane. It is `0` at the center. -/
def transferSection (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) (z : ℝ × ℝ) : V :=
  open Classical in
  if z = Φ.center then 0 else β z • ξ (Φ.bandCoord z)

/-- The transferred section vanishes at the center. -/
@[simp]
theorem transferSection_center (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) :
    Φ.transferSection β ξ Φ.center = 0 := by
  simp [transferSection]

/-- Away from the center, the transferred section is `β · (ξ ∘ ψ)`. -/
theorem transferSection_of_ne (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ} (hz : z ≠ Φ.center) :
    Φ.transferSection β ξ z = β z • ξ (Φ.bandCoord z) := by
  simp [transferSection, hz]

/-- Away from the center, the transferred section is `β · (ξ ∘ ψ)` near every point. -/
theorem transferSection_eventuallyEq (β : ℝ × ℝ → ℝ) (ξ : ℝ × ℝ → V) {z : ℝ × ℝ}
    (hz : z ≠ Φ.center) :
    Φ.transferSection β ξ =ᶠ[𝓝 z] fun z ↦ β z • ξ (Φ.bandCoord z) := by
  filter_upwards [isOpen_ne.mem_nhds hz] with y hy
  exact Φ.transferSection_of_ne β ξ hy

/-- The transferred section of a section vanishing for `|s| ≥ R` vanishes outside the image of
`[-R, R] × [0, 1]` under the chart. -/
theorem transferSection_eq_zero_of_notMem (β : ℝ × ℝ → ℝ) {ξ : ℝ × ℝ → V} {R : ℝ}
    (hR : ∀ s t, R ≤ |s| → ξ (s, t) = 0) {z : ℝ × ℝ}
    (hz : z ∉ Φ.chart '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)) :
    Φ.transferSection β ξ z = 0 := by
  by_cases hzc : z = Φ.center
  · rw [hzc, transferSection_center]
  rw [Φ.transferSection_of_ne β ξ hzc]
  by_cases hs : R ≤ |(Φ.bandCoord z).1|
  · rw [← Prod.mk.eta (p := Φ.bandCoord z), hR _ _ hs, smul_zero]
  · refine absurd ⟨Φ.bandCoord z, ⟨abs_le.1 (not_le.1 hs).le, Ico_subset_Icc_self
      (Φ.bandCoord_mem z).2⟩, Φ.chart_bandCoord hzc⟩ hz

/-- **Transferred test sections.** Let `β` be a `C²` cutoff vanishing near every point outside `U`
other than the center, and `ξ` a test section of the cylinder which, read in the band
coordinates, is `C²` away from the center. The transfer of `ξ` along the chart is a test section
of `U`. No condition at the center is needed: `ξ` vanishes for `|s|` large, so its transfer
vanishes near the center. -/
theorem transferSection_mem_testSection {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ CylinderSobolev.testSection V)
    (hψ : ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z) :
    Φ.transferSection β ξ ∈ ConformalSobolev.testSection V U := by
  obtain ⟨-, -, R, hR⟩ := CylinderSobolev.mem_testSection_iff.1 hξ
  set K := Φ.chart '' (Icc (-R) R ×ˢ Icc (0 : ℝ) 1)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image Φ.continuous_chart
  have hKc (z : ℝ × ℝ) (hz : z ∈ K) : z ≠ Φ.center := by
    obtain ⟨ζ, -, rfl⟩ := hz
    exact Φ.chart_ne_center ζ
  have hsuppK : tsupport (Φ.transferSection β ξ) ⊆ K :=
    closure_minimal (fun z hz ↦ by_contra fun h ↦ hz
      (Φ.transferSection_eq_zero_of_notMem β hR h)) hK.isClosed
  have hsuppβ : tsupport (Φ.transferSection β ξ) ⊆ tsupport β :=
    closure_mono fun z hz ↦ by
      by_contra h
      refine hz ?_
      by_cases hzc : z = Φ.center
      · rw [hzc, transferSection_center]
      · rw [Φ.transferSection_of_ne β ξ hzc, Function.notMem_support.1 h, zero_smul]
  refine ConformalSobolev.mem_testSection_iff.2 ⟨contDiff_iff_contDiffAt.2 fun z ↦ ?_,
    hK.of_isClosed_subset (isClosed_tsupport _) hsuppK,
    fun z hz ↦ hβU z (hsuppβ hz) (hKc z (hsuppK hz))⟩
  by_cases hzc : z = Φ.center
  · -- Near the center the transferred section vanishes.
    have hzK : z ∉ K := fun h ↦ hKc z h hzc
    refine (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hzK] with y hy
    exact Φ.transferSection_eq_zero_of_notMem β hR hy
  · exact (hβ.contDiffAt.smul (hψ z hzc)).congr_of_eventuallyEq
      (Φ.transferSection_eventuallyEq β ξ hzc)

/-- The **transfer of `L²` jets along a conformal band chart**, for the weight `ρ` and the cutoff
`β`: a jet `(ξ, ∂s ξ, ∂t ξ)` on the strip is sent by the jet coefficient of the transfer
(`transferCoeff`) and then by the `L²` isometry (`lpEquiv`) to `U`. Under the hypotheses of
`transfer_mem_H1`, it sends the jet of a test section `ξ` of the cylinder to the conformal jet of
the transferred section (`transfer_jetLp_ae_eq`), so it maps `W^{1,2}` of the cylinder into
`W^{1,2}_0(U)` (`transfer_mem_H1`). -/
def transfer (ρ β : ℝ × ℝ → ℝ) :
    Lp (V × V × V) 2 StripSobolev.stripMeasure →L[ℝ] Lp (V × V × V) 2 (volume.restrict U) :=
  (Φ.lpEquiv (W := V × V × V)).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (jetOperator 2 StripSobolev.stripMeasure (Φ.transferCoeff ρ β))

theorem transfer_apply (ρ β : ℝ × ℝ → ℝ) (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    Φ.transfer ρ β f =
      Φ.lpEquiv (jetOperator 2 StripSobolev.stripMeasure (Φ.transferCoeff ρ β) f) :=
  (rfl)

/-- The transfer of an `L²` jet along the chart reads it in the band coordinates. -/
theorem coeFn_transfer {ρ β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    Φ.transfer ρ β f =ᵐ[volume.restrict U] fun z ↦ (Φ.scale (Φ.bandCoord z))⁻¹ •
      Φ.transferCoeff ρ β (Φ.bandCoord z) (f (Φ.bandCoord z)) :=
  Φ.isLpScale_scale.coeFn_lpEquiv_jetOperator hN f

/-- The transfer along the chart is bounded by any bound of its jet coefficient. -/
theorem norm_transfer_apply_le {ρ β : ℝ × ℝ → ℝ}
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure) {τ : ℝ}
    (hτ : ∀ ζ, ‖Φ.transferCoeff (V := V) ρ β ζ‖ ≤ τ)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    ‖Φ.transfer ρ β f‖ ≤ τ * ‖f‖ := by
  rw [transfer_apply, LinearIsometryEquiv.norm_map]
  exact norm_jetOperator_apply_le hN (ae_of_all _ hτ) f

/-- **The transfer of the jet of a test section** is the conformal jet of the transferred
section, if the test section read in the band coordinates is differentiable away from the
center. -/
theorem transfer_jetLp_ae_eq {ρ β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 1 β)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    (ξ : CylinderSobolev.testSection V)
    (hψ : ∀ z, z ≠ Φ.center → DifferentiableAt ℝ ((ξ : ℝ × ℝ → V) ∘ Φ.bandCoord) z) :
    Φ.transfer ρ β (StripSobolev.jetLp 2 (CylinderSobolev.testSection V) ξ)
      =ᵐ[volume.restrict U] ConformalSobolev.jet ρ (Φ.transferSection β ξ) := by
  obtain ⟨-, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  filter_upwards [Φ.coeFn_transfer hN _,
    Φ.quasiMeasurePreserving_bandCoord.ae (StripSobolev.coeFn_jetLp 2 ξ), Φ.ae_ne_center]
    with z h₁ h₂ hzc
  set ζ := Φ.bandCoord z
  have hφ : Φ.chart ζ = z := Φ.chart_bandCoord hzc
  -- The jet of the transferred section only depends on the section near `z`.
  have hjet : ConformalSobolev.jet ρ (Φ.transferSection β ξ) z =
      ConformalSobolev.jet ρ (fun z ↦ β z • (ξ : ℝ × ℝ → V) (Φ.bandCoord z)) z := by
    have he := Φ.transferSection_eventuallyEq β (ξ : ℝ × ℝ → V) hzc
    rw [ConformalSobolev.jet_apply, ConformalSobolev.jet_apply, he.eq_of_nhds, he.fderiv_eq]
  rw [h₁, h₂, hjet, ← hφ, Φ.jet_smul_comp_bandCoord_chart ρ hξp (hφ ▸ hψ z hzc)
    (hβ.differentiable one_ne_zero _)]

/-- **The transfer along a conformal band chart maps `W^{1,2}` of the cylinder into
`W^{1,2}_0(U)`.** Let the band coordinates read `C²` sections of the cylinder of period one in the
angular coordinate as `C²` maps away from the center. For a `C²` cutoff `β` vanishing near every
point outside `U` other than the center, with an essentially bounded jet coefficient, the transfer
of an element of `W^{1,2}(ℝ × S¹, V)` lies in `W^{1,2}_0(U, V)` for the weight `ρ`. -/
theorem transfer_mem_H1 {ρ β : ℝ × ℝ → ℝ}
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    {f : Lp (V × V × V) 2 StripSobolev.stripMeasure} (hf : f ∈ CylinderSobolev.H1 V) :
    Φ.transfer ρ β f ∈ ConformalSobolev.H1 V U ρ := by
  refine StripSobolev.jetClosure_subset_of_isClosed
    (s := Φ.transfer ρ β ⁻¹' (ConformalSobolev.H1 V U ρ :
      Set (Lp (V × V × V) 2 (volume.restrict U))))
    (ConformalSobolev.isClosed_H1.preimage (Φ.transfer ρ β).continuous) ?_ hf
  rintro _ ⟨ξ, rfl⟩
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 ξ.property
  have hξψ := hψ ξ hξ2 hξp
  exact ConformalSobolev.jetSubmodule_le_H1 (ConformalSobolev.mem_jetSubmodule_iff.2
    ⟨_, Φ.transferSection_mem_testSection hβ hβU ξ.property hξψ,
      Φ.transfer_jetLp_ae_eq (hβ.of_le one_le_two) hN ξ
        fun z hz ↦ (hξψ z hz).differentiableAt two_ne_zero⟩)

/-- **The transfer along a conformal band chart on `W^{1,2}`.** Under the hypotheses of
`transfer_mem_H1`, the transfer along the chart, as a bounded operator from `W^{1,2}(ℝ × S¹, V)` to
`W^{1,2}_0(U, V)` for the weight `ρ`. -/
def transferH1 {ρ β : ℝ × ℝ → ℝ}
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ :=
  ((Φ.transfer ρ β).comp (CylinderSobolev.H1 V).subtypeL).codRestrict _ fun x ↦
    Φ.transfer_mem_H1 hψ hβ hβU hN x.property

/-- As an `L²` jet, the transfer on `W^{1,2}` is the transfer along the chart. -/
@[simp]
theorem coe_transferH1 {ρ β : ℝ × ℝ → ℝ}
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hβ : ContDiff ℝ 2 β) (hβU : ∀ z ∈ tsupport β, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    (x : CylinderSobolev.H1 V) :
    (Φ.transferH1 hψ hβ hβU hN x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ β (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  (rfl)

/-- **First-order operators read along a conformal band chart.** A first-order operator on `U`
with an essentially bounded coefficient field `M` on conformal jets, applied to the transfer of an
`L²` jet `f` along the chart, is the transfer, by the `L²` isometry, of the first-order operator on
the strip whose coefficient field at `ζ` is `M(φ(ζ))` composed with the jet coefficient of the
transfer. -/
theorem jetOperator_transfer {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ β : ℝ × ℝ → ℝ} (hN : MemLp (Φ.transferCoeff (V := V) ρ β) ∞ StripSobolev.stripMeasure)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    jetOperator 2 (volume.restrict U) M (Φ.transfer ρ β f) =
      Φ.lpEquiv (jetOperator 2 StripSobolev.stripMeasure
        (fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.transferCoeff ρ β ζ)) f) :=
  Φ.isLpScale_scale.jetOperator_lpEquiv_jetOperator hN hM f

/-- **First-order operators read back along a conformal band chart.** The value of a first-order
operator on `U` with an essentially bounded coefficient field `M` on conformal jets, read back along
the chart by the inverse `L²` isometry, is the first-order operator on the strip with the
coefficient field `M ∘ φ` applied to the jet read back along the chart. -/
theorem lpEquiv_symm_jetOperator {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict U))
    (f : Lp (V × V × V) 2 (volume.restrict U)) :
    Φ.lpEquiv.symm (jetOperator 2 (volume.restrict U) M f) =
      jetOperator 2 StripSobolev.stripMeasure (fun ζ ↦ M (Φ.chart ζ)) (Φ.lpEquiv.symm f) :=
  Φ.isLpScale_scale.lpEquiv_symm_jetOperator hM f

end Transfer

end ConformalBandChart

end TauCeti
