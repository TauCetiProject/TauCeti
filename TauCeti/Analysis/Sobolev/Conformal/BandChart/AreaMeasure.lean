/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart
public import TauCeti.Analysis.Sobolev.Conformal.W1p
import TauCeti.MeasureTheory.Function.LpSeminorm.Lintegral

/-!
# `Lᵖ` norms of the area measure along a conformal band chart

Let `φ` be a conformal band chart of a domain `U` of the plane (`TauCeti.ConformalBandChart`),
with conformal scale `r`, and let `ρ` be the conformal factor of a metric `ρ (ds² + dt²)` on `U`,
with area measure `ρ ds dt` (`TauCeti.ConformalSobolev.areaMeasure`). The target of the `W^{1,p}`
realization of a first-order operator in this metric is `Lᵖ(U, ρ ds dt)`, and the value of the
operator enters it divided by `√ρ`, the length of the coordinate vectors in the metric: this is the
norm in which the nonlinear Floer section of a conformal metric measures the defect `ρ^(-1/2) F(w)`
of an approximate solution `w`. This file computes such norms along the chart.

* **Change of variables.** The integral of a function against the area measure is the integral
  over the strip `ℝ × [0, 1]` of the function read in the chart, times `r² ρ ∘ φ`, the area
  factor of the pulled-back metric (`TauCeti.ConformalBandChart.lintegral_areaMeasure_eq`).
* **Functions supported on a window.** Let `g` vanish at the points of `U` whose band coordinates
  lie outside the window `[a, b]`, and let `r ‖g ∘ φ‖ ≤ c` and `r² ρ ∘ φ ≥ m > 0` on the window.
  Then for `2 ≤ p < ∞` the function `ρ^(-1/2) g` lies in `Lᵖ(U, ρ ds dt)` with norm at most
  `((b - a) m ^ (1 - p / 2)) ^ (1 / p) c`
  (`TauCeti.ConformalBandChart.memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`). Indeed, read
  in the chart, `‖ρ^(-1/2) g‖ᵖ` times the area factor `x = r² ρ` is `x ^ (1 - p / 2) (r ‖g‖) ^ p`,
  and `x ^ (1 - p / 2) ≤ m ^ (1 - p / 2)` for `p ≥ 2`. For `p = 2` the weight cancels, as in the
  `L²` isometry `TauCeti.ConformalBandChart.lpEquiv`; for `p > 2` only a lower bound on the area
  factor is needed.

On a surface with cylindrical ends and its cylindrical metric, read along the chart of an end, the
area factor `r² ρ` is bounded above and below, so a function supported on a window of fixed width
far out on the end, with `r ‖g ∘ φ‖` small, has small `Lᵖ` norm. The pre-gluing errors of a Floer
cylinder glued into an end of a pair of pants or of a PSS plane are of this kind.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped ENNReal

namespace TauCeti.ConformalBandChart

open ConformalSobolev

variable {U : Set (ℝ × ℝ)} (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}

/-- **Change of variables for the area measure along a conformal band chart.** The integral of a
function against the area measure `ρ ds dt` of `U` is the integral over the strip `ℝ × [0, 1]` of
the function read in the chart `φ`, times the area factor `r² ρ ∘ φ` of the pulled-back metric. -/
theorem lintegral_areaMeasure_eq (hρ : AEMeasurable ρ (volume.restrict U)) (G : ℝ × ℝ → ℝ≥0∞) :
    ∫⁻ z, G z ∂areaMeasure U ρ =
      ∫⁻ ζ, ENNReal.ofReal (Φ.scale ζ ^ 2 * ρ (Φ.chart ζ)) * G (Φ.chart ζ)
        ∂StripSobolev.stripMeasure := by
  rw [areaMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ _
    (f := fun z ↦ ENNReal.ofReal (ρ z)) (ENNReal.measurable_ofReal.comp_aemeasurable hρ)
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    Φ.lintegral_eq]
  refine lintegral_congr fun ζ ↦ ?_
  rw [Pi.mul_apply, ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]

/-- The pointwise bound behind `memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`: for an area factor
`x = s² r ≥ m > 0`, `s y ≤ c` and `q ≥ 2`, the integrand `x ((√r)⁻¹ y) ^ q` is at most
`m ^ (1 - q / 2) c ^ q`, since it is `x ^ (1 - q / 2) (s y) ^ q`. -/
private theorem mul_inv_sqrt_mul_rpow_le {s r y c m q : ℝ} (hs : 0 < s) (hm : 0 < m)
    (hmx : m ≤ s ^ 2 * r) (hy : 0 ≤ y) (hyc : s * y ≤ c) (hq : 2 ≤ q) :
    s ^ 2 * r * ((√r)⁻¹ * y) ^ q ≤ m ^ (1 - q / 2) * c ^ q := by
  set x := s ^ 2 * r
  have hx : 0 < x := hm.trans_le hmx
  have hsx : √x = s * √r := by
    rw [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  have hsr : 0 < √r := by
    refine lt_of_le_of_ne (Real.sqrt_nonneg r) fun h ↦ ?_
    rw [← h, mul_zero, Real.sqrt_eq_zero'] at hsx
    linarith
  -- `(√r)⁻¹ y = (s y) (√x)⁻¹`, so the integrand is `x ^ (1 - q / 2) (s y) ^ q`.
  have hrw : (√r)⁻¹ * y = s * y * (√x)⁻¹ := by
    rw [hsx]
    field_simp
  have hpow : x * ((√x)⁻¹) ^ q = x ^ (1 - q / 2) := by
    rw [Real.sqrt_eq_rpow, Real.inv_rpow (by positivity), ← Real.rpow_mul hx.le,
      ← Real.rpow_neg hx.le, sub_eq_add_neg, Real.rpow_add hx, Real.rpow_one]
    ring_nf
  rw [hrw, Real.mul_rpow (by positivity) (by positivity), mul_left_comm, hpow, mul_comm]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hm hmx (by linarith))
    (Real.rpow_le_rpow (by positivity) hyc (by linarith)) (by positivity) (by positivity)

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The integral behind `memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le`: read in the chart, the
integrand `‖ρ^(-1/2) g‖^q` times the area factor is at most `m ^ (1 - q / 2) c ^ q` on the window
`[a, b] × [0, 1)` and vanishes off it, so its integral is at most
`m ^ (1 - q / 2) c ^ q (b - a)`. -/
private theorem lintegral_enorm_inv_sqrt_smul_rpow_le (hρ : AEMeasurable ρ (volume.restrict U))
    {q : ℝ} (hq : 2 ≤ q) {g : ℝ × ℝ → W} {a b c m : ℝ} (hc : 0 ≤ c) (hm : 0 < m)
    (hg0 : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 ∉ Icc a b → g z = 0)
    (hgc : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, Φ.scale ζ * ‖g (Φ.chart ζ)‖ ≤ c)
    (hρm : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, m ≤ Φ.scale ζ ^ 2 * ρ (Φ.chart ζ)) :
    ∫⁻ z, ‖(√(ρ z))⁻¹ • g z‖ₑ ^ q ∂areaMeasure U ρ ≤
      ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q * (b - a)) := by
  set N := Icc a b ×ˢ Ico (0 : ℝ) 1
  have hq0 : 0 < q := by linarith
  have hband : ∀ᵐ ζ ∂StripSobolev.stripMeasure, ζ ∈ (univ : Set ℝ) ×ˢ Ico (0 : ℝ) 1 := by
    rw [StripSobolev.stripMeasure_eq_restrict_univ_prod_Ico]
    exact ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ico)
  rw [Φ.lintegral_areaMeasure_eq hρ]
  calc _ ≤ ∫⁻ ζ, N.indicator (fun _ ↦ ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q)) ζ
        ∂StripSobolev.stripMeasure := by
        refine lintegral_mono_ae ?_
        filter_upwards [hband, Φ.quasiMeasurePreserving_chart.ae hg0] with ζ hζ hζ0
        rw [Φ.bandCoord_chart hζ.2] at hζ0
        by_cases hζN : ζ ∈ N
        · rw [indicator_of_mem hζN, ← ofReal_norm, norm_smul, norm_inv,
            Real.norm_of_nonneg (Real.sqrt_nonneg _),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) hq0.le,
            ← ENNReal.ofReal_mul (hm.le.trans (hρm ζ hζN))]
          exact ENNReal.ofReal_le_ofReal (mul_inv_sqrt_mul_rpow_le (Φ.scale_pos ζ) hm
            (hρm ζ hζN) (norm_nonneg _) (hgc ζ hζN) hq)
        · rw [hζ0 fun h ↦ hζN ⟨h, hζ.2⟩, smul_zero, eNorm_zero,
            ENNReal.zero_rpow_of_pos hq0, mul_zero]
          exact bot_le
    _ = ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q) * StripSobolev.stripMeasure N :=
        lintegral_indicator_const (measurableSet_Icc.prod measurableSet_Ico) _
    _ ≤ ENNReal.ofReal (m ^ (1 - q / 2) * c ^ q) * ENNReal.ofReal (b - a) := by
        gcongr
        refine (Measure.restrict_apply_le _ _).trans_eq ?_
        simp [N, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ico]
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- **The `Lᵖ` norm in the area measure of a function supported on a window of the band.** Let
`g` vanish at almost every point of `U` whose band coordinates lie outside the window `[a, b]`,
with `a ≤ b`. On the window, read in the chart `φ`, let `r ‖g ∘ φ‖ ≤ c` and let the area factor
`r² ρ ∘ φ` be at least `m > 0`. Then for `2 ≤ p < ∞`, `ρ^(-1/2) g` lies in `Lᵖ(U, ρ ds dt)` and its
norm is at most `((b - a) m ^ (1 - p / 2)) ^ (1 / p) c`. -/
theorem memLp_inv_sqrt_smul_areaMeasure_and_eLpNorm_le (hρ : AEMeasurable ρ (volume.restrict U))
    {p : ℝ≥0∞} (hp : 2 ≤ p) (hp' : p ≠ ∞) {g : ℝ × ℝ → W}
    (hg : AEStronglyMeasurable g (volume.restrict U)) {a b c m : ℝ} (hab : a ≤ b) (hm : 0 < m)
    (hg0 : ∀ᵐ z ∂(volume.restrict U), (Φ.bandCoord z).1 ∉ Icc a b → g z = 0)
    (hgc : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, Φ.scale ζ * ‖g (Φ.chart ζ)‖ ≤ c)
    (hρm : ∀ ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1, m ≤ Φ.scale ζ ^ 2 * ρ (Φ.chart ζ)) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ∧
      (eLpNorm (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ)).toReal ≤
        ((b - a) * m ^ (1 - p.toReal / 2)) ^ p.toReal⁻¹ * c := by
  set q := p.toReal
  have hp0 : p ≠ 0 := (lt_of_lt_of_le (by norm_num) hp).ne'
  have hq0 : 0 < q := ENNReal.toReal_pos hp0 hp'
  have hq2 : 2 ≤ q := by simpa using ENNReal.toReal_mono hp' hp
  have hc : 0 ≤ c := (mul_nonneg (Φ.scale_pos _).le (norm_nonneg _)).trans
    (hgc (a, 0) ⟨⟨le_rfl, hab⟩, le_rfl, zero_lt_one⟩)
  have hfm : AEStronglyMeasurable (fun z ↦ (√(ρ z))⁻¹ • g z) (areaMeasure U ρ) :=
    ((Real.continuous_sqrt.measurable.comp_aemeasurable hρ).inv.aestronglyMeasurable.smul
      hg).mono_ac (areaMeasure_def (U := U) (ρ := ρ) ▸ withDensity_absolutelyContinuous _ _)
  have hbm : 0 ≤ (b - a) * m ^ (1 - q / 2) := mul_nonneg (by linarith) (by positivity)
  have hL : 0 ≤ ((b - a) * m ^ (1 - q / 2)) ^ q⁻¹ * c := by positivity
  -- The `q`-th power of the claimed bound is the bound of the integral.
  have hLq : (((b - a) * m ^ (1 - q / 2)) ^ q⁻¹ * c) ^ q = m ^ (1 - q / 2) * c ^ q * (b - a) := by
    rw [Real.mul_rpow (by positivity) hc, ← Real.rpow_mul hbm, inv_mul_cancel₀ hq0.ne',
      Real.rpow_one]
    ring
  have hle : eLpNorm (fun z ↦ (√(ρ z))⁻¹ • g z) p (areaMeasure U ρ) ≤
      ENNReal.ofReal (((b - a) * m ^ (1 - q / 2)) ^ q⁻¹ * c) := by
    refine eLpNorm_le_of_lintegral_rpow_le hp0 hp' hfm
      ((Φ.lintegral_enorm_inv_sqrt_smul_rpow_le hρ hq2 hc hm hg0 hgc hρm).trans_eq ?_)
    rw [ENNReal.ofReal_rpow_of_nonneg hL hq0.le, hLq]
  exact ⟨hle.trans_lt ENNReal.ofReal_lt_top, ENNReal.toReal_le_of_le_ofReal hL hle⟩

end TauCeti.ConformalBandChart
