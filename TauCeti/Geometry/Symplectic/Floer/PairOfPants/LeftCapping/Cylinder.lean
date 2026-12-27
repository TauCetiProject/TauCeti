/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.AreaMeasure
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.OfAeMem
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart

/-!
# The capped surface read as a cylinder

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, whose domain is the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), with the cylindrical weight
`ρ(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²` (`TauCeti.Floer.cappedCylindricalWeight`). The capped surface
is a plane with a single puncture, so it is a cylinder: the positive end chart `φ'_1` of the input
end at `1` of the pair of pants maps the band `ℝ × [0, 1)` bijectively onto `ℂ ∖ {1}`, sending
`s → ∞` to the puncture `1` and `s → -∞` to the point at infinity. This file records that
`φ'_1` is a conformal band chart of the capped surface (`TauCeti.Floer.cappedBandChart`) satisfying
the hypotheses of `TauCeti.ConformalBandChart.h1Equiv` for the weight `ρ`:

* the band coordinates read smooth sections of the cylinder as smooth maps away from `1`, and every
  point of the plane other than `1` lies in the capped surface;
* the chart leaves every compact subset of the capped surface at both ends of the cylinder
  (`TauCeti.Floer.exists_forall_le_abs_cappedBandChart_chart_notMem`);
* `r √ρ` read along the chart lies between `2π` and `8π`
  (`TauCeti.Floer.two_pi_le_cappedBandChart_scale_mul_sqrt`,
  `TauCeti.Floer.cappedBandChart_scale_mul_sqrt_le`), for the conformal scale `r = 2π |w - 1|` of
  the chart: `ρ ≥ |w - 1|⁻²` everywhere, and `|w - 1|² ρ ≤ 10`.

So `W^{1,2}_0(ℂ ∖ {1}, V)` is `W^{1,2}(ℝ × S¹, V)` transferred along `φ'_1`, and along a solution
of the Floer equation on the whole capped surface the linearized Floer operator on it is Fredholm
exactly when the linearized operator on the cylinder of the data read through `φ'_1` is
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff`),
with the same index
(`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_cappedCylindricalWeight_eq`). This
reduces the Fredholm theory of the operators of the capped family to that of operators on the
cylinder, whose index the cylinder index theorems compute from the asymptotic data; identifying the
data read through `φ'_1` near `s = -∞` with the output end datum is not treated here.

For gluing a cylinder into the end at `1`, the file also records the transfer along `φ'_1` with
the end cutoffs `β` of the end at `1` (`TauCeti.Floer.endCutoff`). Its jet coefficient is bounded
uniformly in the height of the cutoff, since `r √ρ ≤ 8π` and `|w - 1| ‖dβ‖` is bounded
(`TauCeti.Floer.exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le`), and the cutoff at
the height `1` gives the far-end transfer from `W^{1,2}` of the cylinder to
`W^{1,2}_0(ℂ ∖ {1})` (`TauCeti.Floer.cappedFarEndTransfer`).

Since also `ρ r² ≤ 64π²` along the chart
(`TauCeti.Floer.cappedCylindricalWeight_cappedBandChart_chart_mul_sq_scale_le`), a function read
from a bounded function on the neck `[R - 1, R + 1] × [0, 1]` of the strip, such as the pre-gluing
error of a cylinder glued into the end at `1`, lies in `Lᵖ(ℂ ∖ {1}, ρ ds dt)` with a bound
independent of `R`
(`TauCeti.Floer.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_of_cappedDomain`).

## Main definitions

* `TauCeti.Floer.cappedBandChart`: the positive end chart `φ'_1` as a conformal band chart of the
  capped surface.
* `TauCeti.Floer.cappedFarEndTransfer`: the transfer along the chart of the capped surface with
  the end cutoff at the height `1`, from `W^{1,2}` of the cylinder to `W^{1,2}_0(ℂ ∖ {1})`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti

namespace Floer

/-- **The capped surface as a cylinder**: the positive end chart `φ'_1` of the input end at `1`
of the pair of pants, as a conformal band chart of the capped surface `ℂ ∖ {1}`. Its center is
the puncture `1`. -/
def cappedBandChart : ConformalBandChart cappedDomain :=
  (positiveEndBandChart one).ofAeMem
    (ae_mem_thricePuncturedSphereReal.mono fun _ hz ↦
      thricePuncturedSphereReal_subset_cappedDomain hz)

@[simp]
theorem cappedBandChart_chart : cappedBandChart.chart = positiveEndChart one := by
  simp [cappedBandChart]

@[simp]
theorem cappedBandChart_scale : cappedBandChart.scale = positiveEndChartScale one := by
  simp [cappedBandChart]

@[simp]
theorem cappedBandChart_bandCoord : cappedBandChart.bandCoord = endBandCoord one := by
  simp [cappedBandChart]

@[simp]
theorem cappedBandChart_center : cappedBandChart.center = Complex.equivRealProdCLM 1 := by
  simp [cappedBandChart]

/-- A point of the plane is not the center of the band chart of the capped surface exactly when
it lies in the capped surface. -/
theorem ne_cappedBandChart_center_iff {z : ℝ × ℝ} :
    z ≠ cappedBandChart.center ↔ z ∈ cappedDomain := by
  rw [cappedBandChart_center, mem_cappedDomain]
  exact Complex.equivRealProdCLM.symm_apply_eq.not.symm

/-- **The chart of the capped surface leaves every compact subset.** For a compact subset `K` of
the capped surface there is an `N` such that `φ'_1` misses `K` wherever `|s| ≥ N`: `K` avoids the
center `1` of the end, so this is
`TauCeti.Floer.exists_forall_le_abs_positiveEndBandChart_chart_notMem`. -/
theorem exists_forall_le_abs_cappedBandChart_chart_notMem {K : Set (ℝ × ℝ)}
    (hKU : K ⊆ cappedDomain) (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → cappedBandChart.chart ζ ∉ K := by
  rw [cappedBandChart_chart, ← positiveEndBandChart_chart]
  exact exists_forall_le_abs_positiveEndBandChart_chart_notMem one
    (fun _ hz ↦ by rw [endCenter_one]; exact mem_cappedDomain.1 (hKU hz)) hK

/-- Read along the chart of the capped surface, the cylindrical weight `ρ` satisfies
`2π ≤ r √ρ`, for the conformal scale `r = 2π |w - 1|`: the weight is at least `|w - 1|⁻²`. -/
theorem two_pi_le_cappedBandChart_scale_mul_sqrt (ζ : ℝ × ℝ) :
    2 * π ≤ cappedBandChart.scale ζ * √(cappedCylindricalWeight (cappedBandChart.chart ζ)) := by
  set z := positiveEndChart one ζ
  have hz : Complex.equivRealProdCLM.symm z ≠ 1 := by
    simpa using equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ
  have hρ : 0 < √(cappedCylindricalWeight z) :=
    Real.sqrt_pos.2 (isWeight_cappedCylindricalWeight.pos z hz)
  have h := inv_sqrt_cappedCylindricalWeight_le_norm_sub_one hz
  rw [inv_le_iff_one_le_mul₀ hρ] at h
  rw [cappedBandChart_scale, cappedBandChart_chart, positiveEndChartScale_apply, endCenter_one]
  nlinarith [Real.pi_pos]

/-- **The chart of the capped surface leaves every compact subset as `s → +∞`.** For a compact
subset `K` of the capped surface there is an `N` such that `φ'_1` misses `K` wherever `s ≥ N`; this
is the half of `TauCeti.Floer.exists_forall_le_abs_cappedBandChart_chart_notMem` taken by the
gluing theorems at the input end. -/
theorem exists_forall_le_fst_cappedBandChart_chart_notMem {K : Set (ℝ × ℝ)}
    (hKU : K ⊆ cappedDomain) (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → cappedBandChart.chart ζ ∉ K := by
  obtain ⟨N, hN⟩ := exists_forall_le_abs_cappedBandChart_chart_notMem hKU hK
  exact ⟨N, fun ζ hζ ↦ hN ζ (hζ.trans (le_abs_self ζ.1))⟩

/-- Read along the chart of the capped surface, the cylindrical weight `ρ` satisfies `1 ≤ r √ρ`,
for the conformal scale `r = 2π |w - 1|`, since `2π ≤ r √ρ`
(`TauCeti.Floer.two_pi_le_cappedBandChart_scale_mul_sqrt`). -/
theorem one_le_cappedBandChart_scale_mul_sqrt (ζ : ℝ × ℝ) :
    1 ≤ cappedBandChart.scale ζ * √(cappedCylindricalWeight (cappedBandChart.chart ζ)) := by
  linarith [two_pi_le_cappedBandChart_scale_mul_sqrt ζ, Real.two_le_pi]

/-- Read along the chart of the capped surface, the cylindrical weight `ρ` satisfies
`r √ρ ≤ 8π`, for the conformal scale `r = 2π |w - 1|`: `|w - 1|² ρ ≤ 10`. -/
theorem cappedBandChart_scale_mul_sqrt_le (ζ : ℝ × ℝ) :
    cappedBandChart.scale ζ * √(cappedCylindricalWeight (cappedBandChart.chart ζ)) ≤ 8 * π := by
  set z := positiveEndChart one ζ
  set w := Complex.equivRealProdCLM.symm z with hw_def
  have hw : w ≠ 1 := by simpa using equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ
  have hd : 0 < ‖w - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hw)
  have hA : 0 < max (‖w‖ ^ 2) (1 / 4) := lt_max_of_lt_right (by norm_num)
  -- `|w - 1| ≤ |w| + 1 ≤ 3 max(|w|, 1/2)`, so `|w - 1|² ≤ 9 max(|w|², 1/4)`.
  have h₁ : ‖w - 1‖ ^ 2 ≤ 9 * max (‖w‖ ^ 2) (1 / 4) := by
    have := norm_sub_le w 1
    rw [norm_one] at this
    rcases le_total (1 / 2) ‖w‖ with h | h
    · nlinarith [le_max_left (‖w‖ ^ 2) (1 / 4), norm_nonneg (w - 1)]
    · nlinarith [le_max_right (‖w‖ ^ 2) (1 / 4), norm_nonneg (w - 1), norm_nonneg w]
  have hρ : ‖w - 1‖ ^ 2 * cappedCylindricalWeight z ≤ 10 := by
    rw [cappedCylindricalWeight_apply, ← hw_def, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, mul_add, mul_inv_cancel₀ (by positivity), ← div_eq_mul_inv]
    have h₂ : ‖w - 1‖ ^ 2 / max (‖w‖ ^ 2) (1 / 4) ≤ 9 := by rwa [div_le_iff₀ hA]
    linarith
  have hs : ‖w - 1‖ * √(cappedCylindricalWeight z) ≤ 4 := by
    rw [← Real.sqrt_sq hd.le, ← Real.sqrt_mul (sq_nonneg _)]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  rw [cappedBandChart_scale, cappedBandChart_chart, positiveEndChartScale_apply, endCenter_one]
  nlinarith [Real.pi_pos]

/-- Read along the chart of the capped surface, the area factor `ρ r²` of the cylindrical weight `ρ`
is at most `64π²`, for the conformal scale `r = 2π |w - 1|`: `r √ρ ≤ 8π`. -/
theorem cappedCylindricalWeight_cappedBandChart_chart_mul_sq_scale_le (ζ : ℝ × ℝ) :
    cappedCylindricalWeight (cappedBandChart.chart ζ) * cappedBandChart.scale ζ ^ 2 ≤
      64 * π ^ 2 := by
  have h := cappedBandChart_scale_mul_sqrt_le ζ
  have h0 := two_pi_le_cappedBandChart_scale_mul_sqrt ζ
  set r := cappedBandChart.scale ζ
  set ρ := cappedCylindricalWeight (cappedBandChart.chart ζ) with hρ
  calc ρ * r ^ 2 = (r * √ρ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (hρ ▸ cappedCylindricalWeight_nonneg _), mul_comm]
    _ ≤ (8 * π) ^ 2 := pow_le_pow_left₀ (by linarith [pi_pos]) h 2
    _ = 64 * π ^ 2 := by ring

/-- The jet coefficient of the transfer along the chart of the capped surface with the cutoff `1`
is essentially bounded. -/
theorem memLp_transferCoeff_cappedBandChart {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] :
    MemLp (cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight (fun _ ↦ 1)) ∞
      StripSobolev.stripMeasure := by
  have hκ : Continuous fun ζ ↦ √(cappedCylindricalWeight (cappedBandChart.chart ζ)) * 1 := by
    refine (Real.continuous_sqrt.comp ?_).mul continuous_const
    exact isWeight_cappedCylindricalWeight.continuousOn.comp_continuous
      cappedBandChart.continuous_chart fun ζ ↦ by
        simpa using equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ
  refine memLp_top_of_bound (cappedBandChart.continuous_transferCoeff contDiff_const
    hκ).aestronglyMeasurable (8 * π + 2) (ae_of_all _ fun ζ ↦ ?_)
  refine (cappedBandChart.norm_transferCoeff_le _ _ ζ).trans ?_
  simp only [abs_one, mul_one, fderiv_const_apply, norm_zero, mul_zero, add_zero]
  linarith [cappedBandChart_scale_mul_sqrt_le ζ]

/-- The chart of the capped surface takes its values in the capped surface. -/
theorem cappedBandChart_chart_mem (ζ : ℝ × ℝ) : cappedBandChart.chart ζ ∈ cappedDomain :=
  ne_cappedBandChart_center_iff.1 (cappedBandChart.chart_ne_center ζ)

/-- The band coordinates of the capped surface read `C²` sections of the cylinder as `C²` maps away
from the puncture `1`. -/
theorem contDiffAt_comp_cappedBandChart_bandCoord {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ξ : ℝ × ℝ → V) (hξ : ContDiff ℝ 2 ξ)
    (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) (z : ℝ × ℝ) (hz : z ≠ cappedBandChart.center) :
    ContDiffAt ℝ 2 (ξ ∘ cappedBandChart.bandCoord) z := by
  rw [cappedBandChart_bandCoord]
  exact contDiffAt_comp_endBandCoord one hξ hξp
    (by rw [endCenter_one]; exact mem_cappedDomain.1 (ne_cappedBandChart_center_iff.1 hz))

/-! ### Reading a neck function back in `Lᵖ` of the cylindrical metric -/

/-- **Reading a neck function back on the capped surface, in `Lᵖ` of its cylindrical metric.**
Let `Φ` be continuous on the neck `N = [R - 1, R + 1] × [0, 1]` of the strip and bounded there by
`c`. If a function `g` on the capped surface is almost everywhere `r⁻¹ 1_N Φ` read in the band
coordinates of its input end, of conformal scale `r`, then for every exponent `p`,
`ρ_c^(-1/2) g` lies in `Lᵖ(ℂ ∖ {1}, ρ_c ds dt)` with norm at most `(128π²)^(1/p) c / (2π)`. This
is the capped-surface counterpart of
`TauCeti.Floer.memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator` on `S`. -/
theorem memLp_and_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_of_cappedDomain
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Φ : ℝ × ℝ → V} {R c : ℝ}
    (hΦ : ContinuousOn Φ (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1))
    (hc : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, ‖Φ ζ‖ ≤ c) {g : ℝ × ℝ → V}
    (hg : g =ᵐ[volume.restrict cappedDomain] fun z ↦
      (positiveEndChartScale one (endBandCoord one z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator Φ (endBandCoord one z)) (p : ℝ≥0∞) :
    MemLp (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ • g z) p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight) ∧
      (eLpNorm (fun z ↦ (√(cappedCylindricalWeight z))⁻¹ • g z) p
        (ConformalSobolev.areaMeasure cappedDomain cappedCylindricalWeight)).toReal ≤
        (128 * π ^ 2) ^ p.toReal⁻¹ * (c / (2 * π)) := by
  -- Along the band chart of the capped surface, `2π ≤ r √ρ_c` and `ρ_c r² ≤ 64π²`.
  have h :=
    ConformalBandChart.memLp_and_toReal_eLpNorm_inv_sqrt_smul_le_of_ae_eq_inv_smul_indicator_neck
    cappedBandChart measurable_cappedCylindricalWeight.aemeasurable (a := 2 * π)
    (b := 64 * π ^ 2) (by positivity) (fun ζ _ ↦ two_pi_le_cappedBandChart_scale_mul_sqrt ζ)
    (fun ζ _ ↦ cappedCylindricalWeight_cappedBandChart_chart_mul_sq_scale_le ζ)
    (hΦ.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc)) hc
    (by simpa only [cappedBandChart_scale, cappedBandChart_bandCoord] using hg) p
  rwa [show 2 * (64 * π ^ 2) = 128 * π ^ 2 by ring] at h

/-! ### The transfer with the end cutoff -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jet coefficients of the transfers along the chart of the capped surface with the end
cutoffs of the end at `1` at the heights `T ≥ 1` are bounded, uniformly in `T`. -/
theorem exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T, 1 ≤ T → ∀ ζ,
      ‖cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight (endCutoff one T) ζ‖ ≤
        τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound one
  refine ⟨8 * π + 2 * π * B + 2, by positivity, fun T hT ζ ↦ ?_⟩
  obtain ⟨-, -, hd⟩ :=
    hB T hT _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ)
  have hβ : |endCutoff one T (positiveEndChart one ζ)| ≤ 1 :=
    abs_le.2 ⟨by linarith [endCutoff_nonneg one T (positiveEndChart one ζ)],
      endCutoff_le_one one T _⟩
  -- The value term: `r √ρ ≤ 8π` and `|β| ≤ 1`.
  have h₁ : cappedBandChart.scale ζ *
      (√(cappedCylindricalWeight (positiveEndChart one ζ)) *
        |endCutoff one T (positiveEndChart one ζ)|) ≤ 8 * π := by
    have hrρ := cappedBandChart_scale_mul_sqrt_le ζ
    rw [cappedBandChart_chart] at hrρ
    rw [← mul_assoc]
    nlinarith [abs_nonneg (endCutoff one T (positiveEndChart one ζ)),
      mul_nonneg (cappedBandChart.scale_pos ζ).le
        (Real.sqrt_nonneg (cappedCylindricalWeight (positiveEndChart one ζ)))]
  -- The derivative term: `r ‖dβ‖ = 2π |w - 1| ‖dβ‖`.
  have h₂ : cappedBandChart.scale ζ *
      ‖fderiv ℝ (endCutoff one T) (positiveEndChart one ζ)‖ ≤ 2 * π * B := by
    rw [cappedBandChart_scale, positiveEndChartScale_apply, mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  refine (cappedBandChart.norm_transferCoeff_le _ _ ζ).trans ?_
  rw [cappedBandChart_chart]
  linarith

/-- The jet coefficient of the transfer along the chart of the capped surface with the end cutoff
of the end at `1` at a height `T ≥ 1` is essentially bounded. -/
theorem memLp_transferCoeff_cappedBandChart_endCutoff {T : ℝ} (hT : 1 ≤ T) :
    MemLp (cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight (endCutoff one T)) ∞
      StripSobolev.stripMeasure := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  have hκ : Continuous fun ζ ↦
      √(cappedCylindricalWeight (cappedBandChart.chart ζ)) *
        endCutoff one T (cappedBandChart.chart ζ) := by
    refine (Real.continuous_sqrt.comp ?_).mul
      ((contDiff_endCutoff one T (n := 0)).continuous.comp cappedBandChart.continuous_chart)
    exact isWeight_cappedCylindricalWeight.continuousOn.comp_continuous
      cappedBandChart.continuous_chart fun ζ ↦ mem_cappedDomain.1 (cappedBandChart_chart_mem ζ)
  exact memLp_top_of_bound
    (cappedBandChart.continuous_transferCoeff (contDiff_endCutoff one T) hκ).aestronglyMeasurable
    τ (ae_of_all _ (hτ T hT))

/-- Beyond the height `T + 1` of the end at `1`, where the end cutoff at the height `T` is `1` to
first order, the transfer along the chart of the capped surface with it has the jet coefficient of
the transfer with the cutoff `1`. -/
theorem transferCoeff_cappedBandChart_endCutoff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight (endCutoff one T) ζ =
      cappedBandChart.transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ :=
  cappedBandChart.transferCoeff_eq_of_eq_one
    (by rw [cappedBandChart_chart]; exact endCutoff_positiveEndChart_eq_one one hζ)
    (by rw [cappedBandChart_chart]; exact fderiv_endCutoff_positiveEndChart_eq_zero one (.inr hζ))

/-- Beyond the height `0` of the input end, the jet coefficient of the transfer along the chart of
the capped surface, for its cylindrical weight, is that along the positive end chart of the input
end of the pair of pants, for the cylindrical weight of the pair of pants. -/
theorem transferCoeff_cappedBandChart_eq_positiveEndBandChart {ζ : ℝ × ℝ} (hζ : 0 < ζ.1)
    (β : ℝ × ℝ → ℝ) :
    cappedBandChart.transferCoeff (V := V) cappedCylindricalWeight β ζ =
      (positiveEndBandChart one).transferCoeff cylindricalWeight β ζ := by
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [cappedBandChart.transferCoeff_apply, (positiveEndBandChart one).transferCoeff_apply,
    cappedBandChart_chart, cappedBandChart_scale, positiveEndBandChart_chart,
    positiveEndBandChart_scale, cappedCylindricalWeight_positiveEndChart (by decide) hζ]

/-- **The far-end transfer of the capped surface.** The transfer along the chart `φ'_1` of the
capped surface with the end cutoff of the end at `1` at the height `1`, which vanishes below the
height `0` and is `1` beyond the height `2`, as a bounded operator from `W^{1,2}` of the cylinder
to `W^{1,2}_0(ℂ ∖ {1})` for the cylindrical weight of the capped surface
(`TauCeti.ConformalBandChart.transferH1`). -/
def cappedFarEndTransfer :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight :=
  cappedBandChart.transferH1 contDiffAt_comp_cappedBandChart_bandCoord (contDiff_endCutoff one 1)
    (fun _ _ hz ↦ ne_cappedBandChart_center_iff.1 hz)
    (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl)

/-- As an `L²` jet, the far-end transfer of the capped surface is the transfer along its chart with
the end cutoff at the height `1`. -/
@[simp]
theorem coe_cappedFarEndTransfer (x : CylinderSobolev.H1 V) :
    (cappedFarEndTransfer x : Lp (V × V × V) 2 (volume.restrict cappedDomain)) =
      cappedBandChart.transfer cappedCylindricalWeight (endCutoff one 1)
        (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

end Transfer

end Floer

namespace SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  (ω : SymplecticForm V) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
  {u : ℝ × ℝ → V}
  (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞ (volume.restrict cappedDomain))
  (hJ : ContinuousOn (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) cappedDomain)
  {B : ℝ} (hJB : ∀ z ∈ cappedDomain, ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
  (hKs : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Ks z)) (hKt : ∀ z ∈ cappedDomain, ContDiff ℝ 2 (Kt z))
  (hu : ∀ z ∈ cappedDomain, DifferentiableAt ℝ u z)
  (hF : ∀ z ∈ cappedDomain,
    ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0)

include hM hJ hJB hKs hKt hu hF in
/-- The Fredholm property and the index of the linearized Floer operator on the capped surface are
those of the operator of the data read on the cylinder through the chart `φ'_1` of the capped
surface: read along the chart, the structures along `u` are almost everywhere strongly measurable
and bounded, and `u` is differentiable and solves the Floer equation, which are the hypotheses on
the data of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_iff_of_conformalBandChart` and
`TauCeti.SymplecticForm.index_floerConformalSobolevOperator_eq_of_conformalBandChart`. -/
private theorem isFredholm_iff_and_index_eq_cappedCylindricalWeight :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one)).IsFredholm) ∧
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
        (ω.floerSobolevOperator 2
          (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
          (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
          (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
          (u ∘ positiveEndChart one)).index := by
  have hψ := contDiffAt_comp_cappedBandChart_bandCoord (V := V)
  have hU (z : ℝ × ℝ) := (ne_cappedBandChart_center_iff (z := z)).1
  have hend (K : Set (ℝ × ℝ)) := exists_forall_le_abs_cappedBandChart_chart_notMem (K := K)
  have hJm := (hJ.comp_continuous cappedBandChart.continuous_chart
    cappedBandChart_chart_mem).aestronglyMeasurable (μ := StripSobolev.stripMeasure)
  have hJB' (ζ : ℝ × ℝ) := hJB _ (cappedBandChart_chart_mem ζ)
  have hKs' (ζ : ℝ × ℝ) := hKs _ (cappedBandChart_chart_mem ζ)
  have hKt' (ζ : ℝ × ℝ) := hKt _ (cappedBandChart_chart_mem ζ)
  have hu' (ζ : ℝ × ℝ) := hu _ (cappedBandChart_chart_mem ζ)
  have hF' (ζ : ℝ × ℝ) := hF _ (cappedBandChart_chart_mem ζ)
  rw [← cappedBandChart_chart]
  exact ⟨ω.isFredholm_floerConformalSobolevOperator_iff_of_conformalBandChart cappedBandChart hψ hU
      memLp_transferCoeff_cappedBandChart measurable_cappedCylindricalWeight
      (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2) hend two_pi_pos
      two_pi_le_cappedBandChart_scale_mul_sqrt hM hJm hJB' hKs' hKt' hu' hF',
    ω.index_floerConformalSobolevOperator_eq_of_conformalBandChart cappedBandChart hψ hU
      memLp_transferCoeff_cappedBandChart measurable_cappedCylindricalWeight
      (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2) hend two_pi_pos
      two_pi_le_cappedBandChart_scale_mul_sqrt hM hJm hJB' hKs' hKt' hu' hF'⟩

include hM hJ hJB hKs hKt hu hF in
/-- **The linearized Floer operator on the capped surface is Fredholm exactly when the operator of
the data read on the cylinder is.** Let `u` solve the Floer equation on the whole capped surface
`ℂ ∖ {1}`, for structures `J` continuous and bounded along `u` there and Hamiltonians `C²` in the
target point at every point of the capped surface, with an essentially bounded coefficient field on
conformal jets for the cylindrical weight `ρ` of the capped surface. Then the realization
`D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` is Fredholm exactly when the realization
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator along `u ∘ φ'_1` of the data read
through the positive end chart `φ'_1` of the end at `1` is: the structures `J(φ'_1(·), ·)` and the
pulled-back perturbation `φ'_1^* K`. -/
theorem isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm ↔
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one)).IsFredholm :=
  (isFredholm_iff_and_index_eq_cappedCylindricalWeight ω hM hJ hJB hKs hKt hu hF).1

include hM hJ hJB hKs hKt hu hF in
/-- **The index of the linearized Floer operator on the capped surface is the index of the
operator of the data read on the cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedCylindricalWeight_iff`, the
realization `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` has the index of the realization
`W^{1,2}(ℝ × S¹, V) → L²(ℝ × S¹, V)` of the linearized operator along `u ∘ φ'_1` of the data read
through the positive end chart `φ'_1` of the end at `1`. -/
theorem index_floerConformalSobolevOperator_cappedCylindricalWeight_eq :
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index =
      (ω.floerSobolevOperator 2
        (fun ζ y ↦ (J (positiveEndChart one ζ) y).toLinearMap.toContinuousLinearMap)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineReal)
        (perturbationPullback (positiveEndChart one) Ks Kt stdComplexLineImag)
        (u ∘ positiveEndChart one)).index :=
  (isFredholm_iff_and_index_eq_cappedCylindricalWeight ω hM hJ hJB hKs hKt hu hF).2

end SymplecticForm

end TauCeti
