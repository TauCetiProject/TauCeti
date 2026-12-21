/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Cylinder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output

/-!
# Gluing a cylinder operator into the output end of an operator on the capped surface

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c`,
`0 ≤ c ≤ 1`, whose domain is the capped surface `ℂ ∖ {1}` (`TauCeti.Floer.cappedDomain`) with the
cylindrical weight `ρ(w) = max(|w|², 1/4)⁻¹ + |w - 1|⁻²`
(`TauCeti.Floer.cappedCylindricalWeight`). Its output end is the output end of the pair of pants
recentred at `c`, read in the chart `ζ ↦ φ'_∞(ζ) + (c, 0)` (`TauCeti.Floer.cappedEndChart c false`).
At the boundary of the one-dimensional moduli spaces of the family a member `u` breaks off a Floer
cylinder `v` there. Gluing reverses the breaking by a Newton iteration starting from the map
pre-glued at the recentred output end (`TauCeti.Floer.preglueAffineEnd`), whose linear input is a
right inverse of the linearized operator along the pre-glued map, bounded independently of the neck
length, and whose moduli count needs the index of that operator and the identification of its
kernel. This file proves these linear statements for first-order operators on the capped surface
into whose recentred output end the operator of a cylinder is glued.

* **The band chart of the output end.** The output end chart `φ'_∞` of the pair of pants, moved by
  `(c, 0)` (`TauCeti.ConformalBandChart.translate`), is a conformal band chart of the capped
  surface with center `(c, 0)` (`TauCeti.Floer.cappedOutputBandChart c`): a band chart only asks
  its domain to have full measure. Beyond the height `0` of the end the recentred chart stays off
  the disc `|w| < 1/2`, where the weight of the capped surface is that of the pair of pants
  (`TauCeti.Floer.cappedCylindricalWeight_positiveEndChart_inf_add`), so the bounds
  `π ≤ r √ρ ≤ 13π` of the recentred output end of the pair of pants hold there
  (`TauCeti.Floer.pi_le_cappedOutputBandChart_scale_mul_sqrt`,
  `TauCeti.Floer.cappedOutputBandChart_scale_mul_sqrt_le`), for the conformal scale
  `r = 2π |w - c|`.
* **The far-end transfer.** Sections of the cylinder are moved to the capped surface by the
  transfer along the recentred chart with the end cutoff of the output end at the height `1`
  moved by `(c, 0)` (`TauCeti.Floer.endCutoff`), which vanishes below the height `0` and is `1`
  beyond the height `2` (`TauCeti.Floer.cappedOutputFarEndTransfer`). Its jet coefficient is
  bounded uniformly in the height of the cutoff
  (`TauCeti.Floer.exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le`), since the
  cutoff vanishes below the height `0`, `r √ρ ≤ 13π` beyond it, and `|w - c| ‖dβ‖` is bounded
  (`TauCeti.Floer.exists_endCutoff_bound`).
* **Right inverses.** If the pieces, or their stabilized operators, have bounded right inverses,
  then so do the glued operators, with a bound independent of the neck
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedOutputEndGluing`,
  `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing`).
* **The kernel.** If the pieces have bounded right inverses and finite-dimensional kernels, then
  for every long neck and every right inverse `Q` of a glued operator `D'` of bounded norm, the
  pregluing of the kernels of `D` and `D_N` followed by the projection `p ↦ p - Q (D' p)` is a
  bijection `ker D × ker D_N ≃ ker D'`
  (`exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedOutputEndGluing`).
* **The index.** If the pieces are Fredholm, every operator glued along a long neck is Fredholm
  with `ind D' = ind D + ind D_N`
  (`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedOutputEndGluing_eq`).
  For the kernel and the index, the recentred chart leaves every compact set as `s → +∞`
  (`TauCeti.Floer.exists_forall_le_fst_cappedOutputBandChart_chart_notMem`) and `r √ρ ≥ π ≥ 1`
  beyond the height `0`.

These are the gluing theorems for a cylinder glued into the end of a domain with a conformal band
chart,
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing`,
`TauCeti.ConformalBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective` and
`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`, for
the band chart `TauCeti.Floer.cappedOutputBandChart c`. They are the counterparts for the capped
surface of the gluing theorems at an end of the pair of pants
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
`TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`).

## Main definitions

* `TauCeti.Floer.cappedOutputBandChart`: the output end chart of the pair of pants recentred at
  `c`, as a conformal band chart of the capped surface.
* `TauCeti.Floer.cappedOutputFarEndTransfer`: the transfer along it with the end cutoff at the
  height `1`, from `W^{1,2}` of the cylinder to `W^{1,2}_0(ℂ ∖ {1})`.

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedOutputEndGluing`:
  the stabilized operators glued from an operator on the capped surface and a cylinder operator at
  the recentred output end have right inverses bounded independently of the neck length.
* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing`: the same
  without stabilizers, for pieces with right inverses.
* `exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedOutputEndGluing`:
  the kernel of an operator glued from onto pieces along a long neck is glued from their kernels.
* `TauCeti.Floer.exists_forall_ge_isFredholm_and_index_jetOperator_cappedOutputEndGluing_eq`: an
  operator glued from Fredholm pieces along a long neck is Fredholm, of index `ind D + ind D_N`.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  (stabilizing a Fredholm operator) and Chapter 10 (uniformly bounded right inverses of glued
  Cauchy–Riemann operators).
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal

namespace TauCeti.Floer

open StripSobolev

/-! ### The band chart of the recentred output end -/

/-- **The recentred output end of the capped surface as a band chart**: the output end chart
`φ'_∞` of the pair of pants, moved by `(c, 0)`, as a conformal band chart of the capped surface
`ℂ ∖ {1}`. Its center is the point `(c, 0)`. -/
def cappedOutputBandChart (c : ℝ) : ConformalBandChart cappedDomain :=
  ((positiveEndBandChart inf).translate (c, 0)).ofAeMem
    (ae_mem_thricePuncturedSphereReal.mono fun _ hz ↦
      thricePuncturedSphereReal_subset_cappedDomain hz)

variable {c : ℝ}

@[simp]
theorem cappedOutputBandChart_chart (c : ℝ) :
    (cappedOutputBandChart c).chart = fun ζ ↦ positiveEndChart inf ζ + (c, 0) := by
  ext1 ζ
  simp [cappedOutputBandChart]

@[simp]
theorem cappedOutputBandChart_scale (c : ℝ) :
    (cappedOutputBandChart c).scale = positiveEndChartScale inf := by
  simp [cappedOutputBandChart]

@[simp]
theorem cappedOutputBandChart_bandCoord (c : ℝ) (z : ℝ × ℝ) :
    (cappedOutputBandChart c).bandCoord z = endBandCoord inf (z - (c, 0)) := by
  simp [cappedOutputBandChart]

@[simp]
theorem cappedOutputBandChart_center (c : ℝ) : (cappedOutputBandChart c).center = (c, 0) := by
  simp [cappedOutputBandChart]

/-- The band coordinates of the recentred output end read `C²` sections of the cylinder of period
one in the angular coordinate as maps that are `C²` away from the center `(c, 0)`. -/
theorem contDiffAt_comp_cappedOutputBandChart_bandCoord {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (ξ : ℝ × ℝ → V) (hξ : ContDiff ℝ 2 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t))
    (z : ℝ × ℝ) (hz : z ≠ (cappedOutputBandChart c).center) :
    ContDiffAt ℝ 2 (ξ ∘ (cappedOutputBandChart c).bandCoord) z := by
  rw [cappedOutputBandChart_center] at hz
  refine (contDiffAt_comp_endBandCoord_inf_sub hξ hξp hz).congr_of_eventuallyEq
    (.of_forall fun y ↦ ?_)
  simp only [comp_apply, cappedOutputBandChart_bandCoord]

/-- Beyond the height `0` of the output end recentred at `c ∈ [0, 1]`, the conformal scale
`r = 2π |w - c|` of its chart and the cylindrical weight `ρ` of the capped surface satisfy
`π ≤ r √ρ`. -/
theorem pi_le_cappedOutputBandChart_scale_mul_sqrt (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    π ≤ (cappedOutputBandChart c).scale ζ *
      √(cappedCylindricalWeight ((cappedOutputBandChart c).chart ζ)) := by
  have h := pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
    ((abs_of_nonneg hc₀).trans_le hc₁) hζ
  rw [ConformalBandChart.translate_scale, positiveEndBandChart_scale,
    positiveEndBandChart_translate_chart, ← cappedCylindricalWeight_positiveEndChart_inf_add hc₀ hc₁
      hζ] at h
  rwa [cappedOutputBandChart_scale, cappedOutputBandChart_chart]

/-- Beyond the height `0` of the output end recentred at `c ∈ [0, 1]`, the conformal scale
`r = 2π |w - c|` of its chart and the cylindrical weight `ρ` of the capped surface satisfy
`r √ρ ≤ 13π`. -/
theorem cappedOutputBandChart_scale_mul_sqrt_le (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    (cappedOutputBandChart c).scale ζ *
      √(cappedCylindricalWeight ((cappedOutputBandChart c).chart ζ)) ≤ 13 * π := by
  have h := positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi
    hc₀ hc₁ hζ
  rw [ConformalBandChart.translate_scale, positiveEndBandChart_scale,
    positiveEndBandChart_translate_chart, ← cappedCylindricalWeight_positiveEndChart_inf_add hc₀ hc₁
      hζ] at h
  rwa [cappedOutputBandChart_scale, cappedOutputBandChart_chart]

/-- Beyond the height `0` of the output end recentred at `c ∈ [0, 1]`, the conformal scale
`r = 2π |w - c|` of its chart and the cylindrical weight `ρ` of the capped surface satisfy
`1 ≤ r √ρ`. -/
theorem one_le_cappedOutputBandChart_scale_mul_sqrt (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    1 ≤ (cappedOutputBandChart c).scale ζ *
      √(cappedCylindricalWeight ((cappedOutputBandChart c).chart ζ)) := by
  linarith [pi_le_cappedOutputBandChart_scale_mul_sqrt hc₀ hc₁ hζ, Real.two_le_pi]

/-- The output end chart recentred at `c` is smooth of every order. -/
theorem contDiff_cappedOutputBandChart_chart (c : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cappedOutputBandChart c).chart := by
  rw [cappedOutputBandChart_chart]
  exact (contDiff_positiveEndChart inf n).add contDiff_const

/-- Beyond the height `0`, the output end chart recentred at `c ∈ [0, 1]` lands in the capped
surface. -/
theorem cappedOutputBandChart_chart_mem (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    (cappedOutputBandChart c).chart ζ ∈ cappedDomain := by
  rw [cappedOutputBandChart_chart]
  exact thricePuncturedSphereReal_subset_cappedDomain
    (positiveEndChart_inf_add_mem_thricePuncturedSphereReal ((abs_of_nonneg hc₀).trans_le hc₁) hζ)

/-- **The recentred output end chart leaves every compact set** of the plane as `s → +∞`, since
`|φ'_∞(s, t)| = 2 e^{2πs}`. -/
theorem exists_forall_le_fst_cappedOutputBandChart_chart_notMem (c : ℝ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → (cappedOutputBandChart c).chart ζ ∉ K := by
  simpa only [cappedOutputBandChart_chart] using
    exists_forall_le_fst_positiveEndChart_inf_add_notMem (c, 0) hK

/-! ### The transfer with the end cutoff -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The end cutoff of the output end at a height `T ≥ 1`, moved by `(c, 0)` with `0 ≤ c ≤ 1`, is
supported in the capped surface: every point of its support other than the center `(c, 0)` of the
recentred chart lies in `ℂ ∖ {1}`. -/
theorem mem_cappedDomain_of_mem_tsupport_endCutoff_sub (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {T : ℝ}
    (hT : 1 ≤ T) {z : ℝ × ℝ} (hz : z ∈ tsupport fun z ↦ endCutoff inf T (z - (c, 0)))
    (hzc : z ≠ (cappedOutputBandChart c).center) :
    z ∈ cappedDomain := by
  have hw : z - (c, 0) ∈ tsupport (endCutoff inf T) :=
    tsupport_comp_subset_preimage (endCutoff inf T) (continuous_sub_right ((c, 0) : ℝ × ℝ)) hz
  have h0 : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ inf.endCenter := by
    rw [endCenter_inf, ne_eq, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective,
      sub_eq_zero]
    rwa [cappedOutputBandChart_center] at hzc
  have h2 := two_lt_norm_sub_of_pos_fst_positiveEndCoord_inf_sub
    (by linarith [sub_one_lt_fst_positiveEndCoord_of_mem_tsupport inf hw h0])
  -- `|1 - c| ≤ 1 < 2 < |w - c|`, so `w ≠ 1`.
  refine mem_cappedDomain.2 fun h1 ↦ ?_
  rw [h1, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by linarith)] at h2
  linarith

/-- The jet coefficients of the transfers along the recentred output end chart of the capped
surface with the end cutoffs of the output end at the heights `T ≥ 1`, moved by `(c, 0)`, are
bounded, uniformly in `T`. -/
theorem exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T, 1 ≤ T → ∀ ζ,
      ‖(cappedOutputBandChart c).transferCoeff (V := V) cappedCylindricalWeight
        (fun z ↦ endCutoff inf T (z - (c, 0))) ζ‖ ≤ τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound inf
  refine ⟨13 * π + 2 * π * B + 2, by positivity, fun T hT ζ ↦ ?_⟩
  refine ((cappedOutputBandChart c).norm_transferCoeff_le _ _ ζ).trans ?_
  rw [fderiv_comp_sub]
  simp only [cappedOutputBandChart_chart, add_sub_cancel_right]
  obtain ⟨-, -, hd⟩ :=
    hB T hT _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ)
  rw [endCenter_inf, sub_zero] at hd
  have hβ : |endCutoff inf T (positiveEndChart inf ζ)| ≤ 1 :=
    abs_le.2 ⟨by linarith [endCutoff_nonneg inf T (positiveEndChart inf ζ)],
      endCutoff_le_one inf T _⟩
  -- The value term: the cutoff vanishes below the height `0`, and beyond it `r √ρ ≤ 13π`.
  have h₁ : (cappedOutputBandChart c).scale ζ *
      (√(cappedCylindricalWeight (positiveEndChart inf ζ + (c, 0))) *
        |endCutoff inf T (positiveEndChart inf ζ)|) ≤ 13 * π := by
    rcases le_or_gt ζ.1 0 with hζ | hζ
    · rw [endCutoff_positiveEndChart_eq_zero inf (by linarith), abs_zero, mul_zero, mul_zero]
      positivity
    · have h13 := cappedOutputBandChart_scale_mul_sqrt_le hc₀ hc₁ hζ.le
      rw [cappedOutputBandChart_chart] at h13
      rw [← mul_assoc]
      nlinarith [abs_nonneg (endCutoff inf T (positiveEndChart inf ζ)),
        mul_nonneg ((cappedOutputBandChart c).scale_pos ζ).le
          (Real.sqrt_nonneg (cappedCylindricalWeight (positiveEndChart inf ζ + (c, 0))))]
  -- The derivative term: `r ‖dβ‖ = 2π |φ'_∞(ζ)| ‖dβ‖`.
  have h₂ : (cappedOutputBandChart c).scale ζ *
      ‖fderiv ℝ (endCutoff inf T) (positiveEndChart inf ζ)‖ ≤ 2 * π * B := by
    rw [cappedOutputBandChart_scale, positiveEndChartScale_apply, endCenter_inf, sub_zero,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left hd (by positivity)
  linarith

/-- The jet coefficient of the transfer along the recentred output end chart of the capped surface
with the end cutoff of the output end at a height `T ≥ 1`, moved by `(c, 0)`, is essentially
bounded. -/
theorem memLp_transferCoeff_cappedOutputBandChart_endCutoff (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {T : ℝ}
    (hT : 1 ≤ T) :
    MemLp ((cappedOutputBandChart c).transferCoeff (V := V) cappedCylindricalWeight
      (fun z ↦ endCutoff inf T (z - (c, 0)))) ∞ stripMeasure := by
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le
    (V := V) hc₀ hc₁
  have hβ : ContDiff ℝ 1 fun z ↦ endCutoff inf T (z - (c, 0)) :=
    (contDiff_endCutoff inf T).comp (contDiff_id.sub contDiff_const)
  exact memLp_top_of_bound ((cappedOutputBandChart c).continuous_transferCoeff hβ
    ((cappedOutputBandChart c).continuous_sqrt_chart_mul isWeight_cappedCylindricalWeight.isOpen
      isWeight_cappedCylindricalWeight.continuousOn hβ.continuous
      fun _ hz hzc ↦ mem_cappedDomain.1
        (mem_cappedDomain_of_mem_tsupport_endCutoff_sub hc₀ hc₁ hT hz hzc))).aestronglyMeasurable
    τ (ae_of_all _ (hτ T hT))

/-- Beyond the height `T + 1` of the recentred output end, where the end cutoff at the height `T`
moved by `(c, 0)` is `1` to first order, the transfer along the recentred chart of the capped
surface with it has the jet coefficient of the transfer with the cutoff `1`. -/
theorem transferCoeff_cappedOutputBandChart_endCutoff_of_add_one_le {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    (cappedOutputBandChart c).transferCoeff (V := V) cappedCylindricalWeight
        (fun z ↦ endCutoff inf T (z - (c, 0))) ζ =
      (cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ := by
  refine (cappedOutputBandChart c).transferCoeff_eq_of_eq_one ?_ ?_
  · simp only [cappedOutputBandChart_chart, add_sub_cancel_right]
    exact endCutoff_positiveEndChart_eq_one inf hζ
  · rw [fderiv_comp_sub]
    simp only [cappedOutputBandChart_chart, add_sub_cancel_right]
    exact fderiv_endCutoff_positiveEndChart_eq_zero inf (.inr hζ)

/-- **The far-end transfer of the recentred output end of the capped surface.** For `0 ≤ c ≤ 1`,
the transfer along the output end chart recentred at `c` with the end cutoff of the output end at
the height `1` moved by `(c, 0)`, which vanishes below the height `0` and is `1` beyond the height
`2`, as a bounded operator from `W^{1,2}` of the cylinder to `W^{1,2}_0(ℂ ∖ {1})` for the
cylindrical weight of the capped surface (`TauCeti.ConformalBandChart.transferH1`). -/
def cappedOutputFarEndTransfer (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight :=
  (cappedOutputBandChart c).transferH1 contDiffAt_comp_cappedOutputBandChart_bandCoord
    ((contDiff_endCutoff inf 1).comp (contDiff_id.sub contDiff_const))
    (fun _ hz hzc ↦ mem_cappedDomain_of_mem_tsupport_endCutoff_sub hc₀ hc₁ le_rfl hz hzc)
    (memLp_transferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ le_rfl)

/-- As an `L²` jet, the far-end transfer of the recentred output end of the capped surface is the
transfer along its chart with the end cutoff at the height `1`, moved by `(c, 0)`. -/
@[simp]
theorem coe_cappedOutputFarEndTransfer (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) (x : CylinderSobolev.H1 V) :
    (cappedOutputFarEndTransfer hc₀ hc₁ x : Lp (V × V × V) 2 (volume.restrict cappedDomain)) =
      (cappedOutputBandChart c).transfer cappedCylindricalWeight
        (fun z ↦ endCutoff inf 1 (z - (c, 0))) (x : Lp (V × V × V) 2 stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

/-- Beyond the height `0` of the output end recentred at `c ∈ [0, 1]`, the jet coefficient of the
transfer along the recentred chart of the capped surface, for its cylindrical weight, is that along
the recentred output end chart of the pair of pants, for the cylindrical weight of the pair of
pants. -/
theorem transferCoeff_cappedOutputBandChart_eq_positiveEndBandChart_translate (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) (β : ℝ × ℝ → ℝ) :
    (cappedOutputBandChart c).transferCoeff (V := V) cappedCylindricalWeight β ζ =
      ((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight β ζ := by
  -- The two charts are the same map; only the weights differ, and they agree beyond the height `0`.
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [(cappedOutputBandChart c).transferCoeff_apply,
    ((positiveEndBandChart inf).translate (c, 0)).transferCoeff_apply, cappedOutputBandChart_chart,
    cappedOutputBandChart_scale, positiveEndBandChart_translate_chart,
    ConformalBandChart.translate_scale, positiveEndBandChart_scale,
    cappedCylindricalWeight_positiveEndChart_inf_add hc₀ hc₁ hζ]

end Transfer

/-! ### Gluing at the recentred output end -/

section Gluing

variable {V W S₁ S₂ : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
  [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]

/-- **Gluing a stabilized cylinder operator into the recentred output end of a stabilized operator
on the capped surface.** Let `0 ≤ c ≤ 1`. Let `D` be a first-order operator on the capped surface
`ℂ ∖ {1}`, realized from `W^{1,2}_0(ℂ ∖ {1}, V)` to `L²(ℂ ∖ {1}, W)` through an essentially bounded
coefficient field `M` on the conformal jets of the cylindrical weight `ρ` of the capped surface,
and let `D_N` be a first-order operator on the cylinder `ℝ × S¹` with an essentially bounded
coefficient field `N`. Suppose that their ends match at the output end recentred at `c`: read along
the chart `ζ ↦ φ'_∞(ζ) + (c, 0)` with the jet coefficient of the transfer, the coefficient field
of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly
in `t`. Let `ι₁ : S₁ → L²(ℂ ∖ {1})` and `ι₂ : S₂ → L²` be bounded linear maps, the sections
`ι₂ σ₂` vanishing for `s < -T`, and suppose that the stabilized operators `(ξ, σ) ↦ D ξ + ι₁ σ`
and `(ξ, σ) ↦ D_N ξ + ι₂ σ` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀` and every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height `s` of the recentred output end is below `R`, and, read along
its chart, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, the
stabilized operator `(ξ, σ₁, σ₂) ↦ D' ξ + j_R (σ₁, σ₂)` with the glued stabilizer
`j_R (σ₁, σ₂) = ι₁ σ₁ + (ι₂ σ₂)(· - 2R, ·)` (`TauCeti.ConformalBandChart.endGluedStabilizer`) has
a bounded linear right inverse of norm at most `C`. -/
theorem exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedOutputEndGluing
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart inf (s, t) + (c, 0))).comp
      ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G
        atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {ι₁ : S₁ →L[ℝ] Lp W 2 (volume.restrict cappedDomain)}
    {ι₂ : S₂ →L[ℝ] Lp W 2 stripMeasure} {T : ℝ}
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod ι₁).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂).comp
      Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord inf (z - (c, 0))).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart inf ζ + (c, 0))).comp
            ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight × (S₁ × S₂),
        (((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod
            ((cappedOutputBandChart c).endGluedStabilizer ι₁ ι₂ R)).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (V := V) hc₀ hc₁
  simpa only [cappedOutputBandChart_chart, cappedOutputBandChart_bandCoord, endBandCoord_apply]
    using ConformalBandChart.exists_forall_ge_exists_rightInverse_coprod_jetOperator_endGluing
      (Φ := cappedOutputBandChart c)
      (coe_cappedOutputFarEndTransfer hc₀ hc₁)
      (memLp_transferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedOutputBandChart_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [cappedOutputBandChart_chart] using hMG) hNG
      hι₂ hQ₁ hQ₂ B

/-- **Gluing a cylinder operator into the recentred output end of an operator on the capped
surface.** Let `0 ≤ c ≤ 1`. Let `D` be a first-order operator on the capped surface `ℂ ∖ {1}`,
realized from `W^{1,2}_0(ℂ ∖ {1}, V)` to `L²(ℂ ∖ {1}, W)` through an essentially bounded coefficient
field `M` on the conformal jets of the cylindrical weight of the capped surface, and let `D_N` be a
first-order operator on the cylinder `ℝ × S¹` with an essentially bounded coefficient field `N`.
Suppose that their ends match at the output end recentred at `c`: read along the chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` with the jet coefficient of the transfer, the coefficient field of `D`
converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`.
Suppose that `D` and `D_N` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height `s` of the recentred output end is below `R`, and, read along
its chart, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a
bounded linear right inverse of norm at most `C`. So the operators obtained by gluing the cylinder
into the recentred output end of the capped surface along a neck of length `2R` have right inverses
bounded independently of `R`. This is the case of zero stabilizers in
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_coprod_jetOperator_cappedOutputEndGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart inf (s, t) + (c, 0))).comp
      ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G
        atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord inf (z - (c, 0))).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart inf ζ + (c, 0))).comp
            ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight,
        ((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q =
          ContinuousLinearMap.id ℝ _ ∧ ‖Q‖ ≤ C := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (V := V) hc₀ hc₁
  simpa only [cappedOutputBandChart_chart, cappedOutputBandChart_bandCoord, endBandCoord_apply]
    using (cappedOutputBandChart c).exists_forall_ge_exists_rightInverse_jetOperator_endGluing
      (coe_cappedOutputFarEndTransfer hc₀ hc₁)
      (memLp_transferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedOutputBandChart_endCutoff_of_add_one_le hζ) hM hN
      (by simpa only [cappedOutputBandChart_chart] using hMG) hNG
      hQ₁ hQ₂ B

/-- **The gluing isomorphism of the kernels at the recentred output end of the capped surface.**
Let `0 ≤ c ≤ 1`, and let `D` and `D_N` be as in
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_cappedOutputEndGluing`, onto with
right inverses `Q₁` and `Q₂` and with finite-dimensional kernels, as for regular pieces. Then for
every bound `B` and every bound `C` there are `δ > 0` and `R₀` such that for every `R ≥ R₀`, every
operator `D'` glued along the neck `R` as there, with coefficient field bounded by `B`, and every
right inverse `Q` of `D'` with `‖Q‖ ≤ C`, the map sending `(ξ₁, ξ₂) ∈ ker D × ker D_N` to
`p - Q (D' p)`, for the pregluing `p = ξ₁ + transfer (β_R ξ₂(· - 2R, ·))`
(`TauCeti.ConformalBandChart.endPreglue` along the far-end transfer
`TauCeti.Floer.cappedOutputFarEndTransfer`, with the zero stabilizers on `Unit`), is a bijection
onto `ker D'`. -/
theorem exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective_cappedOutputEndGluing
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart inf (s, t) + (c, 0))).comp
      ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G
        atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ₁ : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).comp Q₁ =
        ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V}
    (hQ₂ : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (B C : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord inf (z - (c, 0))).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart inf ζ + (c, 0))).comp
            ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∀ (Q : Lp W 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight)
        (hQ : Function.RightInverse Q
          ((jetOperator 2 (volume.restrict cappedDomain) M').comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL)),
        ‖Q‖ ≤ C →
        Function.Bijective fun k :
            ((jetOperator 2 (volume.restrict cappedDomain) M).comp
            (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).ker ×
            ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).ker ↦
          ((jetOperator 2 (volume.restrict cappedDomain) M').comp
            (ConformalSobolev.H1 V cappedDomain
              cappedCylindricalWeight).subtypeL).projKerOfRightInverse Q hQ
              (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
                (cappedOutputFarEndTransfer hc₀ hc₁) R
                (((k.1 : _), ()), ((k.2 : _), ()))).1 := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (V := V) hc₀ hc₁
  simpa only [cappedOutputBandChart_chart, cappedOutputBandChart_bandCoord, endBandCoord_apply]
    using ConformalBandChart.exists_forall_ge_forall_projKerOfRightInverse_endPreglue_bijective
      (Φ := cappedOutputBandChart c) (a := 2) measurable_cappedCylindricalWeight
      (contDiff_cappedOutputBandChart_chart c)
      (fun _ _ hK ↦ exists_forall_le_fst_cappedOutputBandChart_chart_notMem c hK)
      (coe_cappedOutputFarEndTransfer hc₀ hc₁)
      (memLp_transferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedOutputBandChart_endCutoff_of_add_one_le (by linarith))
      (fun _ hζ ↦ one_le_cappedOutputBandChart_scale_mul_sqrt hc₀ hc₁ (by linarith)) hM hN
      (by simpa only [cappedOutputBandChart_chart] using hMG) hNG hQ₁ hQ₂ B C

/-- **Index additivity for a cylinder glued into the recentred output end of the capped surface.**
Let `0 ≤ c ≤ 1`. Let `D` be a first-order operator on the capped surface `ℂ ∖ {1}`, from
`W^{1,2}_0(ℂ ∖ {1}, V)` to `L²(ℂ ∖ {1}, W)`, with an essentially bounded coefficient field `M` on
the conformal jets of the cylindrical weight of the capped surface, and `D_N` a first-order
operator on the cylinder `ℝ × S¹`, from `W^{1,2}` to `L²`, with an essentially bounded coefficient
field `N`, whose ends match at the output end recentred at `c`: read along the chart
`ζ ↦ φ'_∞(ζ) + (c, 0)` with the jet coefficient of the transfer, the coefficient field of `D`
converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`.
Suppose that `D` and `D_N` are Fredholm.

Then for every bound `B` there are `δ > 0` and `R₀` such that for every `R ≥ R₀` and every
first-order operator `D'` on the capped surface whose coefficient field `M'` is bounded by `B`, is
within `δ` of `M` where the height of the recentred output end is below `R`, and, read along its
chart, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, `D'` is
Fredholm and `ind D' = ind D + ind D_N`. -/
theorem exists_forall_ge_isFredholm_and_index_jetOperator_cappedOutputEndGluing_eq
    [CompleteSpace V] (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W} (hM : MemLp M ∞ (volume.restrict cappedDomain))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart inf (s, t) + (c, 0))).comp
      ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) (s, t))) G
        atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    (hD : ((jetOperator 2 (volume.restrict cappedDomain) M).comp
      (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).IsFredholm)
    (hDN : ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).IsFredholm)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (volume.restrict cappedDomain) →
      (∀ᵐ z ∂(volume.restrict cappedDomain), ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(volume.restrict cappedDomain),
        (positiveEndCoord inf (z - (c, 0))).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart inf ζ + (c, 0))).comp
            ((cappedOutputBandChart c).transferCoeff cappedCylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ((jetOperator 2 (volume.restrict cappedDomain) M').comp
        (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict cappedDomain) M').comp
        (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).index =
        ((jetOperator 2 (volume.restrict cappedDomain) M).comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).index +
        ((jetOperator 2 stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).index := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_cappedOutputBandChart_endCutoff_le (V := V) hc₀ hc₁
  simpa only [cappedOutputBandChart_chart, cappedOutputBandChart_bandCoord, endBandCoord_apply]
    using (cappedOutputBandChart c).exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
      (a := 2) measurable_cappedCylindricalWeight (contDiff_cappedOutputBandChart_chart c)
      (fun _ _ hK ↦ exists_forall_le_fst_cappedOutputBandChart_chart_notMem c hK)
      (coe_cappedOutputFarEndTransfer hc₀ hc₁)
      (memLp_transferCoeff_cappedOutputBandChart_endCutoff hc₀ hc₁ le_rfl) (hτ 1 le_rfl)
      (fun _ hζ ↦ transferCoeff_cappedOutputBandChart_endCutoff_of_add_one_le (by linarith))
      (fun _ hζ ↦ one_le_cappedOutputBandChart_scale_mul_sqrt hc₀ hc₁ (by linarith)) hM hN
      (by simpa only [cappedOutputBandChart_chart] using hMG) hNG hD hDN B

end Gluing

end TauCeti.Floer
