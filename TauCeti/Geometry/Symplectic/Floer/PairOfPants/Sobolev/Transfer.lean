/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.SpecialFunctions.SmoothTransition.Radial

/-!
# Transfer between the cylinder and the pair of pants along an end chart

The linearized Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is realized on the Sobolev space
`W^{1,2}_0(S, V)` of the cylindrical metric (`TauCeti.ConformalSobolev.H1 V S ρ` for the cylindrical
weight `ρ = TauCeti.Floer.cylindricalWeight`), written in the coordinate `w` of `ℂ`, while the model
operators of its ends, the linearized operators at the stationary cylinders over the asymptotic
orbits, live on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). A parametrix of the operator
on `S` is spliced from inverses of the end models, and this file supplies the change of
coordinates it needs: the positive end chart `φ'_q` of an end `q`
(`TauCeti.Floer.positiveEndChart`) is a conformal band chart of `S`
(`TauCeti.Floer.positiveEndBandChart`), so the transfer along conformal band charts of
`TauCeti.Analysis.Sobolev.Conformal.BandChart` moves `L²` functions and `W^{1,2}` sections between
the strip `ℝ × [0, 1]` and `S` along it, and identifies the first-order operators on the two
sides.

* **The end chart as a band chart.** The positive end chart is holomorphic, of period one in the
  angular coordinate, and maps the band `ℝ × [0, 1)` bijectively onto the plane with the center
  `c_q` of the end removed (`TauCeti.Floer.image_positiveEndChart_univ_prod_Ico`); for `c_q = 0`
  this is the whole cylinder, including the part `s < 0` that covers the rest of `S` up to one
  point. Its inverse on the band is given by the **band coordinates** `TauCeti.Floer.endBandCoord`,
  and its derivative at `ζ` is a rotation followed by multiplication by the **conformal scale**
  `r(ζ) = 2π |φ'_q(ζ) - c_q|` (`TauCeti.Floer.positiveEndChartScale`), whose square is the
  Jacobian. The band coordinates read smooth sections of the cylinder as smooth maps away from
  `c_q` (`TauCeti.Floer.contDiffAt_comp_endBandCoord`).
* **Transfer of `W^{1,2}`.** If `|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` are bounded, the jet
  coefficient of the transfer with the cutoff `β` is bounded
  (`TauCeti.Floer.norm_transferCoeff_positiveEndBandChart_le_of_bound`), hence essentially bounded
  (`TauCeti.Floer.memLp_transferCoeff_positiveEndBandChart`), and the transfer maps
  `W^{1,2}(ℝ × S¹, V)` into `W^{1,2}_0(S, V)`
  (`TauCeti.Floer.transfer_positiveEndBandChart_mem_H1`).
* **Cutoffs near the punctures.** The cutoff of the end `q` at the height `T`
  (`TauCeti.Floer.endCutoff`) is `ψ(a + b |w - c_q|²)`, radial around the center `c_q` of the end,
  for the smooth transition function `ψ`, with values in `[0, 1]` (`TauCeti.Floer.endCutoff_nonneg`,
  `TauCeti.Floer.endCutoff_le_one`). Read in the end chart it vanishes below the height
  `T - 1` and is one beyond the height `T + 1`, for `T ≥ 1` it satisfies the bounds of
  `TauCeti.Floer.transfer_positiveEndBandChart_mem_H1` uniformly in `T`
  (`TauCeti.Floer.exists_endCutoff_bound`), and the three end cutoffs sum to one outside the
  truncation `S_{T+1}` (`TauCeti.Floer.sum_endCutoff_eq_one`). The jet coefficients of the
  transfers with the end cutoffs at the heights `T ≥ 1` are bounded uniformly in `T`
  (`TauCeti.Floer.exists_forall_norm_transferCoeff_endCutoff_le`), and beyond the height `T + 1`
  they are that of the cutoff `1` (`TauCeti.Floer.transferCoeff_endCutoff_of_add_one_le`). The
  transfer with the end cutoff at the height `1` is a bounded operator
  `TauCeti.Floer.farEndTransfer` from `W^{1,2}(ℝ × S¹, V)` to `W^{1,2}_0(S, V)`.

For the linearized Floer operator of a pair of pants, the coefficient field of the operator read
along an end chart (`TauCeti.ConformalBandChart.jetOperator_transfer`) and its convergence to a
model built from the stationary cylinder operator at the asymptotic orbit are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.End.Model`.

## Main definitions

* `TauCeti.Floer.positiveEndBandChart`: the positive end chart of an end as a conformal band chart
  of `S`.
* `TauCeti.Floer.endCutoff q T`: the cutoff of the end `q` at the height `T`.
* `TauCeti.Floer.farEndTransfer`: the transfer with the end cutoff at the height `1`, as a bounded
  operator between the `W^{1,2}` spaces.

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

/-! ### The end chart as a conformal band chart -/

/-- **The positive end chart as a conformal band chart.** The positive end chart `φ'_q` of the end
`q` is a conformal band chart of `S`, with conformal scale `positiveEndChartScale q`, band
coordinates `endBandCoord q` and center the center `c_q` of the end. -/
def positiveEndBandChart (q : Puncture) : ConformalBandChart thricePuncturedSphereReal where
  chart := positiveEndChart q
  scale := positiveEndChartScale q
  bandCoord := endBandCoord q
  center := Complex.equivRealProdCLM q.endCenter
  contDiff_chart := contDiff_positiveEndChart q 1
  chart_add_one := positiveEndChart_add_one q
  continuous_scale := continuous_positiveEndChartScale q
  scale_pos := positiveEndChartScale_pos q
  fderiv_chart_zero_one := fderiv_positiveEndChart_apply_zero_one q
  sq_scale := sq_positiveEndChartScale_eq_sq_add_sq q
  chart_ne_center ζ := Complex.equivRealProdCLM.symm_apply_eq.not.1
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)
  measurable_bandCoord := measurable_endBandCoord q
  bandCoord_mem := endBandCoord_mem q
  chart_bandCoord hz :=
    positiveEndChart_endBandCoord q (Complex.equivRealProdCLM.symm_apply_eq.not.2 hz)
  bandCoord_chart := endBandCoord_positiveEndChart q
  bandCoord_center := by
    rw [endBandCoord_apply, positiveEndCoord_apply, ContinuousLinearEquiv.symm_apply_apply]
    simp [endCoord_def]
  ae_mem := ae_mem_thricePuncturedSphereReal

@[simp]
theorem positiveEndBandChart_chart (q : Puncture) :
    (positiveEndBandChart q).chart = positiveEndChart q :=
  (rfl)

/-- The positive end chart, as the chart of a conformal band chart, is smooth. -/
theorem contDiff_positiveEndBandChart_chart (q : Puncture) {n : WithTop ℕ∞} :
    ContDiff ℝ n (positiveEndBandChart q).chart := by
  rw [positiveEndBandChart_chart]
  exact contDiff_positiveEndChart q n

@[simp]
theorem positiveEndBandChart_scale (q : Puncture) :
    (positiveEndBandChart q).scale = positiveEndChartScale q :=
  (rfl)

@[simp]
theorem positiveEndBandChart_bandCoord (q : Puncture) :
    (positiveEndBandChart q).bandCoord = endBandCoord q :=
  (rfl)

@[simp]
theorem positiveEndBandChart_center (q : Puncture) :
    (positiveEndBandChart q).center = Complex.equivRealProdCLM q.endCenter :=
  (rfl)

/-- A point of the plane is not the center of the band chart of the end `q` exactly when, read in
`ℂ`, it is not the center `c_q` of the end. -/
theorem ne_positiveEndBandChart_center_iff {q : Puncture} {z : ℝ × ℝ} :
    z ≠ (positiveEndBandChart q).center ↔ Complex.equivRealProdCLM.symm z ≠ q.endCenter :=
  Complex.equivRealProdCLM.symm_apply_eq.not.symm

/-- **The end chart leaves every compact subset of `S`.** For a compact subset `K` of `S` there is
an `N` such that the end chart misses `K` wherever `|s| ≥ N`, because the coordinate `s` of the end
is bounded on `K`, which lies at a positive distance from the center of the end. -/
theorem exists_forall_le_abs_positiveEndBandChart_chart_notMem (q : Puncture) {K : Set (ℝ × ℝ)}
    (hKS : K ⊆ thricePuncturedSphereReal) (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → (positiveEndBandChart q).chart ζ ∉ K := by
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn fun z hz ↦
    (continuousAt_fst_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 (hKS hz)) q)).continuousWithinAt
  refine ⟨N + 1, fun ζ hζ hmem ↦ ?_⟩
  have h := hN _ hmem
  rw [positiveEndBandChart_chart, fst_positiveEndCoord_positiveEndChart, Real.norm_eq_abs] at h
  linarith

/-- **The positive end chart is quasi-measure-preserving** from the strip to `S`: the
quasi-measure-preservation of a conformal band chart, for the positive end chart of `q`. -/
theorem quasiMeasurePreserving_positiveEndChart (q : Puncture) :
    QuasiMeasurePreserving (positiveEndChart q) StripSobolev.stripMeasure
      (volume.restrict thricePuncturedSphereReal) :=
  (positiveEndBandChart q).quasiMeasurePreserving_chart

/-- **Sections of the cylinder in band coordinates are smooth away from the center.** A `Cⁿ` map
of period one in the angular coordinate, read in the band coordinates of the end `q`, is `Cⁿ` at
every point other than the center `c_q` of the end. -/
theorem contDiffAt_comp_endBandCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (q : Puncture) {n : WithTop ℕ∞} {F : ℝ × ℝ → E} (hF : ContDiff ℝ n F)
    (hFp : ∀ s t, F (s, t + 1) = F (s, t)) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContDiffAt ℝ n (F ∘ endBandCoord q) z :=
  (contDiffAt_comp_positiveEndCoord q hF (periodic_zero_prodMk_iff.2 hFp) hz).congr_of_eventuallyEq
    (.of_forall fun y ↦ (apply_positiveEndCoord_eq_apply_endBandCoord hFp q y).symm)

/-- The part of `S` beyond the height `R` of the end `q`, the points whose longitudinal coordinate
in the positive end coordinates of `q` is at least `R`, is measurable. -/
theorem measurableSet_le_positiveEndCoord (q : Puncture) (R : ℝ) :
    MeasurableSet {z : ℝ × ℝ | R ≤ (positiveEndCoord q z).1} :=
  measurableSet_le measurable_const (measurable_positiveEndCoord q).fst

/-- Cutting a strip section off to the part beyond the height `a` and reading it along the end
chart of `q` is cutting its reading along the chart off to the part of the end beyond `a`. -/
theorem lpEquiv_positiveEndBandChart_indicatorMultiplication {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (q : Puncture) (a : ℝ) (f : Lp W 2 StripSobolev.stripMeasure) :
    (positiveEndBandChart q).lpEquiv (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f) =
      Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q a)
        ((positiveEndBandChart q).lpEquiv f) := by
  have hpull := (positiveEndBandChart q).lpEquiv_ae_eq_smul
    (β := {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1}.indicator 1)
    ((positiveEndBandChart q).lpEquiv f) (by
      rw [LinearIsometryEquiv.symm_apply_apply]
      filter_upwards [Lp.indicatorMultiplication_ae (𝕜 := ℝ)
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        f] with ζ hζ
      rw [hζ, positiveEndBandChart_chart]
      by_cases hζa : a ≤ ζ.1
      · rw [indicator_of_mem (show ζ ∈ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_mem (show positiveEndChart q ζ ∈
            {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1} by simpa using hζa), Pi.one_apply,
          one_smul]
      · rw [indicator_of_notMem (show ζ ∉ {z : ℝ × ℝ | a ≤ z.1} from hζa),
          indicator_of_notMem (show positiveEndChart q ζ ∉
            {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1} by simpa using hζa), zero_smul])
  refine Lp.ext ?_
  filter_upwards [hpull, Lp.indicatorMultiplication_ae (𝕜 := ℝ)
    (measurableSet_le_positiveEndCoord q a) ((positiveEndBandChart q).lpEquiv f)] with z h₁ h₂
  rw [h₁, h₂]
  by_cases hz : z ∈ {z : ℝ × ℝ | a ≤ (positiveEndCoord q z).1}
  · rw [indicator_of_mem hz, indicator_of_mem hz, Pi.one_apply, one_smul]
  · rw [indicator_of_notMem hz, indicator_of_notMem hz, zero_smul]

/-- **Reading a neck function back on `S`.** Let `Φ` be continuous on the neck
`N = [R - 1, R + 1] × [0, 1]` of the strip and bounded there by `c`. If a function `g` on `S` is
almost everywhere `λ⁻¹ 1_N Φ` read in the band coordinates of the end `q`, then `g` lies in `L²(S)`
with `‖g‖_{L²(S)} ≤ 2 c`. -/
theorem memLp_and_eLpNorm_le_of_ae_eq_inv_smul_indicator {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (q : Puncture) {Φ : ℝ × ℝ → W}
    {R c : ℝ} (hΦ : ContinuousOn Φ (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1))
    (hc : ∀ ζ ∈ Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1, ‖Φ ζ‖ ≤ c) {g : ℝ × ℝ → W}
    (hg : g =ᵐ[volume.restrict thricePuncturedSphereReal] fun z ↦
      (positiveEndChartScale q (endBandCoord q z))⁻¹ •
        (Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1).indicator Φ (endBandCoord q z)) :
    MemLp g 2 (volume.restrict thricePuncturedSphereReal) ∧
      (eLpNorm g 2 (volume.restrict thricePuncturedSphereReal)).toReal ≤ 2 * c := by
  set N := Icc (R - 1) (R + 1) ×ˢ Icc (0 : ℝ) 1
  have hN : MeasurableSet N := measurableSet_Icc.prod measurableSet_Icc
  have hc0 : 0 ≤ c :=
    (norm_nonneg _).trans (hc (R, 0) ⟨⟨by linarith, by linarith⟩, le_rfl, zero_le_one⟩)
  have hGm : AEStronglyMeasurable (N.indicator Φ) StripSobolev.stripMeasure :=
    (aestronglyMeasurable_indicator_iff hN).2 (hΦ.aestronglyMeasurable hN)
  have hGc (ζ : ℝ × ℝ) : ‖N.indicator Φ ζ‖ ≤ c := by
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le' hc (fun _ _ ↦ hc0) ζ
  have hG : MemLp (N.indicator Φ) 2 StripSobolev.stripMeasure :=
    StripSobolev.memLp_stripMeasure_of_bound_of_eq_zero hGm (R := |R| + 1) (fun ζ _ ↦ hGc ζ)
      (fun ζ hζ ↦ indicator_of_notMem (fun h ↦ (not_lt.2 (abs_le.2
        ⟨by linarith [h.1.1, neg_abs_le R], by linarith [h.1.2, le_abs_self R]⟩)) hζ) Φ) 2
  -- The neck has area `2`.
  have hGn : eLpNorm (N.indicator Φ) 2 StripSobolev.stripMeasure ≤ 2 * ENNReal.ofReal c :=
    StripSobolev.eLpNorm_le_of_ae_bound_of_ae_eq_zero_off_window one_le_two hGm
      (.of_forall fun _ hζ ↦ indicator_of_notMem hζ _) (.of_forall hGc)
  refine ⟨(memLp_congr_ae hg).2 ((positiveEndBandChart q).memLp_inv_smul_comp_bandCoord hG), ?_⟩
  rw [eLpNorm_congr_ae hg, ← positiveEndBandChart_scale, ← positiveEndBandChart_bandCoord,
    (positiveEndBandChart q).eLpNorm_inv_smul_comp_bandCoord hGm]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) (hGn.trans_eq ?_)
  rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]

/-! ### Transfer of `W^{1,2}` along an end chart -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- If a continuous function `β` vanishes near every point of the plane outside `S` other than the
center of the end `q`, then `√ρ β` is continuous away from that center. -/
theorem continuousAt_sqrt_cylindricalWeight_mul {q : Puncture} {β : ℝ × ℝ → ℝ}
    (hβ : Continuous β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {z : ℝ × ℝ} (hz : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    ContinuousAt (fun z ↦ √(cylindricalWeight z) * β z) z := by
  by_cases hzS : z ∈ thricePuncturedSphereReal
  · exact (Real.continuous_sqrt.continuousAt.comp
      (isWeight_cylindricalWeight.continuousOn.continuousAt
        (isOpen_thricePuncturedSphereReal.mem_nhds hzS))).mul hβ.continuousAt
  · have hzβ : z ∉ tsupport β := fun h ↦ hzS (hβS z h hz)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzβ] with y hy
    simp [hy]

/-- Read along the end chart, a continuous cutoff `β` with `|β| ≤ B` away from the center `c_q` of
the end is essentially bounded on the strip. -/
theorem memLp_comp_positiveEndChart (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : Continuous β)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter → |β z| ≤ B) :
    MemLp (fun ζ ↦ β (positiveEndChart q ζ)) ∞ StripSobolev.stripMeasure :=
  memLp_top_of_bound (hβ.comp (contDiff_positiveEndChart q 0).continuous
    |>.aestronglyMeasurable) B (ae_of_all _ fun ζ ↦ by
      simpa using hB _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))

/-- The jet coefficient of the transfer along an end chart is bounded by `2πB + 2πB + 2B` if
`|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` are bounded by `B` away from the center `c_q` of the
end. -/
theorem norm_transferCoeff_positiveEndBandChart_le_of_bound (q : Puncture) {β : ℝ × ℝ → ℝ}
    {B : ℝ}
    (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B) (ζ : ℝ × ℝ) :
    ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight β ζ‖ ≤
      2 * π * B + 2 * π * B + 2 * B := by
  obtain ⟨h₁, h₂, h₃⟩ := hB _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)
  refine ((positiveEndBandChart q).norm_transferCoeff_le _ _ ζ).trans ?_
  rw [positiveEndBandChart_chart, positiveEndBandChart_scale, positiveEndChartScale_apply]
  nlinarith [Real.pi_pos]

/-- The jet coefficient of the transfer along an end chart is essentially bounded, for a `C¹` cutoff
`β` vanishing near every point of the plane outside `S` other than the center `c_q` of the end, if
`|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` are bounded by `B` away from `c_q`. -/
theorem memLp_transferCoeff_positiveEndBandChart (q : Puncture) {β : ℝ × ℝ → ℝ}
    (hβ : ContDiff ℝ 1 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B) :
    MemLp ((positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight β) ∞
      StripSobolev.stripMeasure :=
  memLp_top_of_bound ((positiveEndBandChart q).continuous_transferCoeff hβ
    (continuous_iff_continuousAt.2 fun ζ ↦
      (continuousAt_sqrt_cylindricalWeight_mul hβ.continuous hβS
        (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ)).comp
        (positiveEndBandChart q).continuous_chart.continuousAt)).aestronglyMeasurable _
    (ae_of_all _ (norm_transferCoeff_positiveEndBandChart_le_of_bound q hB))

/-- **The transfer along an end chart maps `W^{1,2}` of the cylinder into `W^{1,2}_0(S)`.** For a
`C²` cutoff `β` vanishing near every point of the plane outside `S` other than the center `c_q` of
the end, with `|β|`, `|w - c_q| √ρ |β|` and `|w - c_q| ‖dβ‖` bounded away from `c_q`, the transfer
of an element of `W^{1,2}(ℝ × S¹, V)` lies in `W^{1,2}_0(S, V)` for the cylindrical weight. -/
theorem transfer_positiveEndBandChart_mem_H1 (q : Puncture) {β : ℝ × ℝ → ℝ}
    (hβ : ContDiff ℝ 2 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B)
    {f : Lp (V × V × V) 2 StripSobolev.stripMeasure} (hf : f ∈ CylinderSobolev.H1 V) :
    (positiveEndBandChart q).transfer cylindricalWeight β f ∈
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight :=
  (positiveEndBandChart q).transfer_mem_H1
    (fun _ hξ hξp _ hz ↦ contDiffAt_comp_endBandCoord q hξ hξp
      (ne_positiveEndBandChart_center_iff.1 hz)) hβ
    (fun z hz hc ↦ hβS z hz (ne_positiveEndBandChart_center_iff.1 hc))
    (memLp_transferCoeff_positiveEndBandChart q (hβ.of_le one_le_two) hβS hB) hf

/-- **The jet coefficient of the transfer with the cutoff `1` is bounded below**: it loses at most a
factor `2`. At `w = φ'_q(ζ)` with conformal scale `r`, the value component is multiplied by
`r √ρ(w) ≥ 2π`, since `r = 2π |w - c_q|` and `√ρ(w) ≥ |w - c_q|⁻¹`, and the two derivative
components are rotated by the unit tangent of the chart, which the inverse rotation undoes up to a
factor `2` in the sup norm. -/
theorem norm_le_two_mul_norm_transferCoeff_one (q : Puncture) (ζ : ℝ × ℝ) (v : V × V × V) :
    ‖v‖ ≤ 2 * ‖(positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ v‖ := by
  set r := positiveEndChartScale q ζ with hr_def
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 with ha_def
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 with hb_def
  set c := (positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ v with hc_def
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  have hab : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, ← sq_positiveEndChartScale_eq_sq_add_sq]
    exact div_self (by positivity)
  have ha : |a / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (b / r)])
  have hb : |b / r| ≤ 1 := (sq_le_one_iff_abs_le_one _).1 (by nlinarith [sq_nonneg (a / r)])
  -- The value component is multiplied by `r √ρ(w) ≥ 1`.
  have hρ : 1 ≤ r * √(cylindricalWeight (positiveEndChart q ζ)) := by
    have hρ0 := sqrt_cylindricalWeight_positiveEndChart_pos q ζ
    have h := (inv_le_iff_one_le_mul₀ hρ0).1 (inv_sqrt_cylindricalWeight_le_norm_sub_endCenter q
      (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
    rw [hr_def, positiveEndChartScale_apply]
    nlinarith [Real.two_le_pi]
  have hc : c = ((r * √(cylindricalWeight (positiveEndChart q ζ))) • v.1,
      (a / r) • v.2.1 - (b / r) • v.2.2, (b / r) • v.2.1 + (a / r) • v.2.2) := by
    simp only [hc_def, ConformalBandChart.transferCoeff_apply, positiveEndBandChart_chart,
      positiveEndBandChart_scale, fderiv_const_apply, zero_apply, mul_zero, zero_smul, zero_add,
      mul_one, one_mul, ← hr_def, ← ha_def, ← hb_def]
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
  have h1 : ‖c.1‖ = r * √(cylindricalWeight (positiveEndChart q ζ)) * ‖v.1‖ := by
    rw [hc, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  nlinarith [norm_nonneg v.1, norm_nonneg c]

end Transfer

/-! ### Cutoffs near the punctures -/

section EndCutoff

private theorem two_lt_exp_four_pi : 2 < exp (4 * π) := by
  nlinarith [Real.add_one_le_exp (4 * π), Real.two_le_pi]

/-- The constant term of the cutoff of the end `q`. -/
private def endA (q : Puncture) : ℝ := if q = inf then -1 else 2

/-- The coefficient of the squared distance to the center in the cutoff of the end `q` at the
height `T`. -/
private def endB (q : Puncture) (T : ℝ) : ℝ :=
  if q = inf then exp (-(4 * π * T)) / 4 else -(4 * exp (4 * π * T))

/-- The cutoff of the end `q` at the height `T`, the radial cutoff
`ψ(a + b |w - c_q|²)` around the center of the end read through `Complex.equivRealProdCLM`: it
vanishes below the height `T - 1` of the end and is one beyond the height `T + 1`. -/
def endCutoff (q : Puncture) (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  smoothTransition (endA q + endB q T * ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2)

/-- The end cutoffs are smooth. -/
theorem contDiff_endCutoff (q : Puncture) (T : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (endCutoff q T) :=
  smoothTransition.contDiff_add_mul_norm_sub_sq_comp
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) _ _ _

/-- The end cutoffs are nonnegative. -/
theorem endCutoff_nonneg (q : Puncture) (T : ℝ) (z : ℝ × ℝ) : 0 ≤ endCutoff q T z :=
  smoothTransition.nonneg _

/-- The end cutoffs are at most one. -/
theorem endCutoff_le_one (q : Puncture) (T : ℝ) (z : ℝ × ℝ) : endCutoff q T z ≤ 1 :=
  smoothTransition.le_one _

private theorem abs_endA_le (q : Puncture) : |endA q| ≤ 2 := by
  unfold endA
  split_ifs <;> norm_num

/-- Read in the positive end chart of an input end, the argument of the end cutoff is
`2 - exp (4π (T - s))`. -/
private theorem endArg_positiveEndChart_of_ne_inf {q : Puncture} (hq : q ≠ inf) (T : ℝ)
    (ζ : ℝ × ℝ) :
    endA q + endB q T *
        ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 =
      2 - exp (4 * π * (T - ζ.1)) := by
  have hexp : exp (4 * π * T) * exp (-(2 * π * ζ.1)) ^ 2 = exp (4 * π * (T - ζ.1)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter]
  cases q
  · simp only [endA, endB, reduceCtorEq, ite_false, endSign_zero, endScale_zero, one_mul]
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linear_combination (-1 : ℝ) * hexp
  · simp only [endA, endB, reduceCtorEq, ite_false, endSign_one, endScale_one, one_mul]
    rw [show ‖-(1 / 2 : ℂ)‖ = 1 / 2 by norm_num]
    linear_combination (-1 : ℝ) * hexp
  · exact absurd rfl hq

/-- Read in the positive end chart of the output end, the argument of the end cutoff is
`exp (4π (s - T)) - 1`. -/
private theorem endArg_positiveEndChart_inf (T : ℝ) (ζ : ℝ × ℝ) :
    endA inf + endB inf T *
        ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) - inf.endCenter‖ ^ 2 =
      exp (4 * π * (ζ.1 - T)) - 1 := by
  have hexp : exp (-(4 * π * T)) * exp (-(2 * π * (-1 * ζ.1))) ^ 2 =
      exp (4 * π * (ζ.1 - T)) := by
    rw [sq, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  rw [norm_equivRealProdCLM_symm_positiveEndChart_sub_endCenter]
  simp only [endA, endB, ite_true, endSign_inf, endScale_inf]
  rw [show ‖(2 : ℂ)‖ = 2 by norm_num]
  linear_combination hexp

/-- Below the height `T - 1` of the end, the argument of the end cutoff is negative. -/
private theorem endArg_positiveEndChart_neg (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1) :
    endA q + endB q T *
      ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 < 0 := by
  have h4 := two_lt_exp_four_pi
  by_cases hq : q = inf
  · subst hq
    rw [endArg_positiveEndChart_inf]
    have : exp (4 * π * (ζ.1 - T)) < 1 :=
      Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith
  · rw [endArg_positiveEndChart_of_ne_inf hq]
    have : exp (4 * π) ≤ exp (4 * π * (T - ζ.1)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith

/-- Beyond the height `T + 1` of the end, the argument of the end cutoff is at least one. -/
private theorem one_le_endArg_positiveEndChart (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : T + 1 ≤ ζ.1) :
    1 ≤ endA q + endB q T *
      ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖ ^ 2 := by
  have h4 := two_lt_exp_four_pi
  by_cases hq : q = inf
  · subst hq
    rw [endArg_positiveEndChart_inf]
    have : exp (4 * π) ≤ exp (4 * π * (ζ.1 - T)) :=
      Real.exp_le_exp.2 (by nlinarith [Real.pi_pos])
    linarith
  · rw [endArg_positiveEndChart_of_ne_inf hq]
    have : exp (4 * π * (T - ζ.1)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    linarith

/-- The end cutoff of `q` at the height `T` vanishes below the height `T - 1` of the end. -/
theorem endCutoff_positiveEndChart_eq_zero (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1) : endCutoff q T (positiveEndChart q ζ) = 0 :=
  smoothTransition.zero_of_nonpos (endArg_positiveEndChart_neg q h).le

/-- The end cutoff of `q` at the height `T` is one beyond the height `T + 1` of the end. -/
theorem endCutoff_positiveEndChart_eq_one (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : T + 1 ≤ ζ.1) : endCutoff q T (positiveEndChart q ζ) = 1 :=
  smoothTransition.one_of_one_le (one_le_endArg_positiveEndChart q h)

/-- The derivative of the end cutoff of `q` at the height `T` vanishes below the height `T - 1` and
beyond the height `T + 1` of the end. -/
theorem fderiv_endCutoff_positiveEndChart_eq_zero (q : Puncture) {T : ℝ} {ζ : ℝ × ℝ}
    (h : ζ.1 ≤ T - 1 ∨ T + 1 ≤ ζ.1) : fderiv ℝ (endCutoff q T) (positiveEndChart q ζ) = 0 :=
  smoothTransition.fderiv_add_mul_norm_sub_sq_comp_eq_zero
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
    (h.imp (fun h ↦ (endArg_positiveEndChart_neg q h).le) (one_le_endArg_positiveEndChart q))

/-- The end cutoff of `q` at the height `T` lives beyond the height `T - 1` of the end. -/
private theorem sub_one_lt_fst_positiveEndCoord_of_mem_tsupport (q : Puncture) {T : ℝ}
    {z : ℝ × ℝ} (hz : z ∈ tsupport (endCutoff q T))
    (hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    T - 1 < (positiveEndCoord q z).1 := by
  have h := smoothTransition.tsupport_add_mul_norm_sub_sq_subset _ _ _
    (tsupport_comp_subset_preimage _ Complex.equivRealProdCLM.symm.continuous hz)
  rw [mem_ofPred_eq, ← positiveEndChart_positiveEndCoord q hc] at h
  by_contra hs
  exact (endArg_positiveEndChart_neg q (not_lt.1 hs)).not_ge h

/-- For `T ≥ 1`, the end cutoff is supported in `S` away from the center of its end. -/
theorem mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff (q : Puncture) {T : ℝ}
    (hT : 1 ≤ T) {z : ℝ × ℝ} (hz : z ∈ tsupport (endCutoff q T))
    (hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter) : z ∈ thricePuncturedSphereReal := by
  rw [← positiveEndChart_positiveEndCoord q hc]
  exact positiveEndChart_mem_thricePuncturedSphereReal
    (by linarith [sub_one_lt_fst_positiveEndCoord_of_mem_tsupport q hz hc])

/-- The bounds on the end cutoffs required by the transfer along the end chart, uniformly in the
height `T ≥ 1`, with an explicit constant. -/
private theorem endCutoff_bound {L : ℝ} (hL : ∀ x, ‖deriv smoothTransition x‖ ≤ L) (q : Puncture)
    {T : ℝ} (hT : 1 ≤ T) {z : ℝ × ℝ} (hc : Complex.equivRealProdCLM.symm z ≠ q.endCenter) :
    |endCutoff q T z| ≤ 3 + L * (2 * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * 3) ∧
      ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
          (√(cylindricalWeight z) * |endCutoff q T z|) ≤
        3 + L * (2 * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * 3) ∧
      ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ (endCutoff q T) z‖ ≤
        3 + L * (2 * ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖ * 3) := by
  set Φ := (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hLΦ : 0 ≤ L * (2 * ‖Φ‖ * 3) := by positivity
  have h1 := smoothTransition.abs_le_one
    (endA q + endB q T * ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ ^ 2)
  refine ⟨by unfold endCutoff; linarith, ?_, ?_⟩
  · by_cases h0 : endCutoff q T z = 0
    · rw [h0, abs_zero, mul_zero, mul_zero]
      positivity
    -- On its support the cutoff lives on the part `s ≥ 0` of the end, where `|w - c_q|² ρ ≤ 5`.
    have hzt : z ∈ tsupport (endCutoff q T) := subset_tsupport _ h0
    have hs := sub_one_lt_fst_positiveEndCoord_of_mem_tsupport q hzt hc
    have hρ := norm_sub_endCenter_sq_mul_cylindricalWeight_le q
      (mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q hT hzt hc) (by linarith)
    have hsq : ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * √(cylindricalWeight z) ≤ 3 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (sq_nonneg _)]
      exact Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
    calc ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
          (√(cylindricalWeight z) * |endCutoff q T z|)
        = ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * √(cylindricalWeight z) *
            |endCutoff q T z| := by ring
      _ ≤ 3 * 1 := mul_le_mul hsq (by unfold endCutoff; exact h1) (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith
  · have hw : ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ (endCutoff q T) z‖ ≤
        2 * L * (1 + |endA q|) * ‖Φ‖ :=
      smoothTransition.norm_sub_mul_norm_fderiv_add_mul_norm_sub_sq_comp_le hL Φ q.endCenter
        (endA q) (endB q T) z
    have := abs_endA_le q
    have : 2 * L * (1 + |endA q|) * ‖Φ‖ ≤ L * (2 * ‖Φ‖ * 3) := by
      nlinarith [norm_nonneg Φ, mul_nonneg hL0 (norm_nonneg Φ)]
    linarith

/-- Outside the truncation `S_{T+1}`, one end cutoff at the height `T ≥ 1` is one and the others
vanish, so the end cutoffs sum to one. -/
theorem sum_endCutoff_eq_one {T : ℝ} (hT : 1 ≤ T) {z : ℝ × ℝ}
    (hz : z ∉ Complex.equivRealProdCLM.symm ⁻¹' truncation (T + 1)) :
    ∑ q, endCutoff q T z = 1 := by
  set w := Complex.equivRealProdCLM.symm z
  set X := exp (-(4 * π * T))
  set E := exp (4 * π * T)
  have hE : 2 ≤ E := two_lt_exp_four_pi.le.trans (Real.exp_le_exp.2 (by nlinarith [Real.pi_pos]))
  have hXE : X * E = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hX : 0 < X := Real.exp_pos _
  have hX2 : X ≤ 1 / 2 := by nlinarith
  have hw₀ := norm_nonneg w
  have hw₁ := norm_nonneg (w - 1)
  have ht₁ : ‖w‖ - 1 ≤ ‖w - 1‖ := by simpa using norm_sub_norm_le w 1
  have ht₂ : 1 - ‖w‖ ≤ ‖w - 1‖ := by
    simpa [norm_sub_rev] using norm_sub_norm_le (1 : ℂ) w
  -- The squared radii of the truncation `S_{T+1}`, against `exp (∓4πT)`.
  have ha : exp (-(2 * π * (T + 1))) ^ 2 ≤ X := by
    rw [← Real.exp_natCast_mul]
    exact Real.exp_le_exp.2 (by push_cast; nlinarith [Real.pi_pos])
  have hb : 2 * E ≤ exp (2 * π * (T + 1)) ^ 2 := by
    rw [← Real.exp_natCast_mul, show ((2 : ℕ) : ℝ) * (2 * π * (T + 1)) = 4 * π * T + 4 * π by
      push_cast; ring, Real.exp_add]
    nlinarith [Real.exp_pos (4 * π * T), two_lt_exp_four_pi]
  have ha₀ := Real.exp_pos (-(2 * π * (T + 1)))
  have hb₀ := Real.exp_pos (2 * π * (T + 1))
  rw [Puncture.sum_univ]
  simp only [endCutoff, endA, endB, reduceCtorEq, ite_false, ite_true, endCenter_zero,
    endCenter_one, endCenter_inf, sub_zero]
  rw [mem_preimage, truncation_eq] at hz
  simp only [mem_inter_iff, mem_ofPred_eq, Metric.mem_closedBall, dist_zero_right, not_and_or,
    not_le] at hz
  rcases hz with (h | h) | h
  · -- Near `0`: the cutoff of the end at `0` is one.
    have h : ‖w‖ ^ 2 < X / 4 := by nlinarith
    have hw : ‖w‖ < 1 / 2 := by nlinarith
    rw [smoothTransition.one_of_one_le (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith)]
    norm_num
  · -- Near `1`: the cutoff of the end at `1` is one.
    have h : ‖w - 1‖ ^ 2 < X / 4 := by nlinarith
    have hw : ‖w - 1‖ < 1 / 2 := by nlinarith
    rw [smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.one_of_one_le (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith)]
    norm_num
  · -- Far out: the cutoff of the end at `∞` is one.
    have h : 8 * E < ‖w‖ ^ 2 := by nlinarith
    have hw : 3 < ‖w‖ := by nlinarith
    rw [smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.zero_of_nonpos (by nlinarith),
      smoothTransition.one_of_one_le (by nlinarith)]
    norm_num

end EndCutoff

/-! ### The transfer with an end cutoff -/

section EndCutoffTransfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Bounds on the end cutoffs.** One positive bound for the end cutoffs at every height
`T ≥ 1`, in the form required by the transfer along the end chart
(`transfer_positiveEndBandChart_mem_H1`). -/
theorem exists_endCutoff_bound (q : Puncture) :
    ∃ B : ℝ, 0 < B ∧ ∀ T, 1 ≤ T → ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |endCutoff q T z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |endCutoff q T z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ (endCutoff q T) z‖ ≤ B := by
  obtain ⟨L, hL⟩ := smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  exact ⟨_, by positivity, fun _ hT _ hc ↦ endCutoff_bound hL q hT hc⟩

/-- The jet coefficients of the transfers along an end chart with the end cutoffs at the heights
`T ≥ 1` are bounded, uniformly in `T`. -/
theorem exists_forall_norm_transferCoeff_endCutoff_le (q : Puncture) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T, 1 ≤ T → ∀ ζ,
      ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (endCutoff q T) ζ‖ ≤
        τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound q
  exact ⟨_, by positivity, fun T hT ↦
    norm_transferCoeff_positiveEndBandChart_le_of_bound q (hB T hT)⟩

/-- Beyond the height `T + 1` of the positive end chart, where the end cutoff at the height `T` is
`1` to first order, the transfer with it has the jet coefficient of the transfer with the cutoff
`1`. -/
theorem transferCoeff_endCutoff_of_add_one_le {q : Puncture} {T : ℝ} {ζ : ℝ × ℝ}
    (hζ : T + 1 ≤ ζ.1) :
    (positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (endCutoff q T) ζ =
      (positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ :=
  (positiveEndBandChart q).transferCoeff_eq_of_eq_one (endCutoff_positiveEndChart_eq_one q hζ)
    (fderiv_endCutoff_positiveEndChart_eq_zero q (Or.inr hζ))

/-- The jet coefficient of the transfer with the end cutoff at a height `T ≥ 1` is essentially
bounded. -/
theorem memLp_transferCoeff_endCutoff (q : Puncture) {T : ℝ} (hT : 1 ≤ T) :
    MemLp ((positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (endCutoff q T)) ∞
      StripSobolev.stripMeasure :=
  memLp_transferCoeff_positiveEndBandChart q (contDiff_endCutoff q T)
    (fun _ hz hc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q hT hz hc)
    ((exists_endCutoff_bound q).choose_spec.2 T hT)

/-- **The far-end transfer.** The transfer along the end chart of `q` with the end cutoff at the
height `1`, which vanishes below the height `0` of the end chart and is `1` beyond the height `2`,
as a bounded operator from `W^{1,2}` of the cylinder to `W^{1,2}_0(S)`
(`transfer_positiveEndBandChart_mem_H1`). -/
def farEndTransfer (q : Puncture) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight :=
  (positiveEndBandChart q).transferH1
    (fun _ hF hFp _ hz ↦ contDiffAt_comp_endBandCoord q hF hFp
      (ne_positiveEndBandChart_center_iff.1 hz))
    (contDiff_endCutoff q 1)
    (fun _ hz hc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff q le_rfl hz
      (ne_positiveEndBandChart_center_iff.1 hc))
    (memLp_transferCoeff_endCutoff q le_rfl)

/-- As an `L²` jet, the far-end transfer is the transfer with the end cutoff at the height `1`. -/
@[simp]
theorem coe_farEndTransfer (q : Puncture) (x : CylinderSobolev.H1 V) :
    (farEndTransfer q x : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      (positiveEndBandChart q).transfer cylindricalWeight (endCutoff q 1)
        (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

/-- The far-end transfer is bounded by any bound of the jet coefficient of the transfer. -/
theorem norm_farEndTransfer_apply_le {q : Puncture} {τ : ℝ}
    (hτ : ∀ ζ,
      ‖(positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (endCutoff q 1) ζ‖ ≤ τ)
    (x : CylinderSobolev.H1 V) :
    ‖farEndTransfer q x‖ ≤ τ * ‖x‖ := by
  rw [← Submodule.norm_coe (farEndTransfer q x), ← Submodule.norm_coe x, coe_farEndTransfer]
  exact (positiveEndBandChart q).norm_transfer_apply_le (memLp_transferCoeff_endCutoff q le_rfl)
    hτ _

/-- Cutting the far-end transfer of a cylinder section off to the part of the end `q` beyond the
height `a` is transferring the part beyond `a` of its image under the jet coefficient of the
transfer. -/
theorem indicatorMultiplication_farEndTransfer (q : Puncture) (a : ℝ)
    (y : CylinderSobolev.H1 V) :
    Lp.indicatorMultiplication ℝ 2 (measurableSet_le_positiveEndCoord q a)
        (farEndTransfer q y : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      (positiveEndBandChart q).lpEquiv (Lp.indicatorMultiplication ℝ 2
        (measurableSet_le measurable_const measurable_fst : MeasurableSet {z : ℝ × ℝ | a ≤ z.1})
        (jetOperator 2 StripSobolev.stripMeasure
          ((positiveEndBandChart q).transferCoeff cylindricalWeight (endCutoff q 1))
          (y : Lp (V × V × V) 2 StripSobolev.stripMeasure))) := by
  rw [lpEquiv_positiveEndBandChart_indicatorMultiplication, coe_farEndTransfer,
    ConformalBandChart.transfer_apply]

end EndCutoffTransfer

end TauCeti.Floer
