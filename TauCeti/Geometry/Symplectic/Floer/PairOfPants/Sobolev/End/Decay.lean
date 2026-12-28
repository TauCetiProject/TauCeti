/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Analysis.Sobolev.Conformal.Decay
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Decay along the ends of the pair of pants of the elements of `W^{1,p}`

Let `ρ` be the cylindrical weight on the pair of pants `S = ℂ ∖ {0, 1}` and `2 < p < ∞`. A section
`ξ` in the Sobolev space `W^{1,p}_0(S, V)` of the metric `ρ (ds² + dt²)` is small off a compact
subset of `S` (`TauCeti.ConformalSobolev.exists_isCompact_norm_continuousValue_lt_and_eLpNorm_lt`).
This file reads that in the positive end chart `φ'_q` of an end `q`.

* `ξ ∘ φ'_q` tends to zero as `s → ∞`, uniformly in `t`
  (`TauCeti.Floer.tendstoUniformly_continuousValue_comp_positiveEndChart`).
* If `ξ` is `C¹` on `S`, then the energy `∫ ‖d(ξ ∘ φ'_q)‖²` over the bands
  `[s - c, s + c] × [0, 1]` of fixed width tends to zero as `s → ∞`
  (`TauCeti.Floer.tendsto_setLIntegral_enorm_fderiv_continuousValue_comp_positiveEndChart_sq`).
  Since `p ≠ 2`, the derivative need not be square integrable over the whole end. On a band, which
  has finite area, Hölder's inequality bounds its `L²` norm by its `Lᵖ` norm.

A solution of the Floer equation differing by such a `ξ` from one with exponential convergence at
the ends has the same limits at the ends, and little energy on bands far out.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Appendix B.1.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on Sobolev spaces on surfaces with cylindrical ends.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev TauCeti.StripSobolev
open scoped ENNReal NNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The elements of `W^{1,p}` tend to zero along the ends.** For `2 < p < ∞`, the continuous
representative of an element of `W^{1,p}_0(S, V)`, read in the positive end chart of an end, tends
to zero uniformly in the angular coordinate. -/
theorem tendstoUniformly_continuousValue_comp_positiveEndChart (hp : 2 < p) (hpt : p ≠ ∞)
    (x : W1p V thricePuncturedSphereReal cylindricalWeight p) (q : Puncture) :
    TendstoUniformly (fun s t ↦
      (continuousValue p hasBoundedGeometry_cylindricalWeight x ∘ positiveEndChart q) (s, t))
      (fun _ ↦ 0) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨L, hL, hLS, hsmall, -⟩ := exists_isCompact_norm_continuousValue_lt_and_eLpNorm_lt
    hasBoundedGeometry_cylindricalWeight hp hpt x hε
  obtain ⟨N, hN⟩ := exists_forall_le_fst_positiveEndBandChart_chart_notMem q hLS hL
  filter_upwards [eventually_ge_atTop N] with s hs t
  rw [dist_zero_left]
  exact hsmall _ (by simpa only [positiveEndBandChart_chart] using hN (s, t) hs)

omit [CompleteSpace V] in
/-- The derivative of `ξ ∘ φ'_q` is continuous on the part `s > 0` of the end `q`, for `ξ` of class
`C¹` on `S`. -/
private theorem continuousOn_fderiv_comp_positiveEndChart (q : Puncture) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal) :
    ContinuousOn (fderiv ℝ (ξ ∘ positiveEndChart q)) (Ioi 0 ×ˢ univ) :=
  (hξ.comp (contDiff_positiveEndChart q 1).contDiffOn
    (fun _ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1 :
      MapsTo _ (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) _)).continuousOn_fderiv_of_isOpen
        (isOpen_Ioi.prod isOpen_univ) le_rfl

omit [CompleteSpace V] in
/-- Let `ξ` be of class `C¹` on `S`, and let `N` be a measurable part of the half-plane `s > 0`
which the end chart `φ'_q` maps off a measurable set `L`. The `Lᵖ` norm of the derivative of
`ξ ∘ φ'_q` over `N ∩ (ℝ × [0, 1])` is at most `20π` times the `Lᵖ` norm of the orthonormal jet of
`ξ` off `L`. -/
theorem eLpNorm_fderiv_comp_positiveEndChart_le (hp : p ≠ ∞) (q : Puncture) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal) {L : Set (ℝ × ℝ)} (hL : MeasurableSet L)
    {N : Set (ℝ × ℝ)} (hN : MeasurableSet N) (hN0 : ∀ ζ ∈ N, 0 < ζ.1)
    (hNL : ∀ ζ ∈ N, positiveEndChart q ζ ∉ L) :
    eLpNorm (fderiv ℝ (ξ ∘ positiveEndChart q)) p (stripMeasure.restrict N) ≤
      ENNReal.ofReal (20 * Real.pi) * eLpNorm (orthonormalJet cylindricalWeight ξ) p
        ((areaMeasure thricePuncturedSphereReal cylindricalWeight).restrict Lᶜ) := by
  set g := Lᶜ.indicator (orthonormalJet cylindricalWeight ξ)
  have hw := isWeight_cylindricalWeight
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hg : AEStronglyMeasurable g (areaMeasure thricePuncturedSphereReal cylindricalWeight) :=
    (aestronglyMeasurable_orthonormalJet hw hξ).indicator hL.compl
  have hΦ := (positiveEndBandChart q).isLpScale_areaScale hw hp0 hp
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hL.compl.nullMeasurableSet,
    ← hΦ.eLpNorm_smul_comp_chart hg]
  have hf := (continuousOn_fderiv_comp_positiveEndChart q hξ).mono
    fun ζ hζ ↦ (⟨hN0 ζ hζ, mem_univ _⟩ : ζ ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ))
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (c := 20 * Real.pi) (hf.aestronglyMeasurable hN) ?_
    p).trans
    (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)
  filter_upwards [ae_restrict_mem hN] with ζ hζ
  have hz := positiveEndChart_mem_thricePuncturedSphereReal (q := q) (hN0 ζ hζ)
  have hρ : 0 < cylindricalWeight (positiveEndChart q ζ) := hw.pos _ hz
  -- The area scale is at least `1`, as `r √ρ ≥ 1`.
  have ha : 1 ≤ (positiveEndBandChart q).areaScale p cylindricalWeight ζ := by
    rw [ConformalBandChart.areaScale_def]
    exact Real.one_le_rpow (one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
      (by positivity)
  have hd : ‖(√(cylindricalWeight (positiveEndChart q ζ)))⁻¹ • fderiv ℝ ξ (positiveEndChart q ζ)‖ ≤
      2 * ‖orthonormalJet cylindricalWeight ξ (positiveEndChart q ζ)‖ := by
    have hs := Real.sqrt_pos.2 hρ
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hs.le, inv_mul_le_iff₀ hs]
    linarith [norm_fderiv_le_two_mul_sqrt_mul_norm_orthonormalJet (ξ := ξ) hρ]
  have h := norm_fderiv_comp_positiveEndChart_le q (hN0 ζ hζ).le
    ((hξ.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)).differentiableAt one_ne_zero) hd
  rw [positiveEndBandChart_chart, norm_smul, Real.norm_of_nonneg (zero_le_one.trans ha),
    show g (positiveEndChart q ζ) = _ from indicator_of_mem (hNL ζ hζ) _]
  calc _ ≤ _ := h
    _ = 20 * Real.pi * (1 * ‖orthonormalJet cylindricalWeight ξ (positiveEndChart q ζ)‖) := by ring
    _ ≤ _ := by gcongr

/-- **The energy on far bands tends to zero.** For `2 < p < ∞`, if the continuous representative `ξ`
of an element of `W^{1,p}_0(S, V)` is `C¹` on `S`, then the integral of `‖d(ξ ∘ φ'_q)‖²` over the
bands `[s - c, s + c] × [0, 1]` of the end `q` tends to zero as `s → ∞`. -/
theorem tendsto_setLIntegral_enorm_fderiv_continuousValue_comp_positiveEndChart_sq (hp : 2 < p)
    (hpt : p ≠ ∞) (x : W1p V thricePuncturedSphereReal cylindricalWeight p)
    (hx : ContDiffOn ℝ 1 (continuousValue p hasBoundedGeometry_cylindricalWeight x)
      thricePuncturedSphereReal) (q : Puncture) (c : ℝ) :
    Tendsto (fun s ↦ ∫⁻ ζ in Icc (s - c) (s + c) ×ˢ Icc 0 1, ‖fderiv ℝ
      (continuousValue p hasBoundedGeometry_cylindricalWeight x ∘ positiveEndChart q) ζ‖ₑ ^ 2)
      atTop (𝓝 0) := by
  set ξ := continuousValue p hasBoundedGeometry_cylindricalWeight x
  -- It suffices that the `L²` norms over the bands tend to zero.
  suffices h : Tendsto (fun s ↦ eLpNorm (fderiv ℝ (ξ ∘ positiveEndChart q)) 2
      (stripMeasure.restrict (Icc (s - c) (s + c) ×ˢ Icc 0 1))) atTop (𝓝 0) by
    have h2 := (ENNReal.continuous_pow 2).tendsto 0 |>.comp h
    rw [zero_pow two_ne_zero] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop c] with s hs
    have hsub : Icc (s - c) (s + c) ×ˢ Icc (0 : ℝ) 1 ⊆ Ioi 0 ×ˢ univ :=
      prod_mono (fun σ hσ ↦ (sub_pos.2 hs).trans_le hσ.1) (subset_univ _)
    rw [comp_apply, eLpNorm_two_sq_eq_lintegral
      (((continuousOn_fderiv_comp_positiveEndChart q hx).mono hsub).aestronglyMeasurable
        (measurableSet_Icc.prod measurableSet_Icc)), stripMeasure, Measure.restrict_restrict
      (measurableSet_Icc.prod measurableSet_Icc), inter_eq_left.2
        (prod_mono (subset_univ _) le_rfl)]
  have hexp : 0 ≤ 1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal := by
    have h2 : (2 : ℝ≥0∞).toReal ≤ p.toReal := ENNReal.toReal_mono hpt hp.le
    simpa using inv_anti₀ (by norm_num) h2
  set A : ℝ≥0∞ := ENNReal.ofReal (2 * c) ^ (1 / (2 : ℝ≥0∞).toReal - 1 / p.toReal)
  have hA : A ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp ENNReal.ofReal_ne_top
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε ↦ ?_
  -- Choose the size `δ` of the tail of `ξ` for which Hölder's inequality gives the bound `ε`.
  have hδ : Tendsto (fun δ : ℝ ↦ ENNReal.ofReal (20 * Real.pi) * ENNReal.ofReal δ * A) (𝓝[>] 0)
      (𝓝 0) := by
    have h := ENNReal.Tendsto.mul_const (ENNReal.Tendsto.const_mul
      (ENNReal.continuous_ofReal.tendsto 0) (.inr (ENNReal.ofReal_ne_top (r := 20 * Real.pi))))
      (.inr hA)
    exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using h)
  obtain ⟨δ, hδε, hδ⟩ := ((ENNReal.tendsto_nhds_zero.1 hδ ε hε).and self_mem_nhdsWithin).exists
  obtain ⟨L, hL, hLS, -, hsmall⟩ := exists_isCompact_norm_continuousValue_lt_and_eLpNorm_lt
    hasBoundedGeometry_cylindricalWeight hp hpt x hδ
  obtain ⟨N, hN⟩ := exists_forall_le_fst_positiveEndBandChart_chart_notMem q hLS hL
  filter_upwards [eventually_ge_atTop (max N 1 + c)] with s hs
  have hband (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc (s - c) (s + c) ×ˢ Icc (0 : ℝ) 1) : max N 1 ≤ ζ.1 := by
    linarith [hζ.1.1]
  have hb := eLpNorm_fderiv_comp_positiveEndChart_le hpt q hx hL.measurableSet
    (measurableSet_Icc.prod measurableSet_Icc)
    (fun ζ hζ ↦ zero_lt_one.trans_le ((le_max_right _ _).trans (hband ζ hζ)))
    fun ζ hζ ↦ by
      simpa only [positiveEndBandChart_chart] using hN ζ ((le_max_left _ _).trans (hband ζ hζ))
  rw [eLpNorm_congr_ae (ae_restrict_of_ae
    (ae_eq_orthonormalJet_continuousValue hasBoundedGeometry_cylindricalWeight hp hpt x hx))]
      at hsmall
  calc _ ≤ _ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp.le (by norm_num)
    _ ≤ ENNReal.ofReal (20 * Real.pi) * ENNReal.ofReal δ * A := by
        rw [Measure.restrict_apply_univ, stripMeasure_Icc_prod_Icc,
          show s + c - (s - c) = 2 * c by ring]
        gcongr
        exact hb.trans (by gcongr)
    _ ≤ ε := hδε

end TauCeti.Floer
