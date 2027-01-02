/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.Decay

/-!
# `W^{1,p}` sections of the pair of pants along the ends

Let `S = ℂ ∖ {0, 1}` be the pair of pants with the metric `ρ |dw|²` that is cylindrical on its three
ends (`TauCeti.Floer.cylindricalWeight`). This file reads elements of `W^{1,p}(S, V)` in the
positive end charts `φ'_q` (`TauCeti.Floer.positiveEndChart`), whose domain is a half-cylinder with
`s → ∞` at the puncture.

* If `ξ` is `C¹` on `S` and its orthonormal jet lies in `Lᵖ(S, ρ ds dt)`, `0 < p < ∞`, then the
  derivative of `ξ ∘ φ'_q` lies in `Lᵖ` of the half-strip `(0, ∞) × [0, 1]`
  (`TauCeti.Floer.memLp_fderiv_comp_positiveEndChart`), because the conformal factor of the end
  chart is bounded below.
* For `2 < p < ∞`, the continuous representative of an element of `W^{1,p}_0(S, V)` tends to zero
  along every end, uniformly in the angular coordinate
  (`TauCeti.Floer.tendstoUniformly_continuousValue_comp_positiveEndChart`), because it is small off
  a compact subset of `S`, which the end chart leaves. So adding it to a map does not change the
  uniform limits of the loops of the map along the ends
  (`TauCeti.Floer.tendstoUniformly_add_continuousValue_comp_positiveEndChart`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Appendix B.1, on the Sobolev embedding for `p > 2`.
-/

public section

open Filter Set Function Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.ConformalSobolev
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal

namespace TauCeti.Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- **Sobolev maps have `Lᵖ` derivatives in the end charts.** Let `ξ` be `C¹` on the pair of pants
`S = ℂ ∖ {0, 1}`, with orthonormal jet in `Lᵖ(S, ρ ds dt)` for the cylindrical weight `ρ`,
`0 < p < ∞`. Then along every end `q` the derivative of `ξ ∘ φ'_q`, in the positive end chart
`φ'_q`, lies in `Lᵖ` on the half-strip `(0, ∞) × [0, 1]`. -/
theorem memLp_fderiv_comp_positiveEndChart (hp₀ : p ≠ 0) (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 1 ξ thricePuncturedSphereReal)
    (hj : MemLp (orthonormalJet cylindricalWeight ξ) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) (q : Puncture) :
    MemLp (fderiv ℝ (ξ ∘ positiveEndChart q)) p (stripMeasure.restrict (Ioi 0 ×ˢ univ)) := by
  have hA : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  have hmaps : MapsTo (positiveEndChart q) (Ioi 0 ×ˢ univ) thricePuncturedSphereReal :=
    fun ζ hζ ↦ positiveEndChart_mem_thricePuncturedSphereReal hζ.1
  -- Read the jet in the end chart, with the density of the area measure, which is at least one.
  have hread := (((positiveEndBandChart q).isLpScale_areaScale isWeight_cylindricalWeight hp₀
    hpt).memLp_smul_comp_chart hj).const_smul (20 * Real.pi)
  refine (hread.mono_measure Measure.restrict_le_self).mono ?_ ?_
  · have hd := (hξ.comp (contDiff_positiveEndChart q 1).contDiffOn
      hmaps).continuousOn_fderiv_of_isOpen hA le_rfl
    rw [Measure.restrict_comm hA.measurableSet]
    exact (hd.aestronglyMeasurable hA.measurableSet).mono_measure Measure.restrict_le_self
  refine (ae_restrict_iff' hA.measurableSet).2 (.of_forall fun ζ hζ ↦ ?_)
  set z := positiveEndChart q ζ
  set j := orthonormalJet cylindricalWeight ξ z with hjz
  rw [orthonormalJet_apply] at hjz
  have hd : DifferentiableAt ℝ ξ z := (hξ.differentiableOn one_ne_zero).differentiableAt
    (isOpen_thricePuncturedSphereReal.mem_nhds (hmaps hζ))
  have hB : ‖(√(cylindricalWeight z))⁻¹ • fderiv ℝ ξ z‖ ≤ 2 * ‖j‖ := by
    refine (ContinuousLinearMap.opNorm_le_norm_apply_one_zero_add_norm_apply_zero_one _).trans ?_
    have h₁ := (norm_fst_le j.2).trans (norm_snd_le j)
    have h₂ := (norm_snd_le j.2).trans (norm_snd_le j)
    rw [hjz] at h₁ h₂ ⊢
    rw [smul_apply, smul_apply]
    linarith
  have hscale : 1 ≤ (positiveEndBandChart q).areaScale p cylindricalWeight ζ := by
    rw [ConformalBandChart.areaScale_def]
    exact Real.one_le_rpow (one_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
      (by positivity)
  have h := norm_fderiv_comp_positiveEndChart_le q hζ.1.le hd hB
  rw [Pi.smul_apply, positiveEndBandChart_chart, norm_smul, norm_smul,
    Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (zero_le_one.trans hscale)]
  nlinarith [mul_le_mul_of_nonneg_right hscale (norm_nonneg j), Real.pi_pos]

variable [CompleteSpace V] [Fact (1 ≤ p)]

/-- **Elements of `W^{1,p}` tend to zero along the ends.** For `2 < p < ∞`, the continuous
representative of an element of `W^{1,p}_0(S, V)`, for the cylindrical weight of the pair of pants,
tends to zero along every end, uniformly in the angular coordinate. -/
theorem tendstoUniformly_continuousValue_comp_positiveEndChart (hp : 2 < p) (hpt : p ≠ ∞)
    (x : W1p V thricePuncturedSphereReal cylindricalWeight p) (q : Puncture) :
    TendstoUniformly (fun s t ↦ (continuousValue p hasBoundedGeometry_cylindricalWeight x ∘
      positiveEndChart q) (s, t)) (0 : ℝ → V) atTop := by
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  obtain ⟨D, hDS, hD, hlt⟩ := exists_isCompact_forall_norm_continuousValue_lt
    hasBoundedGeometry_cylindricalWeight hp hpt x hε
  obtain ⟨N, hN⟩ := exists_forall_le_fst_positiveEndBandChart_chart_notMem q hDS hD
  filter_upwards [eventually_ge_atTop N] with s hs t
  rw [Pi.zero_apply, dist_zero_left]
  exact hlt _ (by simpa using hN (s, t) hs)

/-- **Adding an element of `W^{1,p}` does not change the limits of the loops along the ends.** Let
`2 < p < ∞`. If the loops of `w` along the end `q` converge uniformly to `y`, then so do those of
`w + ξ`, for the continuous representative `ξ` of an element of `W^{1,p}_0(S, V)`. -/
theorem tendstoUniformly_add_continuousValue_comp_positiveEndChart (hp : 2 < p) (hpt : p ≠ ∞)
    {w : ℝ × ℝ → V} (x : W1p V thricePuncturedSphereReal cylindricalWeight p) (q : Puncture)
    {y : ℝ → V} (hwy : TendstoUniformly (fun s t ↦ (w ∘ positiveEndChart q) (s, t)) y atTop) :
    TendstoUniformly (fun s t ↦
      ((fun z ↦ w z + continuousValue p hasBoundedGeometry_cylindricalWeight x z) ∘
        positiveEndChart q) (s, t)) y atTop := by
  simpa using hwy.fun_add (tendstoUniformly_continuousValue_comp_positiveEndChart hp hpt x q)

end TauCeti.Floer
