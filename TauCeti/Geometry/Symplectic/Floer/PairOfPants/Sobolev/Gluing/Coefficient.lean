/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.W1p
import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p.Convergence
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction

/-!
# Glued coefficient fields on the pair of pants, read through the `W^{1,p}` transfer

Linear gluing at the end `q` of the pair of pants `S = ℂ ∖ {0, 1}` concerns coefficient fields `M'`
on `S` glued from a field `M` on `S` and a field `N` on the cylinder: `M'` is close to `M` below a
height `R` of the end, and beyond it, read in the end chart, to the translate of `N` by `2R`. On
`W^{1,2}` fields are read through the jet coefficient of the transfer
(`TauCeti.ConformalBandChart.transferCoeff`), and on `W^{1,p}` through its `W^{1,p}` jet coefficient
(`TauCeti.ConformalBandChart.areaTransferCoeff`), which is `(r √ρ) ^ (2 / p - 1)` times the first,
for the conformal factor `r √ρ` of the cylindrical metric read in the end chart.

Far out on the end `r √ρ` tends to a positive constant `c`
(`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf`,
`TauCeti.Floer.tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf`). So fields glued
from `M` and `N` on `W^{1,2}` are glued from `M` and `k N` on `W^{1,p}` for some `k > 0`; the proof
takes `k = c ^ (2 / p - 1)`, which the statements do not record
(`TauCeti.Floer.exists_pos_smul_glued_areaTransferCoeff`), by the corresponding statement for a
conformal band chart (`TauCeti.ConformalBandChart.exists_pos_smul_glued_areaTransferCoeff`). This
supplies the hypotheses of the linear gluing theorems on `W^{1,p}`, such as
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_endGluing_w1p`, for the coefficient
fields of linearized Floer operators, which are compared on `W^{1,2}`.
-/

public section

open Set Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open TauCeti.StripSobolev (stripMeasure)
open scoped ENNReal

namespace TauCeti.Floer

/-- Along the end `q`, the conformal factor `r √ρ` of the cylindrical metric read in the end chart
tends to a positive limit as the height `s` of the chart tends to `∞`. -/
private theorem exists_pos_tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight
    (q : Puncture) :
    ∃ c > 0, Tendsto (fun ζ ↦ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ))) (comap Prod.fst atTop) (𝓝 c) := by
  by_cases hq : q = Puncture.inf
  · subst hq
    exact ⟨_, by positivity, tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_inf⟩
  · exact ⟨_, by positivity,
      tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight_of_ne_inf hq⟩

/-- **Glued coefficient fields, read through the `W^{1,p}` transfer.** Let `M` be a coefficient
field on `S` and `N` a bounded one on the cylinder, whose ends match at the end `q` of `S` when `M`
is read through the jet coefficient of the `W^{1,2}` transfer: both converge to `G(t)`. Let the
coefficient fields `M'_R` be glued from them: essentially bounded independently of `R`, and for
every `δ > 0` and every large `R` within `δ` of `M` below the height `R` of the end, and within `δ`
of the translate of `N` by `2R` beyond it, read through the same jet coefficient.

Then there is `k > 0` such that `M` and `k N` match in the same way, and the `M'_R` are glued from
them for the area measure, when fields on `S` are read through the `W^{1,p}` jet coefficient. -/
theorem exists_pos_smul_glued_areaTransferCoeff {V W : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] (q : Puncture) (p : ℝ≥0∞)
    {M N : ℝ × ℝ → V × V × V →L[ℝ] W} {BN : ℝ} (hNB : ∀ ζ, ‖N ζ‖ ≤ BN)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
      ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop
        (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {M' : ℝ → ℝ × ℝ → V × V × V →L[ℝ] W} {B : ℝ}
    (hglued : ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (M' R) ∞ (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, ‖M' R z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord q z).1 < R →
        ‖M' R z - M z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' R (positiveEndChart q ζ)).comp
            ((positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ)) :
    ∃ k > (0 : ℝ), ∃ G' : ℝ → V × V × V →L[ℝ] W,
      TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart q (s, t))).comp
        ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) (s, t))) G'
          atTop (Icc 0 1) ∧
      TendstoUniformlyOn (Function.curry fun ζ ↦ k • N ζ) G' atBot (Icc 0 1) ∧
      ∀ δ > 0, ∀ᶠ R in atTop,
        MemLp (M' R) ∞
          (ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight) ∧
        (∀ᵐ z ∂ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight,
          ‖M' R z‖ ≤ B) ∧
        (∀ᵐ z ∂ConformalSobolev.areaMeasure thricePuncturedSphereReal cylindricalWeight,
          (positiveEndCoord q z).1 < R → ‖M' R z - M z‖ ≤ δ) ∧
        (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
          ‖(M' R (positiveEndChart q ζ)).comp
              ((positiveEndBandChart q).areaTransferCoeff p cylindricalWeight (fun _ ↦ 1) ζ) -
            k • N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) := by
  obtain ⟨c, hc, hlim⟩ := exists_pos_tendsto_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q
  simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord, endBandCoord_apply] using
    (positiveEndBandChart q).exists_pos_smul_glued_areaTransferCoeff p hc hlim hNB
      (by simpa only [positiveEndBandChart_chart] using hMG) hNG
      (by simpa only [positiveEndBandChart_chart, positiveEndBandChart_bandCoord,
        endBandCoord_apply] using hglued)

end TauCeti.Floer
