/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing

/-!
# Gluing a cylinder operator into an end of a sphere with moving input ends, on `W^{1,p}`

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with
nonzero scales `a i`, and an output end at `∞`; the associativity family of the pair-of-pants
product lives on such spheres. The Newton iteration that glues a Floer cylinder into an end works
on `W^{1,p}`, `p > 2`, of the metric `ρ (ds² + dt²)` for the cylindrical weight
`ρ = TauCeti.Floer.movingEndsWeight c` (`TauCeti.ConformalSobolev.W1p`), and its linear input is a
right inverse of the linearized operator along the pre-glued map on `W^{1,p}`, bounded
independently of the neck length. This file is the `W^{1,p}` counterpart, for `2 ≤ p < ∞`, of the
gluing estimate on `W^{1,2}` at an end of a sphere with moving input ends
(`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`).

* **The far-end transfer on `W^{1,p}`.** Read along the band chart of an end
  (`TauCeti.Floer.movingEndBandChart`), the conformal factor `r √ρ` of the metric is at least `1`
  beyond the height `0` of the end (`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt`), and
  below the height `2` the cutoff of the end vanishes to first order, so that the jet coefficient
  of the transfer with it vanishes there
  (`TauCeti.Floer.transferCoeff_movingEndFarCutoff_of_le_two`). So for `p ≥ 2` the `W^{1,p}` jet
  coefficient of the transfer with the cutoff of the end is at most that of the `W^{1,2}` transfer
  (`TauCeti.Floer.norm_areaTransferCoeff_movingEndFarCutoff_le`), and the `W^{1,p}` transfer along
  the end is a far-end transfer from `W^{1,p}` of the cylinder to `W^{1,p}_0` of the sphere minus
  the centers (`TauCeti.Floer.movingEndFarTransferW1p`).
* **Right inverses.** If an operator `D` on the sphere minus the centers and a cylinder operator
  `D_N` whose ends match at the end `e`, read through the `W^{1,p}` jet coefficient of the
  transfer, have bounded right inverses on `W^{1,p}`, then so does every operator glued from them
  along a long neck, with a bound independent of the neck length
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p`). This is
  the gluing estimate for an `Lᵖ` scale,
  `TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
  for the area scale of `ρ` along the band chart of the end and the far-end transfer on `W^{1,p}`.
* **The conformal factor at the output end.** Read along the output end chart `φ'_∞`, the
  conformal factor `r √ρ` tends to `2π √(n + 1)` as `s → ∞`, for `n` input ends
  (`TauCeti.Floer.tendsto_movingEndBandChart_none_scale_mul_sqrt_movingEndsWeight`): the conformal
  scale is `2π |w|`, and `|w|² ρ(w)` tends to `n + 1` as `w → ∞`
  (`TauCeti.Floer.tendsto_norm_sq_mul_movingEndsWeight_cobounded`). So the `W^{1,p}` jet
  coefficient of the transfer along the output end is eventually close to
  `(2π √(n + 1)) ^ (2 / p - 1)` times that of the `W^{1,2}` transfer, which is how the coefficient
  fields of the linearized Floer operators are read on `W^{1,p}`.

## Main definitions

* `TauCeti.Floer.movingEndFarTransferW1p`: the transfer along the band chart of an end with the
  cutoff of the end, from `W^{1,p}` of the cylinder to `W^{1,p}_0` of the sphere minus the centers.

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p`: operators
  glued from an operator on the sphere minus the centers and a cylinder operator at an end have
  right inverses on `W^{1,p}` bounded independently of the neck length.
* `TauCeti.Floer.tendsto_movingEndBandChart_none_scale_mul_sqrt_movingEndsWeight`: the conformal
  factor of the cylindrical metric read along the output end chart tends to `2π √(n + 1)`.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the associativity of the pair-of-pants product through spheres with moving
  input ends, and on gluing Floer cylinders to their ends.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of glued Cauchy–Riemann operators on `W^{1,p}`.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti.Floer

variable {ι : Type*} {c a : ι → ℂ}

/-! ### The far-end transfer on `W^{1,p}` -/

section FarEndTransferW1p

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- Beyond the height `4` of an end, the `W^{1,p}` jet coefficient of the transfer with the cutoff
of the end is that of the cutoff `1`, for every weight `ρ`. -/
theorem areaTransferCoeff_movingEndFarCutoff_of_four_le [Finite ι] {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) (ρ : ℝ × ℝ → ℝ) {ζ : ℝ × ℝ} (hζ : 4 ≤ ζ.1) :
    (movingEndBandChart c a e ha).areaTransferCoeff (V := V) p ρ (movingEndFarCutoff c a e) ζ =
      (movingEndBandChart c a e ha).areaTransferCoeff p ρ (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_movingEndFarCutoff_of_four_le ha ρ hζ]

variable [Fintype ι]

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer along the band chart of an end, for
the cylindrical weight of the sphere and the cutoff of the end, is at most the jet coefficient of
the `W^{1,2}` transfer: where the cutoff does not vanish to first order, beyond the height `2` of
the end, the conformal factor `r √ρ` read in the chart is at least `1`. -/
theorem norm_areaTransferCoeff_movingEndFarCutoff_le (e : Option ι)
    (ha : ∀ i, e = some i → a i ≠ 0) (hp : 2 ≤ p) (ζ : ℝ × ℝ) :
    ‖(movingEndBandChart c a e ha).areaTransferCoeff (V := V) p (movingEndsWeight c)
        (movingEndFarCutoff c a e) ζ‖ ≤
      ‖(movingEndBandChart c a e ha).transferCoeff (V := V) (movingEndsWeight c)
        (movingEndFarCutoff c a e) ζ‖ := by
  rcases le_or_gt ζ.1 2 with hζ | hζ
  · rw [ConformalBandChart.areaTransferCoeff_def,
      transferCoeff_movingEndFarCutoff_of_le_two ha _ hζ, smul_zero]
  · have h := (movingEndBandChart c a e ha).norm_areaTransferCoeff_le_mul_norm_transferCoeff
      (V := V) hp (movingEndFarCutoff c a e) one_pos (ρ := movingEndsWeight c)
      (by simpa only [movingEndBandChart_chart] using
        one_le_movingEndBandChart_scale_mul_sqrt e ha (by linarith : (0 : ℝ) < ζ.1))
    rwa [Real.one_rpow, one_mul] at h

/-- Under the hypotheses of `exists_forall_norm_transferCoeff_movingEndFarCutoff_le`, for `p ≥ 2`
the `W^{1,p}` jet coefficient of the transfer along the band chart of an end with its cutoff is
essentially bounded. -/
theorem memLp_areaTransferCoeff_movingEndFarCutoff (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) (hp : 2 ≤ p) :
    MemLp ((movingEndBandChart c a e fun i _ ↦ ha i).areaTransferCoeff (V := V) p
      (movingEndsWeight c) (movingEndFarCutoff c a e)) ∞ StripSobolev.stripMeasure := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  exact memLp_top_of_bound
    ((movingEndBandChart c a e fun i _ ↦ ha i).aestronglyMeasurable_areaTransferCoeff
      (isWeight_movingEndsWeight c)
      (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e).aestronglyMeasurable) τ
    (.of_forall fun ζ ↦ (norm_areaTransferCoeff_movingEndFarCutoff_le e _ hp ζ).trans (hτ ζ))

variable [Fact (1 ≤ p)]

/-- **The far-end transfer of an end of a sphere with moving input ends on `W^{1,p}`.** Under the
hypotheses of `exists_forall_norm_transferCoeff_movingEndFarCutoff_le` and for `2 ≤ p < ∞`, the
`W^{1,p}` transfer along the band chart of the end `e` with the cutoff of the end at the height
`3`, which vanishes below the height `2` and is `1` beyond the height `4`, as a bounded operator
from `W^{1,p}` of the cylinder to `W^{1,p}_0` of the sphere minus the centers for its cylindrical
weight (`TauCeti.ConformalBandChart.transferW1p`). It is the counterpart on `W^{1,p}` of
`TauCeti.Floer.movingEndFarTransfer`. -/
noncomputable def movingEndFarTransferW1p (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) (hp : 2 ≤ p)
    (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p :=
  (movingEndBandChart c a e fun i _ ↦ ha i).transferW1p (isWeight_movingEndsWeight c) hpt
    (fun _ hF hFp _ hz ↦ contDiffAt_comp_movingEndBandChart_bandCoord e _ hF hFp hz)
    (contDiff_movingEndFarCutoff c a e) (mem_of_mem_tsupport_movingEndFarCutoff ha hsep hout e)
    (memLp_areaTransferCoeff_movingEndFarCutoff ha hsep hout e hp)

/-- As an `Lᵖ` jet, the far-end transfer of an end on `W^{1,p}` is the `W^{1,p}` transfer along its
band chart with its cutoff. -/
@[simp]
theorem coe_movingEndFarTransferW1p (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) (hp : 2 ≤ p)
    (hpt : p ≠ ∞) (x : CylinderSobolev.W1p V p) :
    (movingEndFarTransferW1p ha hsep hout e hp hpt x : Lp (V × V × V) p
      (ConformalSobolev.areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c))) =
      (movingEndBandChart c a e fun i _ ↦ ha i).areaTransfer (isWeight_movingEndsWeight c) hpt
        (movingEndFarCutoff c a e) (x : Lp (V × V × V) p StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

end FarEndTransferW1p

/-! ### Gluing at an end on `W^{1,p}` -/

section Gluing

variable [Fintype ι] {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Gluing a cylinder operator into an end of an operator on a sphere with moving input ends, on
`W^{1,p}`.** Let `2 ≤ p < ∞`, and let the discs `|w - c i| < |a i| / 2` of the input ends be
pairwise disjoint and contained in the disc `|w| ≤ 2 exp (2π)`. Let `D` be a first-order operator
on the sphere minus the centers `c i`, realized from `W^{1,p}_0` to `Lᵖ` of the metric
`ρ (ds² + dt²)` for the cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c` through a
coefficient field `M` on orthonormal jets, essentially bounded for the area measure, as for
`TauCeti.SymplecticForm.floerConformalW1pOperator`, and let `D_N` be a first-order operator on the
cylinder `ℝ × S¹`, realized from `W^{1,p}(ℝ × S¹, V)` to `Lᵖ` through an essentially bounded
coefficient field `N`. Suppose that their ends match at the end `e`: read along its chart with the
`W^{1,p}` jet coefficient of the transfer with the cutoff `1`, the coefficient field of `D`
converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`, uniformly in `t`.
Suppose that `D` and `D_N` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the sphere minus the centers whose coefficient field `M'` is bounded by
`B`, is within `δ` of `M` where the height on the end `e` is below `R`, and, read along the chart of
`e`, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a bounded
linear right inverse on `W^{1,p}` of norm at most `C`. This is the counterpart on `W^{1,p}` of
`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ StripSobolev.stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (movingEndChart c a e (s, t))).comp
      ((movingEndBandChart c a e fun i _ ↦ ha i).areaTransferCoeff p (movingEndsWeight c)
        (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p}
    (hQ₁ : ((jetOperator p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) M).comp
      (ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p StripSobolev.stripMeasure N).comp
      (CylinderSobolev.W1p V p).subtypeL).comp Q₂ = ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)),
        movingEndCoord c a e z < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(M' (movingEndChart c a e ζ)).comp
            ((movingEndBandChart c a e fun i _ ↦ ha i).areaTransferCoeff p (movingEndsWeight c)
              (fun _ ↦ 1) ζ) -
          N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) →
      ∃ Q : Lp W p (ConformalSobolev.areaMeasure
          {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →L[ℝ]
          ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c) p,
        ((jetOperator p (ConformalSobolev.areaMeasure
            {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) M').comp
          (ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c) p).subtypeL).comp Q = ContinuousLinearMap.id ℝ _ ∧
          ‖Q‖ ≤ C := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := V) ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hc : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  have hb (z : ℝ × ℝ) : (Φ.bandCoord z).1 = movingEndCoord c a e z :=
    fst_movingEndBandChart_bandCoord e _ z
  have hs := Φ.isLpScale_areaScale (isWeight_movingEndsWeight c)
    (zero_lt_one.trans_le Fact.out).ne' hpt
  have h := hs.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (Tr := movingEndFarTransferW1p ha hsep hout e hp hpt)
    (fun x ↦ by rw [coe_movingEndFarTransferW1p, ConformalBandChart.areaTransfer_apply,
      ConformalBandChart.areaLpEquiv_def])
    (memLp_areaTransferCoeff_movingEndFarCutoff ha hsep hout e hp)
    (fun ζ ↦ (norm_areaTransferCoeff_movingEndFarCutoff_le e _ hp ζ).trans (hτ ζ))
    (fun _ hζ ↦ areaTransferCoeff_movingEndFarCutoff_of_four_le _ _ hζ) hM hN
    (by rwa [hc]) hNG hQ₁ hQ₂ B
  simpa only [hc, hb] using h

end Gluing

/-! ### The conformal factor at the output end -/

section Limit

variable [Fintype ι]

/-- **The conformal factor of a sphere with moving input ends at its output end.** Read along the
output end chart `φ'_∞`, the conformal factor `r √ρ` of the metric `ρ (ds² + dt²)` of the
cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c` tends to `2π √(n + 1)` as the height `s`
of the chart tends to `∞`, for `n` input ends: the conformal scale is `2π |w|` at the point `w` of
the end, which tends to `∞`, where `|w|² ρ(w)` tends to `n + 1`. -/
theorem tendsto_movingEndBandChart_none_scale_mul_sqrt_movingEndsWeight
    (ha : ∀ i, (none : Option ι) = some i → a i ≠ 0) :
    Tendsto (fun ζ ↦ (movingEndBandChart c a none ha).scale ζ *
      √(movingEndsWeight c ((movingEndBandChart c a none ha).chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π * √(Fintype.card ι + 1))) := by
  have hw := tendsto_norm_atTop_iff_cobounded.1
    tendsto_norm_equivRealProdCLM_symm_positiveEndChart_inf
  have h := ((tendsto_norm_sq_mul_movingEndsWeight_cobounded c).comp hw).sqrt.const_mul (2 * π)
  refine h.congr fun ζ ↦ ?_
  rw [movingEndBandChart_scale, movingEndBandChart_chart, movingEndCenter_none, sub_zero,
    movingEndChart_none, comp_apply, ContinuousLinearEquiv.apply_symm_apply,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  ring

end Limit

end TauCeti.Floer
