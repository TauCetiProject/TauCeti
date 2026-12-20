/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Transfer

/-!
# Gluing a cylinder operator into the output end of a sphere with moving input ends, on `W^{1,p}`

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, with the
cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`, and an output end at `∞` charted by the
positive end chart `φ'_∞` of the pair of pants (`TauCeti.Floer.movingEndsOutputBandChart`); the
associativity family of the pair-of-pants product lives on such spheres. The Newton iteration that
glues a Floer cylinder into the output end works on `W^{1,p}`, `p > 2`, of the metric
`ρ (ds² + dt²)` (`TauCeti.ConformalSobolev.W1p`), and its linear input is a right inverse of the
linearized operator along the pre-glued map on `W^{1,p}`, bounded independently of the neck length.
This file is the `W^{1,p}` counterpart, for `2 ≤ p < ∞`, of the gluing estimate on `W^{1,2}` at the
output end (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing` for
the end `none`).

* **The far-end transfer on `W^{1,p}`.** The `W^{1,p}` jet coefficient of the transfer
  (`TauCeti.ConformalBandChart.areaTransferCoeff`) is that of the `W^{1,2}` transfer times
  `(r √ρ) ^ (2 / p - 1)`, for the conformal factor `r √ρ` read in the chart. The end cutoff at a
  height `T ≥ 1` vanishes to first order below the height `T - 1 ≥ 0`, and beyond the height `0`
  the conformal factor is at least `π ≥ 1`
  (`TauCeti.Floer.pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight`), so for
  `p ≥ 2` the `W^{1,p}` jet coefficient is at most that of the `W^{1,2}` transfer
  (`TauCeti.Floer.norm_areaTransferCoeff_movingEndsOutputBandChart_endCutoff_le`). With the end
  cutoff at the height `3` this gives the far-end transfer from `W^{1,p}` of the cylinder to
  `W^{1,p}_0` of the sphere with moving input ends
  (`TauCeti.Floer.movingEndsOutputFarEndTransferW1p`).
* **Right inverses.** If an operator `D` on the sphere with moving input ends and a cylinder
  operator `D_N` whose ends match at the output end, read through the `W^{1,p}` jet coefficient of
  the transfer, have bounded right inverses on `W^{1,p}`, then so does every operator glued from
  them along a long neck, with a bound independent of the neck length
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndsOutputGluing_w1p`).
  This is the gluing estimate for an `Lᵖ` scale,
  `TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
  for the area scale of `ρ` along `φ'_∞` and the far-end transfer on `W^{1,p}`.
* **Every end.** The same holds at every end `e` of a sphere with moving input ends with nonzero
  scales `a i`, charted by `TauCeti.Floer.movingEndChart c a e`, under the separation hypotheses of
  `TauCeti.Floer.exists_forall_norm_transferCoeff_movingEndFarCutoff_le`. Beyond the height `0` of
  every end the conformal factor `r √ρ` is at least `1`
  (`TauCeti.Floer.one_le_movingEndBandChart_scale_mul_sqrt`), and below the height `2` the cutoff
  of the end vanishes to first order, so for `p ≥ 2` the `W^{1,p}` jet coefficient of the transfer
  with that cutoff is at most that of the `W^{1,2}` transfer
  (`TauCeti.Floer.norm_areaTransferCoeff_movingEndFarCutoff_le`). This gives the far-end transfer
  `TauCeti.Floer.movingEndFarTransferW1p`, the counterpart of `TauCeti.Floer.movingEndFarTransfer`,
  and the gluing estimate
  `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p`, the
  `W^{1,p}` counterpart of
  `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`.

## Main definitions

* `TauCeti.Floer.movingEndsOutputFarEndTransferW1p`: the transfer along the output end with the end
  cutoff at the height `3`, from `W^{1,p}` of the cylinder to `W^{1,p}_0` of the sphere with
  moving input ends.
* `TauCeti.Floer.movingEndFarTransferW1p`: the transfer along the band chart of an end `e` with the
  cutoff of the end at the height `3`, from `W^{1,p}` of the cylinder to `W^{1,p}_0` of the sphere
  minus the centers.

## Main results

* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndsOutputGluing_w1p`:
  operators glued from an operator on the sphere with moving input ends and a cylinder operator at
  the output end have right inverses on `W^{1,p}` bounded independently of the neck length.
* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p`: the same
  at every end `e` of a sphere with moving input ends, through its band chart.
* `TauCeti.Floer.exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart`: far out on an
  end, the `Lᵖ(ρ ds dt)` norm of an orthonormal jet is bounded by the `Lᵖ` norm on the strip of
  the jet read in the end chart.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on uniformly bounded right inverses of glued Cauchy–Riemann operators on `W^{1,p}`.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology

namespace TauCeti.Floer

open StripSobolev

variable {ι : Type*} [Fintype ι] {c : ι → ℂ}

/-! ### The far-end transfer on `W^{1,p}` -/

section FarEndTransferW1p

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞}

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer along the output end of a sphere
with moving input ends, with the end cutoff at a height `T ≥ 1`, is at most the jet coefficient of
the `W^{1,2}` transfer: below the height `T - 1` both vanish, and beyond the height `0` the
conformal factor of the cylindrical metric read in the chart is at least `π ≥ 1`. -/
theorem norm_areaTransferCoeff_movingEndsOutputBandChart_endCutoff_le (hp : 2 ≤ p) {T : ℝ}
    (hT : 1 ≤ T) (ζ : ℝ × ℝ) :
    ‖(movingEndsOutputBandChart c).areaTransferCoeff (V := V) p (movingEndsWeight c)
        (endCutoff inf T) ζ‖ ≤
      ‖(movingEndsOutputBandChart c).transferCoeff (V := V) (movingEndsWeight c)
        (endCutoff inf T) ζ‖ := by
  rcases le_or_gt ζ.1 (T - 1) with hζ | hζ
  · -- Below the height `T - 1` the cutoff vanishes to first order, and so does the transfer.
    have h0 := (movingEndsOutputBandChart c).transferCoeff_eq_zero_of_eq_zero (V := V)
      (ρ := movingEndsWeight c)
      (by rw [movingEndsOutputBandChart_chart]; exact endCutoff_positiveEndChart_eq_zero inf hζ)
      (by
        rw [movingEndsOutputBandChart_chart]
        exact fderiv_endCutoff_positiveEndChart_eq_zero inf (Or.inl hζ))
    rw [ConformalBandChart.areaTransferCoeff_def, h0, smul_zero]
  · simpa using (movingEndsOutputBandChart c).norm_areaTransferCoeff_le_mul_norm_transferCoeff
      hp (endCutoff inf T) one_pos ((by linarith [Real.two_le_pi] : (1 : ℝ) ≤ π).trans
        (pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight (by linarith)))

/-- For `p ≥ 2`, if every center satisfies `|c i| ≤ 2 exp (2π)`, the `W^{1,p}` jet coefficient of
the transfer along the output end of a sphere with moving input ends, with the end cutoff at a
height `T ≥ 3`, is essentially bounded. -/
theorem memLp_areaTransferCoeff_movingEndsOutputBandChart_endCutoff (hp : 2 ≤ p)
    (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) {T : ℝ} (hT : 3 ≤ T) :
    MemLp ((movingEndsOutputBandChart c).areaTransferCoeff (V := V) p (movingEndsWeight c)
      (endCutoff inf T)) ∞ stripMeasure := by
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_movingEndsOutputBandChart_endCutoff_le (V := V) hc
  exact memLp_top_of_bound ((movingEndsOutputBandChart c).aestronglyMeasurable_areaTransferCoeff
      (isWeight_movingEndsWeight c)
      (memLp_transferCoeff_movingEndsOutputBandChart_endCutoff hc hT).aestronglyMeasurable) τ
    (ae_of_all _ fun ζ ↦ (norm_areaTransferCoeff_movingEndsOutputBandChart_endCutoff_le hp
      (by linarith) ζ).trans (hτ T hT ζ))

/-- Beyond the height `T + 1` of the output end, the `W^{1,p}` jet coefficient of the transfer
with the end cutoff at the height `T` is that of the cutoff `1`, for every weight. -/
theorem areaTransferCoeff_movingEndsOutputBandChart_endCutoff_of_add_one_le
    (ρ : ℝ × ℝ → ℝ) {T : ℝ} {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) :
    (movingEndsOutputBandChart c).areaTransferCoeff (V := V) p ρ (endCutoff inf T) ζ =
      (movingEndsOutputBandChart c).areaTransferCoeff p ρ (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_movingEndsOutputBandChart_endCutoff_of_add_one_le ρ hζ]

variable [Fact (1 ≤ p)]

/-- **The far-end transfer at the output end of a sphere with moving input ends, on `W^{1,p}`.**
For `2 ≤ p < ∞`, if every center satisfies `|c i| ≤ 2 exp (2π)`, the `W^{1,p}` transfer along the
output end with the end cutoff at the height `3`, which vanishes below the height `2` and is `1`
beyond the height `4`, as a bounded operator from `W^{1,p}` of the cylinder to `W^{1,p}_0` of the
sphere with moving input ends for its cylindrical weight
(`TauCeti.ConformalBandChart.transferW1p`). -/
def movingEndsOutputFarEndTransferW1p (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) (hp : 2 ≤ p)
    (hpt : p ≠ ∞) :
    CylinderSobolev.W1p V p →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p :=
  (movingEndsOutputBandChart c).transferW1p (isWeight_movingEndsWeight c) hpt
    (fun _ hF hFp _ hz ↦ by
      rw [movingEndsOutputBandChart_bandCoord]
      exact contDiffAt_comp_endBandCoord inf hF hFp
        (by rw [endCenter_inf]; exact ne_movingEndsOutputBandChart_center_iff.1 hz))
    (contDiff_endCutoff inf 3)
    (fun _ hz hzc ↦ forall_ne_of_mem_tsupport_endCutoff_inf hc le_rfl hz
      (ne_movingEndsOutputBandChart_center_iff.1 hzc))
    (memLp_areaTransferCoeff_movingEndsOutputBandChart_endCutoff hp hc le_rfl)

/-- As an `Lᵖ` jet, the far-end transfer at the output end of a sphere with moving input ends on
`W^{1,p}` is the `W^{1,p}` transfer along the output end with the end cutoff at the height `3`. -/
@[simp]
theorem coe_movingEndsOutputFarEndTransferW1p (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) (hp : 2 ≤ p)
    (hpt : p ≠ ∞) (x : CylinderSobolev.W1p V p) :
    (movingEndsOutputFarEndTransferW1p hc hp hpt x : Lp (V × V × V) p
        (ConformalSobolev.areaMeasure {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c))) =
      (movingEndsOutputBandChart c).areaTransfer (isWeight_movingEndsWeight c) hpt
        (endCutoff inf 3) (x : Lp (V × V × V) p stripMeasure) :=
  ConformalBandChart.coe_transferW1p _ _ _ _ _ _ _ x

end FarEndTransferW1p

/-! ### Gluing at the output end on `W^{1,p}` -/

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]

/-- **Gluing a cylinder operator into the output end of an operator on a sphere with moving input
ends, on `W^{1,p}`.** Let `2 ≤ p < ∞` and let every center satisfy `|c i| ≤ 2 exp (2π)`. Let `D` be
a first-order operator on the sphere minus the centers `c i`, realized from `W^{1,p}_0` to `Lᵖ`
with values in `W` of the cylindrical metric of `ρ = TauCeti.Floer.movingEndsWeight c` through a
coefficient field `M` on orthonormal jets, essentially bounded for the area measure, as for
`TauCeti.SymplecticForm.floerConformalW1pOperator`, and let `D_N` be a first-order operator on the
cylinder `ℝ × S¹`, realized from `W^{1,p}(ℝ × S¹, V)` to `Lᵖ` through an essentially bounded
coefficient field `N`. Suppose that their ends match at the output end: read along the positive end
chart `φ'_∞` with the `W^{1,p}` jet coefficient of the transfer with the cutoff `1`, the coefficient
field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as `s → -∞`,
uniformly in `t`. Suppose that `D` and `D_N` have bounded linear right inverses `Q₁` and `Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the sphere minus the centers whose coefficient field `M'` is bounded by
`B`, is within `δ` of `M` where the height `s` of the output end is below `R`, and, read along
`φ'_∞`, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has a
bounded linear right inverse `Lᵖ → W^{1,p}_0` of norm at most `C`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_movingEndsOutputGluing_w1p
    (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 ≤ p) (hpt : p ≠ ∞)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (ConformalSobolev.areaMeasure
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)))
    {N : ℝ × ℝ → V × V × V →L[ℝ] W} (hN : MemLp N ∞ stripMeasure)
    {G : ℝ → V × V × V →L[ℝ] W}
    (hMG : TendstoUniformlyOn (fun s t ↦ (M (positiveEndChart inf (s, t))).comp
      ((movingEndsOutputBandChart c).areaTransferCoeff p (movingEndsWeight c) (fun _ ↦ 1)
        (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry N) G atBot (Icc 0 1))
    {Q₁ : Lp W p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →L[ℝ]
      ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p}
    (hQ₁ : ((jetOperator p (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) M).comp
      (ConformalSobolev.W1p V {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i}
        (movingEndsWeight c) p).subtypeL).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp W p stripMeasure →L[ℝ] CylinderSobolev.W1p V p}
    (hQ₂ : ((jetOperator p stripMeasure N).comp (CylinderSobolev.W1p V p).subtypeL).comp Q₂ =
      ContinuousLinearMap.id ℝ _)
    (B : ℝ) :
    ∃ δ > 0, ∃ R₀ C : ℝ, ∀ R ≥ R₀, ∀ M' : ℝ × ℝ → V × V × V →L[ℝ] W,
      MemLp M' ∞ (ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)),
        ‖M' z‖ ≤ B) →
      (∀ᵐ z ∂(ConformalSobolev.areaMeasure
        {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c)),
        (positiveEndCoord inf z).1 < R → ‖M' z - M z‖ ≤ δ) →
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(M' (positiveEndChart inf ζ)).comp
            ((movingEndsOutputBandChart c).areaTransferCoeff p (movingEndsWeight c) (fun _ ↦ 1)
              ζ) -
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
  obtain ⟨τ, -, hτ⟩ :=
    exists_forall_norm_transferCoeff_movingEndsOutputBandChart_endCutoff_le (V := V) hc
  have ha := (movingEndsOutputBandChart c).isLpScale_areaScale (isWeight_movingEndsWeight c)
    (zero_lt_one.trans_le Fact.out).ne' hpt
  simpa only [movingEndsOutputBandChart_chart, movingEndsOutputBandChart_bandCoord,
    endBandCoord_apply] using
    ha.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (Tr := movingEndsOutputFarEndTransferW1p hc hp hpt)
    (fun x ↦ by rw [coe_movingEndsOutputFarEndTransferW1p, ConformalBandChart.areaTransfer_apply,
      ConformalBandChart.areaLpEquiv_def])
    (memLp_areaTransferCoeff_movingEndsOutputBandChart_endCutoff hp hc le_rfl)
    (fun ζ ↦ (norm_areaTransferCoeff_movingEndsOutputBandChart_endCutoff_le hp (by norm_num)
      ζ).trans (hτ 3 le_rfl ζ))
    (fun _ hζ ↦ areaTransferCoeff_movingEndsOutputBandChart_endCutoff_of_add_one_le _ hζ) hM hN
    (by simpa only [movingEndsOutputBandChart_chart] using hMG) hNG hQ₁ hQ₂ B

/-! ### The far-end transfer on `W^{1,p}` at every end -/

section EveryEnd

variable {a : ι → ℂ} {p : ℝ≥0∞}

omit [Fintype ι] in
/-- Beyond the height `4` of an end, the `W^{1,p}` jet coefficient of the transfer along its band
chart with its cutoff is that of the cutoff `1`, for every weight `ρ`. -/
theorem areaTransferCoeff_movingEndFarCutoff_of_four_le [Finite ι] {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) (ρ : ℝ × ℝ → ℝ) {ζ : ℝ × ℝ} (hζ : 4 ≤ ζ.1) :
    (movingEndBandChart c a e ha).areaTransferCoeff (V := V) p ρ (movingEndFarCutoff c a e) ζ =
      (movingEndBandChart c a e ha).areaTransferCoeff p ρ (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.areaTransferCoeff_def, ConformalBandChart.areaTransferCoeff_def,
    transferCoeff_movingEndFarCutoff_of_four_le ha ρ hζ]

/-- For `p ≥ 2`, the `W^{1,p}` jet coefficient of the transfer along the band chart of an end of a
sphere with moving input ends, with the cutoff of the end at the height `3`, is at most the jet
coefficient of the transfer: where the cutoff does not vanish to first order, the conformal factor
of the cylindrical metric read in the chart is at least `1`. -/
theorem norm_areaTransferCoeff_movingEndFarCutoff_le {e : Option ι}
    (ha : ∀ i, e = some i → a i ≠ 0) (hp : 2 ≤ p) (ζ : ℝ × ℝ) :
    ‖(movingEndBandChart c a e ha).areaTransferCoeff (V := V) p (movingEndsWeight c)
        (movingEndFarCutoff c a e) ζ‖ ≤
      ‖(movingEndBandChart c a e ha).transferCoeff (V := V) (movingEndsWeight c)
        (movingEndFarCutoff c a e) ζ‖ := by
  rcases lt_or_ge 0 ζ.1 with hζ | hζ
  · have h := (movingEndBandChart c a e ha).norm_areaTransferCoeff_le_mul_norm_transferCoeff
      (V := V) (ρ := movingEndsWeight c) hp (movingEndFarCutoff c a e) one_pos
      (by simpa only [movingEndBandChart_chart] using
        one_le_movingEndBandChart_scale_mul_sqrt e ha hζ)
    rwa [Real.one_rpow, one_mul] at h
  · -- Below the height `0` the cutoff and its derivative vanish, and so does the coefficient.
    rw [ConformalBandChart.areaTransferCoeff_def,
      transferCoeff_movingEndFarCutoff_of_le_two ha _ (by linarith), smul_zero]

/-- Under the hypotheses of `TauCeti.Floer.exists_forall_norm_transferCoeff_movingEndFarCutoff_le`,
for `p ≥ 2` the `W^{1,p}` jet coefficient of the transfer along the band chart of an end with the
cutoff of the end is essentially bounded. -/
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
    (.of_forall fun ζ ↦ (norm_areaTransferCoeff_movingEndFarCutoff_le _ hp ζ).trans (hτ ζ))

variable [Fact (1 ≤ p)]

/-- **The far-end transfer on `W^{1,p}` of an end of a sphere with moving input ends.** Under the
hypotheses of `TauCeti.Floer.exists_forall_norm_transferCoeff_movingEndFarCutoff_le` and for
`2 ≤ p < ∞`, the `W^{1,p}` transfer along the band chart of the end `e` for the cylindrical weight
of the sphere, with the cutoff of the end at the height `3`, which vanishes below the height `2`
and is `1` beyond the height `4`, as a bounded operator from `W^{1,p}` of the cylinder to
`W^{1,p}_0` of the sphere minus the centers. It is the counterpart on `W^{1,p}` of
`TauCeti.Floer.movingEndFarTransfer`. -/
def movingEndFarTransferW1p (ha : ∀ i, a i ≠ 0)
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

/-- As an `Lᵖ` jet, the far-end transfer on `W^{1,p}` of an end is the `W^{1,p}` transfer along
its band chart with its cutoff. -/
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

/-! ### Gluing a cylinder operator into any end on `W^{1,p}` -/

/-- **Gluing a cylinder operator into an end of an operator on a sphere with moving input ends, on
`W^{1,p}`.** Let the discs `|w - c i| < |a i| / 2` of the input ends be pairwise disjoint and
contained in the disc `|w| ≤ 2 exp (2π)`, and let `2 ≤ p < ∞`. Let `D` be a first-order operator
on the sphere minus the centers `c i`, realized from `W^{1,p}_0` to `Lᵖ` of the metric
`ρ (ds² + dt²)` of the cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`, with values in
`W`, through a coefficient field `M` on orthonormal jets, essentially bounded for the area
measure, as for `TauCeti.SymplecticForm.floerConformalW1pOperator`, and let `D_N` be a first-order
operator on the cylinder `ℝ × S¹`, realized from `W^{1,p}(ℝ × S¹, V)` to `Lᵖ` through an
essentially bounded coefficient field `N`. Suppose that their ends match at the end `e`: read
along its chart with the `W^{1,p}` jet coefficient of the transfer with the cutoff `1`, the
coefficient field of `D` converges to `G(t)` as `s → +∞`, and `N(s, t)` converges to `G(t)` as
`s → -∞`, uniformly in `t`. Suppose that `D` and `D_N` have bounded linear right inverses `Q₁` and
`Q₂`.

Then for every bound `B` there are `δ > 0`, `R₀` and `C` such that for every `R ≥ R₀`, every
first-order operator `D'` on the sphere minus the centers whose coefficient field `M'` is bounded
by `B`, is within `δ` of `M` where the height on the end `e` is below `R`, and, read along the
chart of `e`, is within `δ` of the translate `N(s - 2R, t)` where `s ≥ R`, almost everywhere, has
a bounded linear right inverse `Lᵖ → W^{1,p}_0` of norm at most `C`. This is the `W^{1,p}`
counterpart of `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing`. -/
theorem exists_forall_ge_exists_rightInverse_jetOperator_movingEndGluing_w1p (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) (hp : 2 ≤ p)
    (hpt : p ≠ ∞)
    {M : ℝ × ℝ → V × V × V →L[ℝ] W}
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
    (fun ζ ↦ (norm_areaTransferCoeff_movingEndFarCutoff_le _ hp ζ).trans (hτ ζ))
    (fun _ hζ ↦ areaTransferCoeff_movingEndFarCutoff_of_four_le _ _ hζ) hM hN
    (by rwa [hc]) hNG hQ₁ hQ₂ B
  simpa only [hc, hb] using h

/-- **`Lᵖ` norms on an end, from the strip.** If the discs `|w - c i| < |a i| / 2` of the input
ends, of nonzero scales, are pairwise disjoint and lie in the disc `|w| ≤ 2 exp (2π)`, then for
every end `e` there is `M` such that, far out on `e`, beyond any height `T ≥ 2`, the
`Lᵖ(U, ρ ds dt)` norm of the orthonormal jet of a map `f`, differentiable at the points of the end
beyond the height `T` and with a.e. strongly measurable orthonormal jet, is at most `M` times the
`Lᵖ` norm on the strip of the jet of `f` read in the end chart beyond the same height, for
`1 ≤ p < ∞`. -/
theorem exists_forall_eLpNorm_indicator_orthonormalJet_le_movingEndChart (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) (hp : p ≠ ∞) :
    ∃ M : ℝ, ∀ T : ℝ, 2 ≤ T → ∀ f : ℝ × ℝ → V,
      AEStronglyMeasurable (ConformalSobolev.orthonormalJet (movingEndsWeight c) f)
        (ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)) →
      (∀ ζ : ℝ × ℝ, T < ζ.1 → DifferentiableAt ℝ f (movingEndChart c a e ζ)) →
      eLpNorm ({z | T < movingEndCoord c a e z}.indicator
          (ConformalSobolev.orthonormalJet (movingEndsWeight c) f)) p
          (ConformalSobolev.areaMeasure (movingEndsDomain c) (movingEndsWeight c)) ≤
        ENNReal.ofReal M *
          eLpNorm ({ζ : ℝ × ℝ | T < ζ.1}.indicator (jet (f ∘ movingEndChart c a e))) p
            stripMeasure := by
  obtain ⟨C, hC⟩ := exists_forall_movingEndBandChart_scale_mul_sqrt_le ha hsep hout e
  set Φ := movingEndBandChart c a e fun i _ ↦ ha i
  have hchart : Φ.chart = movingEndChart c a e := movingEndBandChart_chart e _
  refine ⟨max C 1 * (max C 1 + 2), fun T hT f hfm hf ↦ ?_⟩
  rw [← hchart] at hf ⊢
  -- The chart reads the part of the end beyond the height `T` as the part `s > T` of the strip,
  -- where the conformal factor `r √ρ` lies between `1` and `max C 1`.
  refine Φ.eLpNorm_indicator_orthonormalJet_le (isWeight_movingEndsWeight c) hp
    (measurableSet_lt measurable_const (measurable_movingEndCoord c a e)) (fun ζ ↦ ?_)
    (fun ζ hζ ↦ ⟨?_, ?_⟩) hfm hf
  · rw [Set.mem_ofPred_eq, hchart, movingEndCoord_movingEndChart fun i _ ↦ ha i]
  · rw [hchart]
    exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith)
  · rw [hchart]
    exact (hC ζ (by linarith)).trans (le_max_left _ _)

end EveryEnd

end TauCeti.Floer
