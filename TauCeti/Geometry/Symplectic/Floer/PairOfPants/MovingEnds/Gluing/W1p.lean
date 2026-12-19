/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.W1p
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
* **The conformal factor far out.** Writing `w = φ'_∞(ζ)`, the conformal factor is
  `2π √(|w|² ρ(w))`, and `|w|² ρ(w) = ∑ i |w|² / |w - c i|² + |w|² / (1 + |w|²)` tends to
  `|ι| + 1` as `|w| → ∞`. So `r √ρ` tends to `2π √(|ι| + 1)` along the output end
  (`TauCeti.Floer.tendsto_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight`), and far out
  the `W^{1,p}` jet coefficient of the transfer is close to `(2π √(|ι| + 1)) ^ (2 / p - 1)` times
  that of the `W^{1,2}` transfer.
* **Right inverses.** If an operator `D` on the sphere with moving input ends and a cylinder
  operator `D_N` whose ends match at the output end, read through the `W^{1,p}` jet coefficient of
  the transfer, have bounded right inverses on `W^{1,p}`, then so does every operator glued from
  them along a long neck, with a bound independent of the neck length
  (`TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndsOutputGluing_w1p`).
  This is the gluing estimate for an `Lᵖ` scale,
  `TauCeti.ConformalBandChart.IsLpScale.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`,
  for the area scale of `ρ` along `φ'_∞` and the far-end transfer on `W^{1,p}`.

## Main definitions

* `TauCeti.Floer.movingEndsOutputFarEndTransferW1p`: the transfer along the output end with the end
  cutoff at the height `3`, from `W^{1,p}` of the cylinder to `W^{1,p}_0` of the sphere with
  moving input ends.

## Main results

* `TauCeti.Floer.tendsto_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight`: the conformal
  factor of the sphere with moving input ends read along the output end tends to
  `2π √(|ι| + 1)`.
* `TauCeti.Floer.exists_forall_ge_exists_rightInverse_jetOperator_movingEndsOutputGluing_w1p`:
  operators glued from an operator on the sphere with moving input ends and a cylinder operator at
  the output end have right inverses on `W^{1,p}` bounded independently of the neck length.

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

/-! ### The conformal factor far out on the output end -/

/-- Away from `0`, `|w|² ρ(w)` for the cylindrical weight `ρ` of a sphere with moving input ends is
`∑ i |(1 - c i w⁻¹)⁻¹|² + |w|² / (1 + |w|²)`. -/
private theorem norm_sq_mul_movingEndsWeight_eq (c : ι → ℂ) {z : ℝ × ℝ}
    (hz : Complex.equivRealProdCLM.symm z ≠ 0) :
    ‖Complex.equivRealProdCLM.symm z‖ ^ 2 * movingEndsWeight c z =
      (∑ i, ‖(1 - c i * (Complex.equivRealProdCLM.symm z)⁻¹)⁻¹‖ ^ 2) +
        ‖Complex.equivRealProdCLM.symm z‖ ^ 2 / (1 + ‖Complex.equivRealProdCLM.symm z‖ ^ 2) := by
  set w := Complex.equivRealProdCLM.symm z
  rw [movingEndsWeight_apply, mul_add, Finset.mul_sum, div_eq_mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  -- `(1 - c i w⁻¹)⁻¹ = w / (w - c i)`.
  have h : (1 - c i * w⁻¹)⁻¹ = w / (w - c i) := by
    have hw : 1 - c i * w⁻¹ = (w - c i) / w := by field_simp
    rw [hw, inv_div]
  rw [h, norm_div, div_pow, div_eq_mul_inv]

/-- Along the output end, `|w|² ρ(w)` tends to `|ι| + 1` for `w = φ'_∞(ζ)` and the cylindrical
weight `ρ` of a sphere with moving input ends. -/
private theorem tendsto_norm_sq_mul_movingEndsWeight_positiveEndChart (c : ι → ℂ) :
    Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ ^ 2 *
      movingEndsWeight c (positiveEndChart inf ζ)) (comap Prod.fst atTop)
        (𝓝 (Fintype.card ι + 1)) := by
  have hn := tendsto_norm_equivRealProdCLM_symm_positiveEndChart_inf
  have hw : Tendsto (fun ζ ↦ Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))
      (comap Prod.fst atTop) (Bornology.cobounded ℂ) :=
    tendsto_norm_atTop_iff_cobounded.1 hn
  have hinv := tendsto_inv₀_cobounded.comp hw
  -- Each term `|(1 - c i w⁻¹)⁻¹|²` tends to `1`.
  have hsum : Tendsto (fun ζ ↦ ∑ i, ‖(1 - c i *
      (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))⁻¹)⁻¹‖ ^ 2)
      (comap Prod.fst atTop) (𝓝 (Fintype.card ι)) := by
    have h (i : ι) : Tendsto (fun ζ ↦ ‖(1 - c i *
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ))⁻¹)⁻¹‖ ^ 2)
        (comap Prod.fst atTop) (𝓝 1) := by
      have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).sub
        ((tendsto_const_nhds (x := c i)).mul hinv)).inv₀ (by simp)
      simpa using (h1.norm.pow 2)
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ h i
  -- The last term `|w|² / (1 + |w|²) = 1 - 1 / (1 + |w|²)` tends to `1`.
  have hlast : Tendsto (fun ζ ↦ ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ ^ 2 /
      (1 + ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ ^ 2))
      (comap Prod.fst atTop) (𝓝 1) := by
    have hsq := (tendsto_pow_atTop (two_ne_zero)).comp hn
    have h := (tendsto_atTop_add_const_left _ 1 hsq).inv_tendsto_atTop
    have h' := (tendsto_const_nhds (x := (1 : ℝ))).sub h
    rw [sub_zero] at h'
    refine h'.congr fun ζ ↦ ?_
    simp only [Function.comp_apply, Pi.inv_apply]
    field_simp
    ring
  refine (hsum.add hlast).congr' ?_
  filter_upwards [hw.eventually (Bornology.eventually_ne_cobounded 0)] with ζ hζ
  rw [norm_sq_mul_movingEndsWeight_eq c hζ]

/-- **The conformal factor of a sphere with moving input ends at its output end.** Read along the
output end chart `φ'_∞`, the conformal factor `r √ρ` of the cylindrical metric of a sphere with
moving input ends tends to `2π √(|ι| + 1)` as the height `s → ∞`: it is `2π √(|w|² ρ(w))` at
`w = φ'_∞(ζ)`, and `|w|² ρ(w) = ∑ i |w|² / |w - c i|² + |w|² / (1 + |w|²)` tends to `|ι| + 1`. -/
theorem tendsto_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight (c : ι → ℂ) :
    Tendsto (fun ζ ↦ (movingEndsOutputBandChart c).scale ζ *
      √(movingEndsWeight c ((movingEndsOutputBandChart c).chart ζ))) (comap Prod.fst atTop)
        (𝓝 (2 * π * √(Fintype.card ι + 1))) := by
  refine (((tendsto_norm_sq_mul_movingEndsWeight_positiveEndChart c).sqrt).const_mul
    (2 * π)).congr fun ζ ↦ ?_
  rw [movingEndsOutputBandChart_scale, movingEndsOutputBandChart_chart,
    positiveEndChartScale_apply, endCenter_inf, sub_zero, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (norm_nonneg _)]
  ring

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

end TauCeti.Floer
