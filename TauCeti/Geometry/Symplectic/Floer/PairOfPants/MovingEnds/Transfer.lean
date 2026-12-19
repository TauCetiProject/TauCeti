/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Affine
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.OfAeMem
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Analysis.Complex.RealChart.Mul
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Affine
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.EquivRealProd

/-!
# Transfer between the cylinder and the ends of a sphere with moving input ends

A sphere with moving input ends is the plane minus the centers `c i` of its input ends, of scales
`a i`, with an output end at `∞`; the associativity family of the pair-of-pants product lives on
such spheres. Its linearized Floer operators are realized on the Sobolev space `W^{1,2}_0` of the
cylindrical weight `ρ = TauCeti.Floer.movingEndsWeight c`, while the operator of a Floer cylinder
lives on `W^{1,2}(ℝ × S¹)`. Gluing a cylinder to an end splices a right inverse along the sphere
with one along the cylinder, and the splicing moves sections of the cylinder to the sphere by a
far-end transfer along the chart of the end, as in the linear gluing estimate on a domain with a
conformal band chart
(`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing`). This file
supplies these transfers, at the output end and at every input end.

* **The band charts.** The centers are finitely many points
  (`Complex.ae_forall_equivRealProdCLM_symm_ne`), so every conformal band chart of the pair of
  pants is one of the sphere with moving input ends (`TauCeti.ConformalBandChart.ofAeMem`). The
  chart of the output end is the positive end chart `φ'_∞` of the output end of the pair of pants
  (`TauCeti.Floer.movingEndsOutputBandChart`), of conformal scale `r = 2π |φ'_∞(ζ)|`; for
  `s ≥ 0`, `r √ρ ≥ 1` (`TauCeti.Floer.one_le_positiveEndBandChart_scale_mul_sqrt_movingEndsWeight`).
  The chart `ψ_i` of the input end `i` is the input end chart `φ₀` of the pair of pants at `0`
  moved by `w ↦ c i + a i w` (`TauCeti.ConformalBandChart.affine`,
  `TauCeti.Floer.movingEndsInputBandChart`), of conformal scale `2π |ψ_i(ζ) - c i|`
  (`TauCeti.Floer.movingEndsInputBandChart_scale_eq`).
* **The conformal factor of the output end.** Beyond the height `0` the output end chart lies
  in the region `|w| ≥ 2`. There the conformal factor `r √ρ` of the cylindrical metric read in
  it is at least `π`
  (`TauCeti.Floer.pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight`), and if every
  center lies in the disc `|w| ≤ 3 / 2`, the chart misses the centers and the factor
  is at most `2π √(16 |ι| + 1)` (`TauCeti.Floer.movingEndsOutputBandChart_chart_mem`,
  `TauCeti.Floer.movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight_le`). These are the
  bounds under which the estimates at a moved end of a domain with a band chart apply to the
  output end.
  Far out, writing `w = φ'_∞(ζ)`, the factor is `2π √(|w|² ρ(w))`, and
  `|w|² ρ(w) = ∑ i |w|² / |w - c i|² + |w|² / (1 + |w|²)` tends to `|ι| + 1`, so the factor tends
  to `2π √(|ι| + 1)`
  (`TauCeti.Floer.tendsto_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight`).
* **The cutoffs.** At the output end the cutoff is the end cutoff `endCutoff ∞ T` of the pair of
  pants; at the input end `i` it is the end cutoff `endCutoff 0 T` read at `(w - c i) / a i`
  (`TauCeti.Floer.movingEndsInputCutoff`). Each vanishes below the height `T - 1` of its end. If
  every center satisfies `|c i| ≤ 2 exp (2π)`, then beyond the height `2` of the output end
  `|z| ≥ 2 |c i|` for every center, so for `T ≥ 3` the output cutoff vanishes near every center
  (`TauCeti.Floer.forall_ne_of_mem_tsupport_endCutoff_inf`). Beyond the height `0` of the input end
  `i`, `|z - c i| < |a i| / 2`, so if these discs are pairwise disjoint, for `T ≥ 1` the input
  cutoff vanishes near every other center
  (`TauCeti.Floer.forall_ne_of_mem_tsupport_movingEndsInputCutoff`).
* **The jet coefficients.** On the support of the output cutoff `ρ |z|² ≤ 4 |ι| + 1`, and on the
  support of the cutoff of the input end `i`, `ρ |z - c i|² ≤ ∑ j (|a i| / |a j|)² + |a i|² / 4`
  (`TauCeti.Floer.movingEndsWeight_mul_norm_sq_le`,
  `TauCeti.Floer.movingEndsWeight_mul_norm_sub_sq_le`), so the weighted cutoffs are bounded
  (`TauCeti.norm_sub_mul_sqrt_mul_le`, which holds for every weight). With the bounds on
  `|β|` and on the distance to the center times `‖dβ‖` of the end cutoffs of the pair of pants
  (`TauCeti.Floer.exists_endCutoff_bound`), which do not involve the weight and which the affine
  change of variables preserves up to a constant
  (`exists_forall_movingEndsInputBandChart_scale_mul_norm_fderiv_movingEndsInputCutoff_le`),
  the jet coefficients of the transfers are bounded uniformly in the height
  (`TauCeti.Floer.exists_forall_norm_transferCoeff_movingEndsOutputBandChart_endCutoff_le`,
  `exists_forall_norm_transferCoeff_movingEndsInputBandChart_movingEndsInputCutoff_le`),
  and beyond the height `T + 1` they are that of the cutoff `1`
  (`TauCeti.Floer.transferCoeff_movingEndsOutputBandChart_endCutoff_of_add_one_le`,
  `TauCeti.Floer.transferCoeff_movingEndsInputBandChart_movingEndsInputCutoff_of_add_one_le`).
* **The far-end transfers.** The transfers with the cutoffs at the height `3` of the output end and
  `1` of an input end are bounded operators from `W^{1,2}(ℝ × S¹, V)` to `W^{1,2}_0` of the sphere
  with moving input ends (`TauCeti.Floer.movingEndsOutputFarEndTransfer`,
  `TauCeti.Floer.movingEndsInputFarEndTransfer`), by `TauCeti.ConformalBandChart.transferH1`.
* **The conformal factor of the input ends.** The chart of the input end `i` is the positive end
  chart `φ'_0` moved by `w ↦ c i + a i w`
  (`TauCeti.Floer.movingEndsInputBandChart_chart_eq_comp`), and beyond the height `0` it avoids
  every center when the input discs are disjoint
  (`TauCeti.Floer.equivRealProdCLM_symm_movingEndsInputBandChart_chart_ne`). Read in it, the
  conformal factor `r √ρ` of the cylindrical metric is at least `2π`
  (`TauCeti.Floer.two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight`) and,
  beyond the height `0`, at most `2π √(∑ j (|a i| / |a j|)² + |a i|² / 4)`
  (`TauCeti.Floer.movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le`). These are the
  bounds under which the estimates at a moved end of a domain with a band chart apply to the input
  ends.

These are the hypotheses on the far-end transfer of the linear gluing estimate at an end. The
configurations of the associativity path satisfy the hypotheses on the centers and scales
(`TauCeti.Floer.associativityScale_ne_zero_and_pairwise_add_le_norm_sub_and_norm_add_le`). The
coefficient fields of the linearized operators along a sphere with moving input ends pre-glued at
an end, and the right inverses of these operators bounded independently of the gluing parameter,
are not treated here.

## Main definitions

* `TauCeti.Floer.movingEndsOutputBandChart`, `TauCeti.Floer.movingEndsInputBandChart`: the charts
  of the output end and of an input end as conformal band charts of the sphere with moving input
  ends.
* `TauCeti.Floer.movingEndsInputCutoff`: the cutoff of an input end at a height.
* `TauCeti.Floer.movingEndsOutputFarEndTransfer`, `TauCeti.Floer.movingEndsInputFarEndTransfer`: the
  far-end transfers at the output end and at an input end, as bounded operators between the
  `W^{1,2}` spaces.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends, and
  Chapter 10, on gluing.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

noncomputable section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal Topology
open TauCeti.Complex (realChart realChart_apply)

namespace TauCeti.Floer

variable {ι : Type*} [Fintype ι] {c : ι → ℂ}

/-! ### The output end as a band chart -/

/-- **The output end as a conformal band chart of a sphere with moving input ends.** The positive
end chart `φ'_∞` of the output end of the pair of pants, the chart of the output end of every
sphere with moving input ends, with its conformal scale, band coordinates and center `0`. -/
def movingEndsOutputBandChart (c : ι → ℂ) :
    ConformalBandChart {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} :=
  (positiveEndBandChart inf).ofAeMem (Complex.ae_forall_equivRealProdCLM_symm_ne c)

@[simp]
theorem movingEndsOutputBandChart_chart (c : ι → ℂ) :
    (movingEndsOutputBandChart c).chart = positiveEndChart inf := by
  rw [movingEndsOutputBandChart, ConformalBandChart.ofAeMem_chart, positiveEndBandChart_chart]

@[simp]
theorem movingEndsOutputBandChart_scale (c : ι → ℂ) :
    (movingEndsOutputBandChart c).scale = positiveEndChartScale inf := by
  rw [movingEndsOutputBandChart, ConformalBandChart.ofAeMem_scale, positiveEndBandChart_scale]

@[simp]
theorem movingEndsOutputBandChart_bandCoord (c : ι → ℂ) :
    (movingEndsOutputBandChart c).bandCoord = endBandCoord inf := by
  rw [movingEndsOutputBandChart, ConformalBandChart.ofAeMem_bandCoord,
    positiveEndBandChart_bandCoord]

@[simp]
theorem movingEndsOutputBandChart_center (c : ι → ℂ) :
    (movingEndsOutputBandChart c).center = Complex.equivRealProdCLM inf.endCenter := by
  rw [movingEndsOutputBandChart, ConformalBandChart.ofAeMem_center, positiveEndBandChart_center]

/-- A point of the plane is not the center of the band chart of the output end exactly when, read
in `ℂ`, it is not `0`. -/
theorem ne_movingEndsOutputBandChart_center_iff {z : ℝ × ℝ} :
    z ≠ (movingEndsOutputBandChart c).center ↔ Complex.equivRealProdCLM.symm z ≠ 0 := by
  rw [movingEndsOutputBandChart_center, endCenter_inf]
  exact Complex.equivRealProdCLM.symm_apply_eq.not.symm

/-! ### The conformal factor on the output end -/

/-- **The output end misses centers in the disc of radius `3 / 2`.** Beyond the height `0`, the
output end chart `φ'_∞` lies in the region `|w| ≥ 2`, so it lands in the sphere with moving
input ends when every center satisfies `|c i| ≤ 3 / 2`. -/
theorem movingEndsOutputBandChart_chart_mem (hc : ∀ i, ‖c i‖ ≤ 3 / 2) {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    (movingEndsOutputBandChart c).chart ζ ∈
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} := by
  rw [movingEndsOutputBandChart_chart]
  exact fun i ↦ equivRealProdCLM_symm_positiveEndChart_inf_ne_of_norm_lt_two
    (by linarith [hc i]) hζ

/-- **The conformal factor of the output end is at least `π`.** Beyond the height `0` of the output
end, the conformal factor `r √ρ` of the cylindrical metric `ρ (ds² + dt²)` of a sphere with moving
input ends, read in the output end chart, is at least `π`, whatever the centers: there
`|w| ≥ 2`, the conformal scale is `r = 2π |w|`, and `1 / √ρ(w) ≤ 1 + |w| ≤ 2 |w|`. -/
theorem pi_le_movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    π ≤ (movingEndsOutputBandChart c).scale ζ *
      √(movingEndsWeight c ((movingEndsOutputBandChart c).chart ζ)) := by
  rw [movingEndsOutputBandChart_scale, movingEndsOutputBandChart_chart,
    positiveEndChartScale_apply, endCenter_inf, sub_zero]
  have hw := two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ
  have hρ := Real.sqrt_pos.2 (movingEndsWeight_pos c (positiveEndChart inf ζ))
  have h := (inv_le_iff_one_le_mul₀ hρ).1 (inv_sqrt_movingEndsWeight_le c (positiveEndChart inf ζ))
  -- Since `|w| ≥ 1`, `1 ≤ (1 + |w|) √ρ ≤ 2 |w| √ρ`.
  have h2 : 1 ≤ 2 * ‖Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)‖ *
      √(movingEndsWeight c (positiveEndChart inf ζ)) := by nlinarith
  nlinarith [pi_pos]

/-- **The conformal factor of the output end is bounded.** If every center satisfies
`|c i| ≤ 3 / 2`, then beyond the height `0` of the output end the conformal factor `r √ρ` of the
cylindrical metric of the sphere with moving input ends, read in the output end chart, is at most
`2π √(16 |ι| + 1)`: there `|w| ≥ 2`, so `|w| ≤ 4 |w - c i|` for every center and
`ρ(w) |w|² ≤ 16 |ι| + 1`. -/
theorem movingEndsOutputBandChart_scale_mul_sqrt_movingEndsWeight_le (hc : ∀ i, ‖c i‖ ≤ 3 / 2)
    {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (movingEndsOutputBandChart c).scale ζ *
        √(movingEndsWeight c ((movingEndsOutputBandChart c).chart ζ)) ≤
      2 * π * √(16 * Fintype.card ι + 1) := by
  refine ConformalBandChart.scale_mul_sqrt_le_of_mul_sq_le _ (by positivity) ?_
  rw [movingEndsOutputBandChart_scale, movingEndsOutputBandChart_chart,
    positiveEndChartScale_apply, endCenter_inf, sub_zero]
  set w := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) with hw_def
  have hw2 : 2 ≤ ‖w‖ := two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ
  -- Each center is at distance at least `|w| / 4`, so `ρ(w) |w|² ≤ 16 |ι| + 1`.
  have hρ := movingEndsWeight_mul_norm_sq_le_of_norm_le_mul_norm_sub (c := c) (k := 4)
    (z := positiveEndChart inf ζ) fun i ↦ by linarith [hc i, norm_sub_norm_le w (c i)]
  rw [← hw_def] at hρ
  have hK : (2 * π * √(16 * Fintype.card ι + 1)) ^ 2 =
      (2 * π) ^ 2 * (16 * Fintype.card ι + 1) := by rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hK]
  nlinarith [mul_le_mul_of_nonneg_left hρ (sq_nonneg (2 * π))]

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

/-! ### The end cutoffs of the output end -/

omit [Fintype ι] in
/-- **The output end cutoff lives far from the centers.** If every center satisfies
`|c i| ≤ 2 exp (2π)`, then for `T ≥ 3` every point `z ≠ 0` of the support of the end cutoff
`endCutoff ∞ T` satisfies `2 |c i| ≤ |z|` for every center: it lies beyond the height `2` of the
output end, where `|z| > 2 exp (4π) ≥ 4 exp (2π)`. -/
theorem two_mul_norm_le_of_mem_tsupport_endCutoff_inf (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π))
    {T : ℝ} (hT : 3 ≤ T) {z : ℝ × ℝ} (hz : z ∈ tsupport (endCutoff inf T))
    (hz0 : Complex.equivRealProdCLM.symm z ≠ 0) (i : ι) :
    2 * ‖c i‖ ≤ ‖Complex.equivRealProdCLM.symm z‖ := by
  have hs := sub_one_lt_fst_positiveEndCoord_of_mem_tsupport inf hz (by rwa [endCenter_inf])
  have hz' := (lt_fst_positiveEndCoord_inf_iff hz0).1 (show 2 < (positiveEndCoord inf z).1 by
    linarith)
  have he : 2 * exp (2 * π) ≤ exp (2 * π * 2) := by
    have h2 : 2 ≤ exp (2 * π) := by linarith [add_one_le_exp (2 * π), two_le_pi]
    calc 2 * exp (2 * π) ≤ exp (2 * π) * exp (2 * π) := by nlinarith
      _ = exp (2 * π * 2) := by rw [← exp_add]; ring_nf
  linarith [hc i]

omit [Fintype ι] in
/-- **The output end cutoff vanishes near the centers.** If every center satisfies
`|c i| ≤ 2 exp (2π)`, then for `T ≥ 3` every point of the support of the end cutoff
`endCutoff ∞ T` other than `0` is a point of the sphere with moving input ends. -/
theorem forall_ne_of_mem_tsupport_endCutoff_inf (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) {T : ℝ}
    (hT : 3 ≤ T) {z : ℝ × ℝ} (hz : z ∈ tsupport (endCutoff inf T))
    (hz0 : Complex.equivRealProdCLM.symm z ≠ 0) (i : ι) :
    Complex.equivRealProdCLM.symm z ≠ c i := by
  intro h
  have h2 := two_mul_norm_le_of_mem_tsupport_endCutoff_inf hc hT hz hz0 i
  rw [h] at h2 hz0
  exact hz0 (norm_le_zero_iff.1 (by linarith [norm_nonneg (c i)]))

/-- **The weighted output end cutoff is bounded.** If every center satisfies `|c i| ≤ 2 exp (2π)`,
then for `T ≥ 3` the end cutoff `β = endCutoff ∞ T` of the output end satisfies
`|z| √ρ |β| ≤ √(4 |ι| + 1)` everywhere, for the cylindrical weight `ρ` of the sphere with moving
input ends. -/
theorem norm_mul_sqrt_movingEndsWeight_mul_endCutoff_inf_le (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π))
    {T : ℝ} (hT : 3 ≤ T) (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z‖ * (√(movingEndsWeight c z) * |endCutoff inf T z|) ≤
      √(4 * Fintype.card ι + 1) := by
  -- On the support of the cutoff, `ρ |z|² ≤ 4 |ι| + 1`.
  simpa using norm_sub_mul_sqrt_mul_le (ρ := movingEndsWeight c) (p := 0)
    (fun y ↦ by rw [abs_of_nonneg (endCutoff_nonneg inf T y)]; exact endCutoff_le_one inf T y)
    (fun y hy hy0 ↦ by
      simpa using movingEndsWeight_mul_norm_sq_le (c := c)
        (two_mul_norm_le_of_mem_tsupport_endCutoff_inf hc hT (subset_tsupport _ hy) hy0)) z

/-- **The conformal scale of the output end against the weight of a sphere with moving input
ends.** On the part `s ≥ 0` of the output end, the conformal scale `r = 2π |w|` of the positive end
chart `φ'_∞` at the point `w = φ'_∞(ζ)` and the cylindrical weight `ρ` of a sphere with moving
input ends satisfy `r √ρ ≥ 1`: there `|w| ≥ 2` and `ρ(w) ≥ (1 + |w|²)⁻¹`. -/
theorem one_le_positiveEndBandChart_scale_mul_sqrt_movingEndsWeight (c : ι → ℂ) {ζ : ℝ × ℝ}
    (hζ : 0 ≤ ζ.1) :
    1 ≤ (positiveEndBandChart inf).scale ζ *
      √(movingEndsWeight c ((positiveEndBandChart inf).chart ζ)) := by
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart, positiveEndChartScale_apply,
    endCenter_inf, sub_zero]
  have hd := two_le_norm_equivRealProdCLM_symm_positiveEndChart_inf hζ
  have hρ := Real.sqrt_pos.2 (movingEndsWeight_pos c (positiveEndChart inf ζ))
  -- `1 ≤ (1 + |w|) √ρ` since `(√ρ)⁻¹ ≤ 1 + |w|`, and `1 + |w| ≤ 2π |w|` since `|w| ≥ 2`.
  have h := (inv_le_iff_one_le_mul₀ hρ).1 (inv_sqrt_movingEndsWeight_le c (positiveEndChart inf ζ))
  refine h.trans (mul_le_mul_of_nonneg_right ?_ hρ.le)
  nlinarith [two_le_pi]

/-! ### Transfer along the output end -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The jet coefficient of the transfer along the output end of a sphere with moving input ends is
that along the output end of the pair of pants: it does not depend on the domain. -/
@[simp]
theorem transferCoeff_movingEndsOutputBandChart (c : ι → ℂ) (ρ β : ℝ × ℝ → ℝ) :
    (movingEndsOutputBandChart c).transferCoeff (V := V) ρ β =
      (positiveEndBandChart inf).transferCoeff ρ β := by
  rw [movingEndsOutputBandChart, ConformalBandChart.transferCoeff_ofAeMem]

/-- **The jet coefficients of the transfers along the output end are bounded uniformly in the
height.** If every center satisfies `|c i| ≤ 2 exp (2π)`, the jet coefficients of the transfers
along the output end of the sphere with moving input ends, for its cylindrical weight, with the end
cutoffs at the heights `T ≥ 3`, are bounded uniformly in `T`. -/
theorem exists_forall_norm_transferCoeff_movingEndsOutputBandChart_endCutoff_le
    (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T, 3 ≤ T → ∀ ζ,
      ‖(movingEndsOutputBandChart c).transferCoeff (V := V) (movingEndsWeight c)
        (endCutoff inf T) ζ‖ ≤ τ := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound inf
  set B' := max B √(4 * Fintype.card ι + 1)
  refine ⟨2 * π * B' + 2 * π * B' + 2 * B', by positivity, fun T hT ζ ↦ ?_⟩
  rw [transferCoeff_movingEndsOutputBandChart]
  refine norm_transferCoeff_positiveEndBandChart_le_of_bound inf (fun z hz ↦ ?_) ζ
  obtain ⟨h₁, -, h₃⟩ := hB T (by linarith) z hz
  refine ⟨h₁.trans (le_max_left _ _), ?_, h₃.trans (le_max_left _ _)⟩
  rw [endCenter_inf, sub_zero]
  exact (norm_mul_sqrt_movingEndsWeight_mul_endCutoff_inf_le hc hT z).trans (le_max_right _ _)

/-- Beyond the height `T + 1` of the output end, where the end cutoff at the height `T` is `1` to
first order, the transfer with it has the jet coefficient of the transfer with the cutoff `1`, for
every weight. -/
theorem transferCoeff_movingEndsOutputBandChart_endCutoff_of_add_one_le (ρ : ℝ × ℝ → ℝ)
    {T : ℝ} {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) :
    (movingEndsOutputBandChart c).transferCoeff (V := V) ρ (endCutoff inf T) ζ =
      (movingEndsOutputBandChart c).transferCoeff ρ (fun _ ↦ 1) ζ :=
  (movingEndsOutputBandChart c).transferCoeff_eq_of_eq_one
    (by rw [movingEndsOutputBandChart_chart]; exact endCutoff_positiveEndChart_eq_one inf hζ)
    (by
      rw [movingEndsOutputBandChart_chart]
      exact fderiv_endCutoff_positiveEndChart_eq_zero inf (Or.inr hζ))

/-- If every center satisfies `|c i| ≤ 2 exp (2π)`, the jet coefficient of the transfer along the
output end of the sphere with moving input ends, for its cylindrical weight, with the end cutoff at
a height `T ≥ 3`, is essentially bounded. -/
theorem memLp_transferCoeff_movingEndsOutputBandChart_endCutoff
    (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) {T : ℝ} (hT : 3 ≤ T) :
    MemLp ((movingEndsOutputBandChart c).transferCoeff (V := V) (movingEndsWeight c)
      (endCutoff inf T)) ∞ StripSobolev.stripMeasure :=
  memLp_top_of_bound ((movingEndsOutputBandChart c).continuous_transferCoeff
    (contDiff_endCutoff inf T)
    ((movingEndsOutputBandChart c).continuous_sqrt_chart_mul (isWeight_movingEndsWeight c).isOpen
      (isWeight_movingEndsWeight c).continuousOn (contDiff_endCutoff inf T (n := 0)).continuous
      fun _ hz hzc ↦
        forall_ne_of_mem_tsupport_endCutoff_inf hc hT hz
          (ne_movingEndsOutputBandChart_center_iff.1 hzc))).aestronglyMeasurable _
    (ae_of_all _
      ((exists_forall_norm_transferCoeff_movingEndsOutputBandChart_endCutoff_le hc).choose_spec.2
        T hT))

/-- **The far-end transfer at the output end of a sphere with moving input ends.** If every center
satisfies `|c i| ≤ 2 exp (2π)`, the transfer along the output end with the end cutoff at the height
`3`, which vanishes below the height `2` and is `1` beyond the height `4`, is a bounded operator
from `W^{1,2}` of the cylinder to `W^{1,2}_0` of the sphere with moving input ends for its
cylindrical weight (`TauCeti.ConformalBandChart.transfer_mem_H1`). -/
def movingEndsOutputFarEndTransfer (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π)) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i} (movingEndsWeight c) :=
  (movingEndsOutputBandChart c).transferH1
    (fun _ hF hFp _ hz ↦ by
      rw [movingEndsOutputBandChart_bandCoord]
      exact contDiffAt_comp_endBandCoord inf hF hFp
        (by rw [endCenter_inf]; exact ne_movingEndsOutputBandChart_center_iff.1 hz))
    (contDiff_endCutoff inf 3)
    (fun _ hz hzc ↦ forall_ne_of_mem_tsupport_endCutoff_inf hc le_rfl hz
      (ne_movingEndsOutputBandChart_center_iff.1 hzc))
    (memLp_transferCoeff_movingEndsOutputBandChart_endCutoff hc le_rfl)

/-- As an `L²` jet, the far-end transfer at the output end of a sphere with moving input ends is
the transfer along the output end with the end cutoff at the height `3`. -/
@[simp]
theorem coe_movingEndsOutputFarEndTransfer (hc : ∀ i, ‖c i‖ ≤ 2 * exp (2 * π))
    (x : CylinderSobolev.H1 V) :
    (movingEndsOutputFarEndTransfer hc x : Lp (V × V × V) 2 (volume.restrict
      {z : ℝ × ℝ | ∀ i, Complex.equivRealProdCLM.symm z ≠ c i})) =
      (movingEndsOutputBandChart c).transfer (movingEndsWeight c) (endCutoff inf 3)
        (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

end Transfer

/-! ### The input ends as band charts -/

section InputEnd

variable {a : ι → ℂ} {i : ι}

/-- **The input end as a conformal band chart of a sphere with moving input ends.** For a nonzero
scale `a i`, the chart `ψ_i = realChart (z ↦ c i + a i φ₀(z))` of the input end `i`, the input end
chart `φ₀` of the pair of pants at `0` moved by `w ↦ c i + a i w`
(`TauCeti.ConformalBandChart.affine`), with center `c i`. -/
def movingEndsInputBandChart (c a : ι → ℂ) (i : ι) (ha : a i ≠ 0) :
    ConformalBandChart {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} :=
  ((positiveEndBandChart zero).affine (c i) ha).ofAeMem
    (Complex.ae_forall_equivRealProdCLM_symm_ne c)

@[simp]
theorem movingEndsInputBandChart_chart (ha : a i ≠ 0) :
    (movingEndsInputBandChart c a i ha).chart = movingEndChart c a (some i) := by
  funext ζ
  rw [movingEndsInputBandChart, ConformalBandChart.ofAeMem_chart, ConformalBandChart.affine_chart,
    positiveEndBandChart_chart, movingEndChart_some]
  exact realChart_add_mul_positiveEndChart_zero (c i) (a i) ζ

@[simp]
theorem movingEndsInputBandChart_scale (ha : a i ≠ 0) (ζ : ℝ × ℝ) :
    (movingEndsInputBandChart c a i ha).scale ζ = ‖a i‖ * positiveEndChartScale zero ζ := by
  rw [movingEndsInputBandChart, ConformalBandChart.ofAeMem_scale,
    ConformalBandChart.affine_scale, positiveEndBandChart_scale]

@[simp]
theorem movingEndsInputBandChart_bandCoord (ha : a i ≠ 0) (z : ℝ × ℝ) :
    (movingEndsInputBandChart c a i ha).bandCoord z =
      endBandCoord zero (realChart (fun w ↦ (w - c i) / a i) z) := by
  rw [movingEndsInputBandChart, ConformalBandChart.ofAeMem_bandCoord,
    ConformalBandChart.affine_bandCoord, positiveEndBandChart_bandCoord]

@[simp]
theorem movingEndsInputBandChart_center (ha : a i ≠ 0) :
    (movingEndsInputBandChart c a i ha).center = Complex.equivRealProdCLM (c i) := by
  simp [movingEndsInputBandChart, realChart_apply]

/-- A point of the plane is not the center of the band chart of the input end `i` exactly when,
read in `ℂ`, it is not the center `c i`. -/
theorem ne_movingEndsInputBandChart_center_iff (ha : a i ≠ 0) {z : ℝ × ℝ} :
    z ≠ (movingEndsInputBandChart c a i ha).center ↔ Complex.equivRealProdCLM.symm z ≠ c i := by
  rw [movingEndsInputBandChart_center]
  exact Complex.equivRealProdCLM.symm_apply_eq.not.symm

/-- The conformal scale of the chart of the input end `i` at `ζ` is `2π |ψ_i(ζ) - c i|`. -/
theorem movingEndsInputBandChart_scale_eq (ha : a i ≠ 0) (ζ : ℝ × ℝ) :
    (movingEndsInputBandChart c a i ha).scale ζ =
      2 * π * ‖Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) - c i‖ := by
  have ha' : ‖a i‖ ≠ 0 := norm_ne_zero_iff.2 ha
  rw [movingEndsInputBandChart_scale, positiveEndChartScale_apply, endCenter_zero, sub_zero,
    ← realChart_sub_div_movingEndChart_some ha, TauCeti.Complex.equivRealProdCLM_symm_realChart,
    norm_div]
  field_simp

/-- The chart of the input end `i` is the positive end chart `φ'_0` of the pair of pants moved by
the affine map `w ↦ c i + a i w`. -/
theorem movingEndsInputBandChart_chart_eq_comp (ha : a i ≠ 0) :
    (movingEndsInputBandChart c a i ha).chart =
      realChart (fun w ↦ c i + a i * w) ∘ positiveEndChart zero := by
  rw [movingEndsInputBandChart_chart, movingEndChart_some,
    realChart_add_mul_comp_positiveEndChart_zero]

/-- Beyond the height `0` of the input end `i`, its chart avoids every center `c j`, when the discs
`|w - c j| < |a j| / 2` of the input ends are pairwise disjoint. -/
theorem equivRealProdCLM_symm_movingEndsInputBandChart_chart_ne (ha : a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1)
    (j : ι) :
    Complex.equivRealProdCLM.symm ((movingEndsInputBandChart c a i ha).chart ζ) ≠ c j := by
  rw [movingEndsInputBandChart_chart, movingEndChart_some]
  exact equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_ne hsep ha hζ j

/-- **The conformal factor of an input end is at least `2π`.** Read in the chart of the input end
`i`, the conformal factor `r √ρ` of the cylindrical metric `ρ (ds² + dt²)` of a sphere with moving
input ends is at least `2π`, whatever the centers and scales: the conformal scale is
`r = 2π |w - c i|`, and `1 / √ρ(w) ≤ |w - c i|`. -/
theorem two_mul_pi_le_movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight (ha : a i ≠ 0)
    (ζ : ℝ × ℝ) :
    2 * π ≤ (movingEndsInputBandChart c a i ha).scale ζ *
      √(movingEndsWeight c ((movingEndsInputBandChart c a i ha).chart ζ)) := by
  rw [movingEndsInputBandChart_scale_eq, movingEndsInputBandChart_chart]
  set z := movingEndChart c a (some i) ζ with hz_def
  have hd : 0 < ‖Complex.equivRealProdCLM.symm z - c i‖ := by
    have := norm_pos_iff.2 ha
    rw [hz_def, movingEndChart_some,
      norm_equivRealProdCLM_symm_realChart_add_mul_cylindricalEndLift_sub]
    positivity
  have hρ := Real.sqrt_pos.2 (movingEndsWeight_pos c z)
  have h := (inv_le_iff_one_le_mul₀ hρ).1
    (inv_sqrt_movingEndsWeight_le_norm_sub i (sub_ne_zero.1 (norm_pos_iff.1 hd)))
  nlinarith [pi_pos]

/-- Beyond the height `0` of the input end `i`, the conformal factor `r √ρ` of the cylindrical
weight `ρ` read in its chart is at most `2π √(∑ j (|a i| / |a j|)² + |a i|² / 4)`, when the discs
`|w - c j| < |a j| / 2` of the input ends are pairwise disjoint. -/
theorem movingEndsInputBandChart_scale_mul_sqrt_movingEndsWeight_le (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {ζ : ℝ × ℝ} (hζ : 0 ≤ ζ.1) :
    (movingEndsInputBandChart c a i (ha i)).scale ζ *
        √(movingEndsWeight c ((movingEndsInputBandChart c a i (ha i)).chart ζ)) ≤
      2 * π * √((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4) := by
  refine (movingEndsInputBandChart c a i (ha i)).scale_mul_sqrt_le_of_mul_sq_le (by positivity) ?_
  have hzc : Complex.equivRealProdCLM.symm (movingEndChart c a (some i) ζ) ≠ c i :=
    (ne_movingEndsInputBandChart_center_iff (ha i)).1 (by
      rw [← movingEndsInputBandChart_chart (ha i)]
      exact (movingEndsInputBandChart c a i (ha i)).chart_ne_center ζ)
  have h := movingEndsWeight_mul_norm_sub_sq_le ha hsep hzc
    (norm_equivRealProdCLM_symm_movingEndChart_some_sub_le hζ)
  have hK : (2 * π * √((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4)) ^ 2 =
      (2 * π) ^ 2 * ((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  rw [hK, movingEndsInputBandChart_chart, movingEndsInputBandChart_scale_eq]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg (2 * π))]

/-! ### The end cutoffs of the input ends -/

/-- The cutoff of the input end `i` at the height `T`: the end cutoff `endCutoff 0 T` of the input
end of the pair of pants at `0`, read at `(w - c i) / a i`. It vanishes below the height `T - 1`
and is one beyond the height `T + 1` of the input end `i`. -/
def movingEndsInputCutoff (c a : ι → ℂ) (i : ι) (T : ℝ) (z : ℝ × ℝ) : ℝ :=
  endCutoff zero T (realChart (fun w ↦ (w - c i) / a i) z)

omit [Fintype ι] in
/-- The cutoff of the input end `i` is the end cutoff of the input end of the pair of pants at `0`
after `w ↦ (w - c i) / a i`. -/
theorem movingEndsInputCutoff_eq_comp (c a : ι → ℂ) (i : ι) (T : ℝ) :
    movingEndsInputCutoff c a i T = endCutoff zero T ∘ realChart (fun w ↦ (w - c i) / a i) :=
  (rfl)

omit [Fintype ι] in
/-- The cutoff of the input end `i` at `z` is the end cutoff at `0` at `(z - c i) / a i`. -/
theorem movingEndsInputCutoff_apply (c a : ι → ℂ) (i : ι) (T : ℝ) (z : ℝ × ℝ) :
    movingEndsInputCutoff c a i T z = endCutoff zero T (realChart (fun w ↦ (w - c i) / a i) z) :=
  (rfl)

omit [Fintype ι] in
/-- The cutoffs of the input ends are smooth. -/
theorem contDiff_movingEndsInputCutoff (c a : ι → ℂ) (i : ι) (T : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (movingEndsInputCutoff c a i T) := by
  rw [movingEndsInputCutoff_eq_comp]
  exact (contDiff_endCutoff zero T).comp (TauCeti.Complex.contDiff_realChart (by fun_prop))

omit [Fintype ι] in
/-- The cutoffs of the input ends are nonnegative. -/
theorem movingEndsInputCutoff_nonneg (c a : ι → ℂ) (i : ι) (T : ℝ) (z : ℝ × ℝ) :
    0 ≤ movingEndsInputCutoff c a i T z := by
  rw [movingEndsInputCutoff_apply]
  exact endCutoff_nonneg zero T _

omit [Fintype ι] in
/-- The cutoffs of the input ends are at most `1`. -/
theorem movingEndsInputCutoff_le_one (c a : ι → ℂ) (i : ι) (T : ℝ) (z : ℝ × ℝ) :
    movingEndsInputCutoff c a i T z ≤ 1 := by
  rw [movingEndsInputCutoff_apply]
  exact endCutoff_le_one zero T _

omit [Fintype ι] in
/-- The cutoffs of the input ends have absolute value at most `1`. -/
theorem abs_movingEndsInputCutoff_le_one (c a : ι → ℂ) (i : ι) (T : ℝ) (z : ℝ × ℝ) :
    |movingEndsInputCutoff c a i T z| ≤ 1 := by
  rw [abs_of_nonneg (movingEndsInputCutoff_nonneg c a i T z)]
  exact movingEndsInputCutoff_le_one c a i T z

omit [Fintype ι] in
/-- Read in the chart of the input end `i`, the cutoff of the input end is the end cutoff of the
pair of pants read in its input end chart at `0`. -/
theorem movingEndsInputCutoff_movingEndChart (ha : a i ≠ 0) (T : ℝ) (ζ : ℝ × ℝ) :
    movingEndsInputCutoff c a i T (movingEndChart c a (some i) ζ) =
      endCutoff zero T (positiveEndChart zero ζ) := by
  rw [movingEndsInputCutoff_apply, realChart_sub_div_movingEndChart_some ha]

omit [Fintype ι] in
/-- Read in the chart of the input end `i`, the derivative of the cutoff of the input end is that
of the end cutoff of the pair of pants at the corresponding point, after the derivative of
`w ↦ (w - c i) / a i`. -/
theorem fderiv_movingEndsInputCutoff_movingEndChart (ha : a i ≠ 0) (T : ℝ) (ζ : ℝ × ℝ) :
    fderiv ℝ (movingEndsInputCutoff c a i T) (movingEndChart c a (some i) ζ) =
      (fderiv ℝ (endCutoff zero T) (positiveEndChart zero ζ)).comp
        (fderiv ℝ (realChart fun w ↦ (w - c i) / a i) (movingEndChart c a (some i) ζ)) := by
  rw [movingEndsInputCutoff_eq_comp,
    fderiv_comp _ ((contDiff_endCutoff zero T (n := 1)).differentiable one_ne_zero _)
      ((TauCeti.Complex.contDiff_realChart (n := 1) (by fun_prop)).differentiable one_ne_zero _),
    realChart_sub_div_movingEndChart_some ha]

omit [Fintype ι] in
/-- **The input end cutoffs live in the discs of the input ends.** For `T ≥ 1`, every point
`z ≠ c i` of the support of the cutoff of the input end `i` lies in the open disc
`|z - c i| < |a i| / 2`. -/
theorem norm_sub_lt_of_mem_tsupport_movingEndsInputCutoff (ha : a i ≠ 0) {T : ℝ} (hT : 1 ≤ T)
    {z : ℝ × ℝ} (hz : z ∈ tsupport (movingEndsInputCutoff c a i T))
    (hzc : Complex.equivRealProdCLM.symm z ≠ c i) :
    ‖Complex.equivRealProdCLM.symm z - c i‖ < ‖a i‖ / 2 := by
  rw [movingEndsInputCutoff_eq_comp] at hz
  have hz' := tsupport_comp_subset_preimage (endCutoff zero T)
    (TauCeti.Complex.contDiff_realChart (n := 0) (f := fun w ↦ (w - c i) / a i)
      (by fun_prop)).continuous hz
  have hne : Complex.equivRealProdCLM.symm (realChart (fun w ↦ (w - c i) / a i) z) ≠
      zero.endCenter := by
    rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, endCenter_zero]
    exact div_ne_zero (sub_ne_zero.2 hzc) ha
  have hs := sub_one_lt_fst_positiveEndCoord_of_mem_tsupport zero hz' hne
  rw [← movingEndCoord_some_eq_fst_positiveEndCoord] at hs
  have h := (movingEndCoord_some_le_iff (a := a) ha hzc (r := 0)).not.1 (by linarith)
  rw [mul_zero, neg_zero, exp_zero, mul_one, not_le] at h
  exact h

omit [Fintype ι] in
/-- **The input end cutoffs vanish near the other centers.** If the discs `|w - c j| < |a j| / 2`
are pairwise disjoint, then for `T ≥ 1` every point of the support of the cutoff of the input end
`i` other than `c i` is a point of the sphere with moving input ends. -/
theorem forall_ne_of_mem_tsupport_movingEndsInputCutoff (ha : a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {T : ℝ} (hT : 1 ≤ T)
    {z : ℝ × ℝ} (hz : z ∈ tsupport (movingEndsInputCutoff c a i T))
    (hzc : Complex.equivRealProdCLM.symm z ≠ c i) (j : ι) :
    Complex.equivRealProdCLM.symm z ≠ c j := by
  rcases eq_or_ne j i with rfl | hji
  · exact hzc
  intro h
  have hlt := norm_sub_lt_of_mem_tsupport_movingEndsInputCutoff ha hT hz hzc
  rw [h] at hlt
  linarith [hsep hji.symm, norm_nonneg (a j), norm_sub_rev (c j) (c i)]

/-- **The weighted input end cutoff is bounded.** If the scales are nonzero and the discs
`|w - c j| < |a j| / 2` are pairwise disjoint, then for `T ≥ 1` the cutoff `β` of the input end `i`
satisfies `|z - c i| √ρ |β| ≤ √K` everywhere, for the cylindrical weight `ρ` of the sphere with
moving input ends and `K = ∑ j (|a i| / |a j|)² + |a i|² / 4`. -/
theorem norm_sub_mul_sqrt_movingEndsWeight_mul_movingEndsInputCutoff_le (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) {T : ℝ} (hT : 1 ≤ T)
    (z : ℝ × ℝ) :
    ‖Complex.equivRealProdCLM.symm z - c i‖ *
        (√(movingEndsWeight c z) * |movingEndsInputCutoff c a i T z|) ≤
      √((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4) :=
  -- On the support of the cutoff, `ρ |z - c i|² ≤ K`.
  norm_sub_mul_sqrt_mul_le (abs_movingEndsInputCutoff_le_one c a i T)
    (fun _ hy hyc ↦ movingEndsWeight_mul_norm_sub_sq_le ha hsep hyc
      (norm_sub_lt_of_mem_tsupport_movingEndsInputCutoff (ha i) hT (subset_tsupport _ hy) hyc).le)
    z

/-- **The derivatives of the input end cutoffs are bounded on the scale of the chart.** The
conformal scale of the chart of the input end `i` times the norm of the derivative of its cutoff,
read along the chart, is bounded uniformly in the height `T ≥ 1`: the change of variables
`w ↦ (w - c i) / a i` multiplies the conformal scale by `|a i|⁻¹` and the derivative norm by at most
`|a i|⁻¹` times a constant, so the bound of the end cutoff of the pair of pants at `0`
(`TauCeti.Floer.exists_endCutoff_bound`) carries over. -/
theorem exists_forall_movingEndsInputBandChart_scale_mul_norm_fderiv_movingEndsInputCutoff_le
    (ha : a i ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ T, 1 ≤ T → ∀ ζ, (movingEndsInputBandChart c a i ha).scale ζ *
      ‖fderiv ℝ (movingEndsInputCutoff c a i T) (movingEndChart c a (some i) ζ)‖ ≤ D := by
  obtain ⟨B, hB0, hB⟩ := exists_endCutoff_bound zero
  set K₀ := ‖(Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ)‖ *
    ‖(Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ)‖
  refine ⟨2 * π * B * K₀, by positivity, fun T hT ζ ↦ ?_⟩
  obtain ⟨-, -, h₃⟩ := hB T hT _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter zero ζ)
  rw [endCenter_zero, sub_zero] at h₃
  rw [movingEndsInputBandChart_scale, positiveEndChartScale_apply, endCenter_zero, sub_zero,
    fderiv_movingEndsInputCutoff_movingEndChart ha]
  have hc := (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
    (TauCeti.Complex.norm_fderiv_realChart_sub_div_le (c i) (a i) (movingEndChart c a (some i) ζ))
    (norm_nonneg (fderiv ℝ (endCutoff zero T) (positiveEndChart zero ζ))))
  calc ‖a i‖ * (2 * π * ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ)‖) *
        ‖(fderiv ℝ (endCutoff zero T) (positiveEndChart zero ζ)).comp
          (fderiv ℝ (realChart fun w ↦ (w - c i) / a i) (movingEndChart c a (some i) ζ))‖
      ≤ ‖a i‖ * (2 * π * ‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ)‖) *
        (‖fderiv ℝ (endCutoff zero T) (positiveEndChart zero ζ)‖ * (‖a i‖⁻¹ * K₀)) := by
        gcongr
    _ = 2 * π * (‖Complex.equivRealProdCLM.symm (positiveEndChart zero ζ)‖ *
        ‖fderiv ℝ (endCutoff zero T) (positiveEndChart zero ζ)‖) * K₀ := by
        field_simp [norm_ne_zero_iff.2 ha]
    _ ≤ 2 * π * B * K₀ := by gcongr

/-! ### Transfer along the input ends -/

section Transfer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The jet coefficients of the transfers along an input end are bounded uniformly in the
height.** If the scales are nonzero and the discs `|w - c j| < |a j| / 2` are pairwise disjoint,
the jet coefficients of the transfers along the input end `i` of the sphere with moving input ends,
for its cylindrical weight, with the cutoffs of the input end at the heights `T ≥ 1`, are bounded
uniformly in `T`. -/
theorem exists_forall_norm_transferCoeff_movingEndsInputBandChart_movingEndsInputCutoff_le
    (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι) :
    ∃ τ : ℝ, 0 ≤ τ ∧ ∀ T, 1 ≤ T → ∀ ζ,
      ‖(movingEndsInputBandChart c a i (ha i)).transferCoeff (V := V) (movingEndsWeight c)
        (movingEndsInputCutoff c a i T) ζ‖ ≤ τ := by
  obtain ⟨D, hD0, hD⟩ :=
    exists_forall_movingEndsInputBandChart_scale_mul_norm_fderiv_movingEndsInputCutoff_le (c := c)
      (ha i)
  refine ⟨2 * π * √((∑ j, (‖a i‖ / ‖a j‖) ^ 2) + ‖a i‖ ^ 2 / 4) + D + 2 * 1, by positivity,
    fun T hT ζ ↦ ((movingEndsInputBandChart c a i (ha i)).norm_transferCoeff_le _ _ ζ).trans ?_⟩
  rw [movingEndsInputBandChart_chart]
  refine add_le_add (add_le_add ?_ (hD T hT ζ)) (mul_le_mul_of_nonneg_left
    (abs_movingEndsInputCutoff_le_one c a i T _) zero_le_two)
  rw [movingEndsInputBandChart_scale_eq, mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (norm_sub_mul_sqrt_movingEndsWeight_mul_movingEndsInputCutoff_le ha hsep hT _) (by positivity)

/-- Beyond the height `T + 1` of the input end `i`, where its cutoff at the height `T` is `1` to
first order, the transfer with it has the jet coefficient of the transfer with the cutoff `1`, for
every weight. -/
theorem transferCoeff_movingEndsInputBandChart_movingEndsInputCutoff_of_add_one_le (ha : a i ≠ 0)
    (ρ : ℝ × ℝ → ℝ) {T : ℝ} {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) :
    (movingEndsInputBandChart c a i ha).transferCoeff (V := V) ρ (movingEndsInputCutoff c a i T)
        ζ =
      (movingEndsInputBandChart c a i ha).transferCoeff ρ (fun _ ↦ 1) ζ := by
  refine (movingEndsInputBandChart c a i ha).transferCoeff_eq_of_eq_one ?_ ?_
  · rw [movingEndsInputBandChart_chart, movingEndsInputCutoff_movingEndChart ha]
    exact endCutoff_positiveEndChart_eq_one zero hζ
  · rw [movingEndsInputBandChart_chart, fderiv_movingEndsInputCutoff_movingEndChart ha,
      fderiv_endCutoff_positiveEndChart_eq_zero zero (Or.inr hζ), ContinuousLinearMap.zero_comp]

/-- If the scales are nonzero and the discs `|w - c j| < |a j| / 2` are pairwise disjoint, the jet
coefficient of the transfer along the input end `i` of the sphere with moving input ends, for its
cylindrical weight, with the cutoff of the input end at a height `T ≥ 1`, is essentially
bounded. -/
theorem memLp_transferCoeff_movingEndsInputBandChart_movingEndsInputCutoff (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι) {T : ℝ}
    (hT : 1 ≤ T) :
    MemLp ((movingEndsInputBandChart c a i (ha i)).transferCoeff (V := V) (movingEndsWeight c)
      (movingEndsInputCutoff c a i T)) ∞ StripSobolev.stripMeasure :=
  memLp_top_of_bound ((movingEndsInputBandChart c a i (ha i)).continuous_transferCoeff
    (contDiff_movingEndsInputCutoff c a i T)
    ((movingEndsInputBandChart c a i (ha i)).continuous_sqrt_chart_mul
      (isWeight_movingEndsWeight c).isOpen (isWeight_movingEndsWeight c).continuousOn
      (contDiff_movingEndsInputCutoff c a i T (n := 0)).continuous
      fun _ hz hzc ↦ forall_ne_of_mem_tsupport_movingEndsInputCutoff (ha i) hsep hT hz
        ((ne_movingEndsInputBandChart_center_iff (ha i)).1 hzc))).aestronglyMeasurable _
    (ae_of_all _
      ((exists_forall_norm_transferCoeff_movingEndsInputBandChart_movingEndsInputCutoff_le ha hsep
        i).choose_spec.2 T hT))

/-- **The far-end transfer at an input end of a sphere with moving input ends.** If the scales are
nonzero and the discs `|w - c j| < |a j| / 2` are pairwise disjoint, the transfer along the input
end `i` with its cutoff at the height `1`, which vanishes below the height `0` and is `1` beyond the
height `2`, is a bounded operator from `W^{1,2}` of the cylinder to `W^{1,2}_0` of the sphere with
moving input ends for its cylindrical weight (`TauCeti.ConformalBandChart.transfer_mem_H1`). -/
def movingEndsInputFarEndTransfer (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c) :=
  (movingEndsInputBandChart c a i (ha i)).transferH1
    (fun ξ hF hFp z hz ↦ by
      rw [show ξ ∘ (movingEndsInputBandChart c a i (ha i)).bandCoord =
          (ξ ∘ endBandCoord zero) ∘ realChart (fun w ↦ (w - c i) / a i) from
        funext fun z ↦ by simp only [comp_apply, movingEndsInputBandChart_bandCoord]]
      refine (contDiffAt_comp_endBandCoord zero hF hFp ?_).comp z
        (TauCeti.Complex.contDiff_realChart (by fun_prop)).contDiffAt
      rw [TauCeti.Complex.equivRealProdCLM_symm_realChart, endCenter_zero]
      exact div_ne_zero (sub_ne_zero.2 ((ne_movingEndsInputBandChart_center_iff (ha i)).1 hz))
        (ha i))
    (contDiff_movingEndsInputCutoff c a i 1)
    (fun _ hz hzc ↦ forall_ne_of_mem_tsupport_movingEndsInputCutoff (ha i) hsep le_rfl hz
      ((ne_movingEndsInputBandChart_center_iff (ha i)).1 hzc))
    (memLp_transferCoeff_movingEndsInputBandChart_movingEndsInputCutoff ha hsep i le_rfl)

/-- As an `L²` jet, the far-end transfer at the input end `i` of a sphere with moving input ends is
the transfer along the input end with its cutoff at the height `1`. -/
@[simp]
theorem coe_movingEndsInputFarEndTransfer (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖) (i : ι)
    (x : CylinderSobolev.H1 V) :
    (movingEndsInputFarEndTransfer ha hsep i x : Lp (V × V × V) 2 (volume.restrict
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})) =
      (movingEndsInputBandChart c a i (ha i)).transfer (movingEndsWeight c)
        (movingEndsInputCutoff c a i 1) (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

end Transfer

end InputEnd

end TauCeti.Floer
