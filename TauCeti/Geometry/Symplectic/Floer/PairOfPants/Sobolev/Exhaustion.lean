/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Exhaustion
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Cutoff
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of the pair of pants

The Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is realized on the Sobolev space
`W^{1,p}_0(S, V)` of the cylindrical metric `ρ |dw|²`, for the cylindrical weight
`ρ = TauCeti.Floer.cylindricalWeight` (`TauCeti.ConformalSobolev.W1p`), the closure of the
orthonormal jets of the compactly supported test sections. The gluing theorem for a Floer cylinder
glued to an end of a Floer pair of pants describes the solutions `w_R + ξ` near the pre-glued map
`w_R` through elements `ξ` of this space (`TauCeti.SymplecticForm.`
`exists_pos_eventually_exists_rightInverse_ae_floerConformal_preglueEnd_add_sub_apply_eq`).
To apply it to an actual solution `w`, the difference `w - w_R`, which is not compactly supported
in `S`, must be shown to be such an element. This file proves that every map that is `C²` on `S`
with an `Lᵖ` orthonormal jet is one.

* **The truncation cutoffs have bounded gradient in the metric.** The cutoff
  `χ_T = TauCeti.Floer.truncationCutoff T`, the product over the three ends of `1 - β(±s_q - T)`,
  is read in the positive end chart of an end `q`, beyond the height `T > 0`, as `1 - β(s - T)`,
  whose derivative is at most a bound `L` of `β'`. The derivative of a map at a point of the end
  is at most twice its derivative in the end chart divided by the conformal scale `r`
  (`TauCeti.ConformalBandChart.norm_fderiv_le_two_mul_norm_fderiv_comp_chart_div`), and the
  weighted conformal scale `r √ρ` is at least `2π`
  (`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`). So
  `ρ^(-1/2) ‖dχ_T‖ ≤ L / π` on `S` for every `T > 0`
  (`TauCeti.Floer.exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_truncationCutoff_le`).
  Below the height `T` on every end, `χ_T` is `1` near the point and its derivative vanishes.
* **Membership.** The cutoffs `χ_{n+1}` therefore exhaust `S` with bounded gradient in the metric,
  and for `1 ≤ p < ∞` every map `ξ` that is `C²` on `S`, with orthonormal jet in
  `Lᵖ(S, ρ ds dt)`, has the class of that jet in `W^{1,p}_0(S, V)`
  (`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal`, from
  `TauCeti.ConformalSobolev.toLp_orthonormalJet_mem_W1p_of_exhaustion`).
* **Small elements.** Consequently, if maps `f k` that are `C²` on `S` have orthonormal jets whose
  `Lᵖ` norms tend to zero, then for every `r > 0` their jets are eventually elements of
  `W^{1,p}_0(S, V)` of norm at most `r`
  (`TauCeti.Floer.eventually_exists_ae_eq_orthonormalJet_and_norm_le`). This is the form of the
  hypothesis `‖ξ‖ ≤ r` of the gluing theorem above, and the pair-of-pants counterpart of
  `TauCeti.CylinderSobolev.eventually_exists_ae_eq_jet_and_norm_le` on the cylinder, which the
  surjectivity of gluing for Floer cylinders uses.

## Main results

* `TauCeti.Floer.exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_truncationCutoff_le`:
  the truncation cutoffs have gradients bounded uniformly in the cylindrical metric.
* `TauCeti.Floer.toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal`: a `C²` map on the pair of
  pants with an `Lᵖ` orthonormal jet lies in `W^{1,p}_0`.
* `TauCeti.Floer.eventually_exists_ae_eq_orthonormalJet_and_norm_le`: maps whose orthonormal jets
  tend to zero in `Lᵖ` are eventually small in `W^{1,p}_0`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52 (2012), Section 3.1, on Sobolev spaces on punctured Riemann surfaces
  with cylindrical ends, and Chapter 10, on the surjectivity of gluing.
-/

public section

open MeasureTheory Set Filter Topology TauCeti.ThricePuncturedSphere TauCeti.ConformalSobolev
open TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Real

namespace TauCeti.Floer

/-- **The truncation cutoffs have bounded gradient in the cylindrical metric.** There is a constant
`B` such that for every height `T > 0` the derivative of the truncation cutoff `χ_T`, measured in
the cylindrical metric `ρ |dw|²` of the pair of pants, is at most `B` at every point of the pair of
pants: `ρ^(-1/2) ‖dχ_T‖ ≤ B`. Read in the positive end chart of an end beyond the height `T`, the
cutoff is `1 - β(s - T)`, and the weighted conformal scale of the chart is at least `2π`. -/
theorem exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_truncationCutoff_le :
    ∃ B : ℝ, ∀ T : ℝ, 0 < T → ∀ z ∈ thricePuncturedSphereReal,
      (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (truncationCutoff T) z‖ ≤ B := by
  obtain ⟨L, hL⟩ := Real.smoothTransition.exists_forall_norm_deriv_le
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  refine ⟨L / π, fun T hT z hz ↦ ?_⟩
  by_cases h : ∀ q, (positiveEndCoord q z).1 < T
  · -- Below the height `T` on every end the cutoff is `1` near `z`.
    rw [(truncationCutoff_eventuallyEq_one_of_forall_lt hz h).fderiv_eq]
    simp only [fderiv_fun_const, Pi.zero_apply, norm_zero, mul_zero]
    positivity
  simp only [not_forall, not_lt] at h
  obtain ⟨q, hq⟩ := h
  have hz' := mem_thricePuncturedSphereReal_iff.1 hz
  set ζ := endBandCoord q z
  have hzζ : positiveEndChart q ζ = z := positiveEndChart_endBandCoord q (ne_endCenter hz' q)
  have hζ1 : ζ.1 = (positiveEndCoord q z).1 := by simp only [ζ, endBandCoord_apply]
  have hζ : 0 < ζ.1 := hζ1 ▸ hT.trans_le hq
  -- In the end chart the cutoff is `1 - β(s - T)`, whose derivative is at most `L`.
  have hD : ‖fderiv ℝ (truncationCutoff T ∘ positiveEndChart q) ζ‖ ≤ L := by
    rw [(truncationCutoff_comp_positiveEndChart_eventuallyEq hζ hT.le).fderiv_eq]
    have hd := ((hasFDerivAt_fst : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) ζ).sub_const T).smoothTransition.const_sub 1
    rw [hd.fderiv, norm_neg, norm_smul]
    calc ‖deriv Real.smoothTransition (ζ.1 - T)‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ L * 1 :=
          mul_le_mul (hL _) (ContinuousLinearMap.norm_fst_le ℝ ℝ ℝ) (norm_nonneg _) hL0
      _ = L := mul_one L
  have hA := (positiveEndBandChart q).norm_fderiv_le_two_mul_norm_fderiv_comp_chart_div
    ((contDiff_truncationCutoff T (n := 1)).differentiable one_ne_zero
      ((positiveEndBandChart q).chart ζ))
  have hπ := two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ
  rw [positiveEndBandChart_chart, hzζ] at hA hπ
  have hr := (positiveEndBandChart q).scale_pos ζ
  have hsq : 0 < √(cylindricalWeight z) :=
    pos_of_mul_pos_right (hπ.trans_lt' (by positivity)) hr.le
  calc (√(cylindricalWeight z))⁻¹ * ‖fderiv ℝ (truncationCutoff T) z‖ ≤
        (√(cylindricalWeight z))⁻¹ * (2 * L / (positiveEndBandChart q).scale ζ) := by
        gcongr
        exact hA.trans (by gcongr)
    _ = 2 * L / ((positiveEndBandChart q).scale ζ * √(cylindricalWeight z)) := by
        field_simp
    _ ≤ 2 * L / (2 * π) := by gcongr
    _ = L / π := by field_simp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Maps with `Lᵖ` orthonormal jets lie in `W^{1,p}_0` of the pair of pants.** For
`1 ≤ p < ∞`, if a map `ξ` is `C²` on the pair of pants `S = ℂ ∖ {0, 1}` and its orthonormal jet
`(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` for the cylindrical weight `ρ` lies in `Lᵖ(S, ρ ds dt)`, then
the class of that jet lies in `W^{1,p}_0(S, V)`, although `ξ` need not be compactly supported in
`S`. -/
theorem toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V}
    (hξ : ContDiffOn ℝ 2 ξ thricePuncturedSphereReal)
    (hj : MemLp (orthonormalJet cylindricalWeight ξ) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) :
    hj.toLp (orthonormalJet cylindricalWeight ξ) ∈
      W1p V thricePuncturedSphereReal cylindricalWeight p := by
  obtain ⟨B, hB⟩ := exists_forall_inv_sqrt_cylindricalWeight_mul_norm_fderiv_truncationCutoff_le
  refine toLp_orthonormalJet_mem_W1p_of_exhaustion isWeight_cylindricalWeight hpt
    (χ := fun n : ℕ ↦ truncationCutoff (n + 1)) (fun n ↦ contDiff_truncationCutoff _)
    (fun n ↦ hasCompactSupport_truncationCutoff _)
    (fun n _ hz ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_truncationCutoff hz)
    (fun n z ↦ truncationCutoff_mem_Icc _ z) (fun z hz ↦ ?_)
    (fun n z hz ↦ hB _ (by positivity) z hz) hξ hj
  filter_upwards [eventually_all.2 fun q ↦
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (positiveEndCoord q z).1] with n hn
  exact truncationCutoff_eventuallyEq_one_of_forall_lt hz fun q ↦ (hn q).trans (lt_add_one _)

/-- **Maps whose orthonormal jets tend to zero in `Lᵖ` are eventually small in `W^{1,p}_0`.** Let
`f k` be maps that are `C²` on the pair of pants `S` whose orthonormal jets for the cylindrical
weight eventually lie in `Lᵖ(S, ρ ds dt)`, `1 ≤ p < ∞`, with `Lᵖ` norms tending to zero. Then for
every `r > 0`, eventually the class of the orthonormal jet of `f k` is an element of
`W^{1,p}_0(S, V)` (`TauCeti.Floer.toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal`) of norm at
most `r`. -/
theorem eventually_exists_ae_eq_orthonormalJet_and_norm_le {ι : Type*} {l : Filter ι}
    (hpt : p ≠ ∞) {f : ι → ℝ × ℝ → V} (hf : ∀ k, ContDiffOn ℝ 2 (f k) thricePuncturedSphereReal)
    (hj : ∀ᶠ k in l, MemLp (orthonormalJet cylindricalWeight (f k)) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight))
    (htend : Tendsto (fun k ↦ eLpNorm (orthonormalJet cylindricalWeight (f k)) p
      (areaMeasure thricePuncturedSphereReal cylindricalWeight)) l (𝓝 0)) {r : ℝ} (hr : 0 < r) :
    ∀ᶠ k in l, ∃ x : W1p V thricePuncturedSphereReal cylindricalWeight p,
      (x : Lp (V × V × V) p (areaMeasure thricePuncturedSphereReal cylindricalWeight)) =ᵐ[
        areaMeasure thricePuncturedSphereReal cylindricalWeight]
        orthonormalJet cylindricalWeight (f k) ∧ ‖x‖ ≤ r := by
  filter_upwards [hj, htend.eventually (Iio_mem_nhds (ENNReal.ofReal_pos.2 hr))] with k hk hkr
  refine ⟨⟨hk.toLp _, toLp_orthonormalJet_mem_W1p_thricePuncturedSphereReal hpt (hf k) hk⟩,
    hk.coeFn_toLp, ?_⟩
  rw [← Submodule.norm_coe, Submodule.coe_mk, Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal hr.le hkr.le

end TauCeti.Floer
