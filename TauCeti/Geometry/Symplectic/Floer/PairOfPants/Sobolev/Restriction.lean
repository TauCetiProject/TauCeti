/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.Cutoff
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer
import TauCeti.Analysis.Normed.Operator.Prod

/-!
# Reading sections of the pair of pants along an end chart

The linearized Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is realized on the Sobolev
space `W^{1,2}_0(S, V)` of the cylindrical metric (`TauCeti.ConformalSobolev.H1 V S ρ` for the
cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight`), and the operators of the cylinders glued
into its ends on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). The transfer along an end
chart (`TauCeti.ConformalBandChart.transfer`) moves sections of the cylinder to `S`. This file
constructs the map in the other direction: a section `ξ` of `S` is read in the positive end chart
`φ'_q` of an end `q` (`TauCeti.Floer.positiveEndChart`) as the section `ξ ∘ φ'_q` of the cylinder.

* **Test sections.** The chart `φ'_q` is smooth and of period one in the angular coordinate, and
  maps the band `ℝ × [0, 1)` onto the plane with the center `c_q` of the end removed, the distance
  to `c_q` being `|b_q| exp (∓2πs)`. A test section of `S` has compact support in `S`, away from
  `c_q` and from infinity, so `ξ ∘ φ'_q` vanishes for `|s|` large and is a test section of the
  cylinder (`TauCeti.Floer.comp_positiveEndChart_mem_testSection`). No cutoff is needed: the band
  covers all of `S`, the other punctures included, near which `ξ` vanishes.
* **Jets.** At `w = φ'_q(ζ)`, with conformal scale `r = |dφ'_q(ζ)|` and `(a, b) = dφ'_q(ζ)(1, 0)`,
  the chain rule gives the jet `(ξ, ∂s, ∂t)` of `ξ ∘ φ'_q` at `ζ` from the conformal jet
  `(√ρ ξ, ∂s ξ, ∂t ξ)` of `ξ` at `w`, multiplied by `r`, through the coefficient field
  `TauCeti.Floer.endRestrictCoeff`,

  `(x, y, z) ↦ (x / (r √ρ(w)), (a y + b z) / r, (-b y + a z) / r)`

  (`TauCeti.Floer.jet_comp_positiveEndChart`). Since the cylindrical weight is at least
  `|w - c_q|⁻²` and `r = 2π |w - c_q|`, the first entry is at most `1 / (2π)`, and `(a, b) / r` is a
  unit vector, so the coefficient field is bounded by `3`
  (`TauCeti.Floer.norm_endRestrictCoeff_le`).
* **The restriction.** The inverse of the `L²` isometry along the end chart
  (`TauCeti.ConformalBandChart.lpEquiv`,
  `TauCeti.ConformalBandChart.coeFn_lpEquiv_symm`) reads an `L²` function on `S` in the chart and
  multiplies it by `r`. Followed by the operator of this coefficient field it is the bounded
  operator `TauCeti.Floer.endRestrict`, which sends the conformal jet of a test section `ξ` of `S`
  to the jet of `ξ ∘ φ'_q` (`TauCeti.Floer.endRestrict_jet_ae_eq`). Hence it maps
  `W^{1,2}_0(S, V)` into `W^{1,2}(ℝ × S¹, V)` (`TauCeti.Floer.endRestrict_mem_H1`), which gives
  the bounded operator `TauCeti.Floer.endRestrictL`, of norm at most `3`
  (`TauCeti.Floer.norm_endRestrictL_apply_le`).
* **Transfer after restriction.** Reading a section along the chart and transferring it back with a
  cutoff `β` is multiplication by `β`: on a test section, `β · ((ξ ∘ φ'_q) ∘ ψ) = β ξ` for the
  inverse `ψ` of the chart. So for the cutoffs accepted by the transfer
  (`TauCeti.Floer.transfer_positiveEndBandChart_mem_H1`), the transfer of the restriction of an
  element `x` of `W^{1,2}_0(S, V)` is the product of `x` with `β`
  (`TauCeti.ConformalSobolev.cutoffL`), in `TauCeti.Floer.transfer_endRestrict`. The bounds on `β`
  required by the transfer give those required by the cutoff
  (`TauCeti.Floer.abs_le_and_norm_fderiv_le_of_transfer_bound`).

The restriction is the cutting operation of linear gluing at an end of the pair of pants. An
element of the kernel of an operator glued from a pair of pants and a cylinder along a long neck is
cut into a piece on `S`, multiplied by a cutoff vanishing far out on the end, and a piece on the
cylinder, multiplied by the complementary cutoff and read along the end chart. For cutoffs
`β₁ + β₂ = 1` with `β₂` accepted by the transfer, `TauCeti.ConformalSobolev.cutoffL_add_cutoffL`
and `TauCeti.Floer.transfer_endRestrict` show that every element `x` of `W^{1,2}_0(S, V)` is the
sum of its product with `β₁` and of the transfer with `β₂` of its restriction. The analogue for
two cylinders, where the pieces are translated sections of the cylinder, is in
`TauCeti.Analysis.Sobolev.Strip.Glued.Kernel`.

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

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### The coefficient field of the restriction -/

section Coeff

/-- The **coefficient field of the restriction along an end chart.** At a point `ζ` of the cylinder,
with `w = φ'_q(ζ)`, conformal scale `r = |dφ'_q(ζ)|` and `(a, b) = dφ'_q(ζ)(1, 0)`, it sends `r`
times the conformal jet `(√ρ ξ, ∂s ξ, ∂t ξ)` of a section `ξ` of `S` at `w` to the jet of
`ξ ∘ φ'_q` at `ζ` (`TauCeti.Floer.jet_comp_positiveEndChart`):

`(x, y, z) ↦ (x / (r √ρ(w)), (a y + b z) / r, (-b y + a z) / r)`. -/
def endRestrictCoeff (q : Puncture) (ζ : ℝ × ℝ) : V × V × V →L[ℝ] V × V × V :=
  let r := positiveEndChartScale q ζ
  let a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  let b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  let P₀ := ContinuousLinearMap.fst ℝ V (V × V)
  let P₁ := (ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let P₂ := (ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))
  let I₀ := ContinuousLinearMap.inl ℝ V (V × V)
  let I₁ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inl ℝ V V)
  let I₂ := (ContinuousLinearMap.inr ℝ V (V × V)).comp (ContinuousLinearMap.inr ℝ V V)
  (r * √(cylindricalWeight (positiveEndChart q ζ)))⁻¹ • I₀.comp P₀ +
    ((a / r) • I₁.comp P₁ + (b / r) • I₁.comp P₂) +
    ((-b / r) • I₂.comp P₁ + (a / r) • I₂.comp P₂)

/-- The coefficient field of the restriction on a jet `(x, y, z)`. -/
@[simp]
theorem endRestrictCoeff_apply (q : Puncture) (ζ : ℝ × ℝ) (v : V × V × V) :
    endRestrictCoeff q ζ v =
      ((positiveEndChartScale q ζ * √(cylindricalWeight (positiveEndChart q ζ)))⁻¹ • v.1,
        ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 / positiveEndChartScale q ζ) • v.2.1 +
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 / positiveEndChartScale q ζ) • v.2.2,
        (-(fderiv ℝ (positiveEndChart q) ζ (1, 0)).2 / positiveEndChartScale q ζ) • v.2.1 +
          ((fderiv ℝ (positiveEndChart q) ζ (1, 0)).1 / positiveEndChartScale q ζ) • v.2.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [endRestrictCoeff]

/-- **Jets read along an end chart.** For a section `ξ` of the plane differentiable at
`w = φ'_q(ζ)`, the jet of `ξ ∘ φ'_q` at `ζ` is the coefficient field of the
restriction applied to `r` times the conformal jet of `ξ` at `w`, for the conformal scale `r` of
the chart at `ζ`. -/
theorem jet_comp_positiveEndChart (q : Puncture) {ξ : ℝ × ℝ → V} {ζ : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ (positiveEndChart q ζ)) :
    StripSobolev.jet (ξ ∘ positiveEndChart q) ζ =
      endRestrictCoeff q ζ (positiveEndChartScale q ζ •
        ConformalSobolev.jet cylindricalWeight ξ (positiveEndChart q ζ)) := by
  have hr : positiveEndChartScale q ζ ≠ 0 := (positiveEndChartScale_pos q ζ).ne'
  have hs : √(cylindricalWeight (positiveEndChart q ζ)) ≠ 0 :=
    (sqrt_cylindricalWeight_positiveEndChart_pos q ζ).ne'
  set L := fderiv ℝ ξ (positiveEndChart q ζ)
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  -- The chain rule, with `dφ'_q(ζ)(1, 0) = (a, b)` and `dφ'_q(ζ)(0, 1) = (-b, a)`.
  have hchain (v : ℝ × ℝ) : fderiv ℝ (ξ ∘ positiveEndChart q) ζ v =
      L (fderiv ℝ (positiveEndChart q) ζ v) := by
    rw [fderiv_comp ζ hξ ((contDiff_positiveEndChart q 1).differentiable one_ne_zero ζ),
      ContinuousLinearMap.comp_apply]
  have hlin (c d : ℝ) : L (c, d) = c • L (1, 0) + d • L (0, 1) := by
    rw [show ((c, d) : ℝ × ℝ) = c • (1, 0) + d • (0, 1) by ext <;> simp, map_add, map_smul,
      map_smul]
  have hab : fderiv ℝ (positiveEndChart q) ζ (1, 0) = (a, b) := Prod.mk.eta.symm
  rw [StripSobolev.jet_apply, endRestrictCoeff_apply, ConformalSobolev.jet_apply, hchain, hchain,
    fderiv_positiveEndChart_apply_zero_one, hab, hlin a b, hlin (-b) a]
  simp only [Prod.smul_mk, smul_smul, comp_apply]
  simp only [inv_mul_cancel₀ (mul_ne_zero hr hs), div_mul_cancel₀ _ hr, one_smul, L]

/-- The product `r √ρ(w)` of the conformal scale of the end chart at `ζ` and the square root of the
cylindrical weight at `w = φ'_q(ζ)` is at least `2π`. -/
theorem two_mul_pi_le_positiveEndChartScale_mul_sqrt (q : Puncture) (ζ : ℝ × ℝ) :
    2 * π ≤ positiveEndChartScale q ζ * √(cylindricalWeight (positiveEndChart q ζ)) := by
  set d := ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  have hρ := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight q (positiveEndChart q ζ)
  rw [positiveEndChartScale_apply]
  calc 2 * π = 2 * π * d * d⁻¹ := by field_simp
    _ ≤ 2 * π * d * √(cylindricalWeight (positiveEndChart q ζ)) :=
      mul_le_mul_of_nonneg_left hρ (by positivity)

/-- The coefficient field of the restriction along an end chart is bounded by `3`. -/
theorem norm_endRestrictCoeff_le (q : Puncture) (ζ : ℝ × ℝ) :
    ‖endRestrictCoeff (V := V) q ζ‖ ≤ 3 := by
  set r := positiveEndChartScale q ζ
  set a := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).1
  set b := (fderiv ℝ (positiveEndChart q) ζ (1, 0)).2
  have hr : 0 < r := positiveEndChartScale_pos q ζ
  -- `(a, b) / r` is a unit vector, and `1 / (r √ρ) ≤ 1 / (2π) ≤ 1`.
  have ha : |a / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact abs_fst_fderiv_positiveEndChart_le q ζ
  have hb : |b / r| ≤ 1 := by
    rw [abs_div, abs_of_pos hr, div_le_one hr]
    exact abs_snd_fderiv_positiveEndChart_le q ζ
  have hb' : |-b / r| ≤ 1 := by rwa [neg_div, abs_neg]
  have h0 : |(r * √(cylindricalWeight (positiveEndChart q ζ)))⁻¹| ≤ 1 := by
    have h := two_mul_pi_le_positiveEndChartScale_mul_sqrt q ζ
    have hpos : 0 < r * √(cylindricalWeight (positiveEndChart q ζ)) :=
      lt_of_lt_of_le (by positivity) h
    rw [abs_of_pos (inv_pos.2 hpos), inv_le_one₀ hpos]
    linarith [Real.two_le_pi]
  have hsm (c : ℝ) (hc : |c| ≤ 1) (x : V) : ‖c • x‖ ≤ ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg x) hc
  have hv₂ (v : V × V × V) : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hv₃ (v : V × V × V) : ‖v.2.2‖ ≤ ‖v‖ := (norm_snd_le v.2).trans (norm_snd_le v)
  refine ContinuousLinearMap.opNorm_le_bound_of_components _ (by norm_num) (fun v ↦ ?_)
    (fun v ↦ ?_) (fun v ↦ ?_) <;> rw [endRestrictCoeff_apply]
  · linarith [hsm _ h0 v.1, norm_fst_le v, norm_nonneg v]
  · refine (norm_add_le _ _).trans ?_
    linarith [hsm _ ha v.2.1, hsm _ hb v.2.2, hv₂ v, hv₃ v, norm_nonneg v]
  · refine (norm_add_le _ _).trans ?_
    linarith [hsm _ hb' v.2.1, hsm _ ha v.2.2, hv₂ v, hv₃ v, norm_nonneg v]

/-- The coefficient field of the restriction along an end chart is essentially bounded on the
strip. -/
theorem memLp_endRestrictCoeff (q : Puncture) :
    MemLp (endRestrictCoeff (V := V) q) ∞ StripSobolev.stripMeasure := by
  have hφ := contDiff_positiveEndChart q 1
  have hr := continuous_positiveEndChartScale q
  have hdφ : Continuous fun ζ ↦ fderiv ℝ (positiveEndChart q) ζ (1, 0) :=
    (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  -- The weight is only measurable, so the coefficient field is measurable, not continuous.
  have hm : Measurable fun ζ ↦
      (positiveEndChartScale q ζ * √(cylindricalWeight (positiveEndChart q ζ)))⁻¹ :=
    (hr.measurable.mul (measurable_cylindricalWeight.comp hφ.continuous.measurable).sqrt).inv
  have hmeas : AEStronglyMeasurable (endRestrictCoeff (V := V) q) StripSobolev.stripMeasure := by
    unfold endRestrictCoeff
    refine ((hm.aestronglyMeasurable.smul_const _).add ?_).add ?_
    · exact (((hdφ.fst.div hr fun ζ ↦ (positiveEndChartScale_pos q ζ).ne').aestronglyMeasurable
        |>.smul_const _).add (((hdφ.snd.div hr fun ζ ↦ (positiveEndChartScale_pos q ζ).ne')
          |>.aestronglyMeasurable).smul_const _))
    · exact (((hdφ.snd.neg.div hr fun ζ ↦ (positiveEndChartScale_pos q ζ).ne')
        |>.aestronglyMeasurable).smul_const _).add (((hdφ.fst.div hr fun ζ ↦
          (positiveEndChartScale_pos q ζ).ne').aestronglyMeasurable).smul_const _)
  exact memLp_top_of_bound hmeas 3 (ae_of_all _ (norm_endRestrictCoeff_le q))

/-- **The transfer inverts the restriction on jets.** The jet coefficient of the transfer along the
end chart with the cutoff `1` (`TauCeti.ConformalBandChart.transferCoeff` for
`TauCeti.Floer.positiveEndBandChart`) is a left inverse of the coefficient field of the
restriction: a conformal jet read along the chart and transferred back is the jet itself. -/
theorem transferCoeff_one_comp_endRestrictCoeff (q : Puncture) (ζ : ℝ × ℝ) :
    ((positiveEndBandChart q).transferCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ).comp
        (endRestrictCoeff q ζ) =
      ContinuousLinearMap.id ℝ (V × V × V) := by
  have hab := sq_positiveEndChartScale_eq_sq_add_sq q ζ
  have hr : positiveEndChartScale q ζ ≠ 0 := (positiveEndChartScale_pos q ζ).ne'
  have hs : positiveEndChartScale q ζ * √(cylindricalWeight (positiveEndChart q ζ)) ≠ 0 :=
    (lt_of_lt_of_le (by positivity) (two_mul_pi_le_positiveEndChartScale_mul_sqrt q ζ)).ne'
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.comp_apply, ConformalBandChart.transferCoeff_apply,
    endRestrictCoeff_apply, ContinuousLinearMap.id_apply]
  simp only [positiveEndBandChart_chart, positiveEndBandChart_scale, fderiv_const_apply,
    zero_apply, mul_zero, zero_smul, zero_add, mul_one]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · rw [smul_smul, mul_inv_cancel₀ hs, one_smul]
  · simp only [smul_add, smul_smul]
    match_scalars <;> field_simp <;> linarith
  · simp only [smul_add, smul_smul]
    match_scalars <;> field_simp <;> linarith

/-- **The transfer inverts the restriction on jets**, pointwise: a conformal jet read along the end
chart and transferred back with the cutoff `1` is the jet itself. Not a simp lemma: simp rewrites
the inner `TauCeti.Floer.endRestrictCoeff q ζ v` first (`TauCeti.Floer.endRestrictCoeff_apply`). -/
theorem transferCoeff_one_endRestrictCoeff_apply (q : Puncture) (ζ : ℝ × ℝ) (v : V × V × V) :
    (positiveEndBandChart q).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ
      (endRestrictCoeff q ζ v) = v :=
  congr($(transferCoeff_one_comp_endRestrictCoeff q ζ) v)

/-- **The far-end transfer inverts the restriction on jets.** Beyond the height `T + 1`, a
conformal jet read along the end chart and transferred back with the end cutoff at the height `T`
is the jet itself. -/
theorem transferCoeff_endCutoff_endRestrictCoeff_of_add_one_le {q : Puncture} {T : ℝ}
    {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) (v : V × V × V) :
    (positiveEndBandChart q).transferCoeff cylindricalWeight (endCutoff q T) ζ
      (endRestrictCoeff q ζ v) = v := by
  rw [transferCoeff_endCutoff_of_add_one_le hζ, transferCoeff_one_endRestrictCoeff_apply]

end Coeff

/-! ### Test sections read along an end chart -/

section TestSection

/-- **Test sections of `S` read along an end chart.** A test section `ξ` of `S` read in the
positive end chart of an end is a test section of the cylinder: it is `C²`, of period one in the
angular coordinate, and vanishes for `|s|` large, because its support is a compact subset of `S`,
at a positive distance from the center of the end and bounded. -/
theorem comp_positiveEndChart_mem_testSection (q : Puncture) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ ConformalSobolev.testSection V thricePuncturedSphereReal) :
    ξ ∘ positiveEndChart q ∈ CylinderSobolev.testSection V := by
  obtain ⟨hξ2, hξc, hξS⟩ := ConformalSobolev.mem_testSection_iff.1 hξ
  refine CylinderSobolev.mem_testSection_iff.2 ⟨hξ2.comp (contDiff_positiveEndChart q 2),
    fun s t ↦ by simp only [comp_apply, positiveEndChart_add_one], ?_⟩
  -- The coordinate `s` of the end is bounded on the compact support of `ξ`.
  obtain ⟨N, hN⟩ := hξc.isCompact.exists_bound_of_continuousOn fun z hz ↦
    (continuousAt_fst_positiveEndCoord q
      (ne_endCenter (mem_thricePuncturedSphereReal_iff.1 (hξS hz)) q)).continuousWithinAt
  refine ⟨N + 1, fun s t hs ↦ image_eq_zero_of_notMem_tsupport (f := ξ) fun hmem ↦ ?_⟩
  have h := hN _ hmem
  rw [fst_positiveEndCoord_positiveEndChart, Real.norm_eq_abs] at h
  linarith

end TestSection

/-! ### The restriction -/

section Restriction

/-- The **restriction along an end chart**: an `L²` jet on `S` is read in the positive end chart
of `q` and multiplied by the conformal scale (`TauCeti.ConformalBandChart.coeFn_lpEquiv_symm`), then
sent by the coefficient field `TauCeti.Floer.endRestrictCoeff` to an `L²` jet on the strip. On the
conformal jet of a test section `ξ` of `S` it is the jet of `ξ ∘ φ'_q` (`endRestrict_jet_ae_eq`), so
it maps `W^{1,2}_0(S, V)` into `W^{1,2}(ℝ × S¹, V)` (`endRestrict_mem_H1`). -/
def endRestrict (q : Puncture) :
    Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      Lp (V × V × V) 2 StripSobolev.stripMeasure :=
  (jetOperator 2 StripSobolev.stripMeasure (endRestrictCoeff q)).comp
    (((positiveEndBandChart q).lpEquiv (W := V × V × V)).symm.toContinuousLinearEquiv
      |>.toContinuousLinearMap)

theorem endRestrict_apply (q : Puncture)
    (f : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) :
    endRestrict q f =
      jetOperator 2 StripSobolev.stripMeasure (endRestrictCoeff q)
        ((positiveEndBandChart q).lpEquiv.symm f) :=
  (rfl)

/-- **The restriction of the jet of a test section** is the jet of the test section read along the
end chart. -/
theorem endRestrict_jet_ae_eq (q : Puncture) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ ConformalSobolev.testSection V thricePuncturedSphereReal)
    {f : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)}
    (hf : f =ᵐ[volume.restrict thricePuncturedSphereReal]
      ConformalSobolev.jet cylindricalWeight ξ) :
    endRestrict q f =ᵐ[StripSobolev.stripMeasure] StripSobolev.jet (ξ ∘ positiveEndChart q) := by
  have hξd := (ConformalSobolev.mem_testSection_iff.1 hξ).1.differentiable (by norm_num)
  filter_upwards [coeFn_jetOperator (memLp_endRestrictCoeff q)
      ((positiveEndBandChart q).lpEquiv.symm f),
    (positiveEndBandChart q).coeFn_lpEquiv_symm f,
    (quasiMeasurePreserving_positiveEndChart q).ae hf]
    with ζ h₁ h₂ h₃
  rw [endRestrict_apply, h₁, h₂, positiveEndBandChart_chart, positiveEndBandChart_scale, h₃,
    jet_comp_positiveEndChart q (hξd _)]

/-- The restriction of the jet of a test section `ξ` of `S` is the `L²` jet of the test section
`ξ ∘ φ'_q` of the cylinder. -/
theorem endRestrict_eq_jetLp (q : Puncture) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ ConformalSobolev.testSection V thricePuncturedSphereReal)
    {f : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)}
    (hf : f =ᵐ[volume.restrict thricePuncturedSphereReal]
      ConformalSobolev.jet cylindricalWeight ξ) :
    endRestrict q f = StripSobolev.jetLp 2 (CylinderSobolev.testSection V)
      ⟨_, comp_positiveEndChart_mem_testSection q hξ⟩ :=
  Lp.ext ((endRestrict_jet_ae_eq q hξ hf).trans (StripSobolev.coeFn_jetLp 2
    (S := CylinderSobolev.testSection V) ⟨_, comp_positiveEndChart_mem_testSection q hξ⟩).symm)

/-- **The restriction along an end chart maps `W^{1,2}_0(S)` into `W^{1,2}` of the cylinder.** -/
theorem endRestrict_mem_H1 (q : Puncture)
    {f : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)}
    (hf : f ∈ ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) :
    endRestrict q f ∈ CylinderSobolev.H1 V := by
  refine ConformalSobolev.H1_subset_of_isClosed (S := endRestrict q ⁻¹'
      (CylinderSobolev.H1 V : Set (Lp (V × V × V) 2 StripSobolev.stripMeasure)))
    ((StripSobolev.isClosed_jetClosure 2 _).preimage (endRestrict q).continuous) ?_ hf
  intro g hg
  obtain ⟨ξ, hξ, hg⟩ := ConformalSobolev.mem_jetSubmodule_iff.1 hg
  rw [mem_preimage, SetLike.mem_coe, endRestrict_eq_jetLp q hξ hg]
  exact StripSobolev.jetLp_mem_jetClosure _

/-- **The restriction along an end chart** as a bounded operator from `W^{1,2}_0(S, V)` to
`W^{1,2}(ℝ × S¹, V)`: an element of `W^{1,2}_0(S, V)` read in the positive end chart of `q`. On the
conformal jet of a test section `ξ` of `S` it is the jet of `ξ ∘ φ'_q`
(`TauCeti.Floer.endRestrict_jet_ae_eq`). -/
def endRestrictL (q : Puncture) :
    ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ] CylinderSobolev.H1 V :=
  ((endRestrict q).comp (ConformalSobolev.H1 V thricePuncturedSphereReal
    cylindricalWeight).subtypeL).codRestrict _ fun x ↦ endRestrict_mem_H1 q x.property

/-- As an `L²` jet, `endRestrictL` is `endRestrict`. -/
@[simp]
theorem coe_endRestrictL (q : Puncture)
    (x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) :
    (endRestrictL q x : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
      endRestrict q (x : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) :=
  (rfl)

/-- The restriction along an end chart has norm at most `3`. -/
theorem norm_endRestrictL_apply_le (q : Puncture)
    (x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) :
    ‖endRestrictL q x‖ ≤ 3 * ‖x‖ := by
  have h := norm_jetOperator_apply_le (memLp_endRestrictCoeff (V := V) q)
    (ae_of_all _ (norm_endRestrictCoeff_le q))
    ((positiveEndBandChart q).lpEquiv.symm
      (x : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)))
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← Submodule.norm_coe, coe_endRestrictL, endRestrict_apply, ← Submodule.norm_coe x]
  exact h

end Restriction

/-! ### Transfer after restriction -/

section TransferRestrict

/-- The bounds on a cutoff `β` required by the transfer along an end chart
(`TauCeti.Floer.transfer_positiveEndBandChart_mem_H1`) give, on `S`, the bounds `|β| ≤ B` and
`‖dβ‖ ≤ B √ρ` required by multiplication by `β` on `W^{1,2}_0(S)`
(`TauCeti.ConformalSobolev.cutoffL`), since the cylindrical weight is at least `|w - c_q|⁻²`. -/
theorem abs_le_and_norm_fderiv_le_of_transfer_bound (q : Puncture) {β : ℝ × ℝ → ℝ} {B : ℝ}
    (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal) :
    |β z| ≤ B ∧ ‖fderiv ℝ β z‖ ≤ B * √(cylindricalWeight z) := by
  have hzc := ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q
  obtain ⟨h₁, -, h₃⟩ := hB z hzc
  refine ⟨h₁, ?_⟩
  set d := ‖Complex.equivRealProdCLM.symm z - q.endCenter‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2 hzc)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans h₁
  have hρ := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight q z
  calc ‖fderiv ℝ β z‖ = d⁻¹ * (d * ‖fderiv ℝ β z‖) := by field_simp
    _ ≤ d⁻¹ * B := mul_le_mul_of_nonneg_left h₃ (inv_nonneg.2 hd.le)
    _ ≤ √(cylindricalWeight z) * B := mul_le_mul_of_nonneg_right hρ hB0
    _ = B * √(cylindricalWeight z) := mul_comm _ _

/-- A test section of `S` read in the positive end chart and transferred back to `S` with a cutoff
`β` is the product `β ξ`. -/
theorem transferSection_comp_positiveEndChart (q : Puncture) (β : ℝ × ℝ → ℝ) {ξ : ℝ × ℝ → V}
    (hξ : ξ ∈ ConformalSobolev.testSection V thricePuncturedSphereReal) :
    (positiveEndBandChart q).transferSection β (ξ ∘ positiveEndChart q) = fun z ↦ β z • ξ z := by
  funext z
  by_cases hzc : z = (positiveEndBandChart q).center
  · -- The center of the end is a puncture, where `ξ` vanishes.
    have hz : z ∉ tsupport ξ := fun h ↦ by
      have := (ConformalSobolev.mem_testSection_iff.1 hξ).2.2 h
      exact ne_endCenter (mem_thricePuncturedSphereReal_iff.1 this) q
        (not_not.1 (mt ne_positiveEndBandChart_center_iff.2 (not_not.2 hzc)))
    rw [hzc, ConformalBandChart.transferSection_center, ← hzc, image_eq_zero_of_notMem_tsupport hz,
      smul_zero]
  · rw [(positiveEndBandChart q).transferSection_of_ne β _ hzc, comp_apply,
      ← positiveEndBandChart_chart, (positiveEndBandChart q).chart_bandCoord hzc]

/-- **Transfer after restriction is multiplication by the cutoff.** For a `C²` cutoff `β` accepted
by the transfer along the end chart of `q` (`TauCeti.Floer.transfer_positiveEndBandChart_mem_H1`),
reading an element `x` of `W^{1,2}_0(S, V)` along the chart and transferring it back with `β` gives
the product of `x` with `β` (`TauCeti.ConformalSobolev.cutoffL`). -/
theorem transfer_endRestrict (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B)
    (x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) :
    (positiveEndBandChart q).transfer cylindricalWeight β
        (endRestrict q (x : Lp (V × V × V) 2 _)) =
      (ConformalSobolev.cutoffL isWeight_cylindricalWeight hβ
        (fun _ hz ↦ (abs_le_and_norm_fderiv_le_of_transfer_bound q hB hz).1)
        (fun _ hz ↦ (abs_le_and_norm_fderiv_le_of_transfer_bound q hB hz).2) x :
          Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) := by
  have hN := memLp_transferCoeff_positiveEndBandChart (V := V) q (hβ.of_le one_le_two) hβS hB
  have hcut := fun z (hz : z ∈ thricePuncturedSphereReal) ↦
    abs_le_and_norm_fderiv_le_of_transfer_bound q hB hz
  rw [ConformalSobolev.coe_cutoffL]
  refine ConformalSobolev.H1_subset_of_isClosed (V := V)
    (S := {f | (positiveEndBandChart q).transfer cylindricalWeight β (endRestrict q f) =
      jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ConformalSobolev.cutoffCoeff V cylindricalWeight β) f})
    (isClosed_eq
      (((positiveEndBandChart q).transfer cylindricalWeight β).comp (endRestrict q)).continuous
      (jetOperator 2 _ _).continuous) ?_ x.property
  intro g hg
  obtain ⟨ξ, hξ, hg⟩ := ConformalSobolev.mem_jetSubmodule_iff.1 hg
  refine Lp.ext ?_
  obtain ⟨hξ2, hξp, -⟩ :=
    CylinderSobolev.mem_testSection_iff.1 (comp_positiveEndChart_mem_testSection q hξ)
  have h₁ := (positiveEndBandChart q).transfer_jetLp_ae_eq (hβ.of_le one_le_two) hN
    ⟨_, comp_positiveEndChart_mem_testSection q hξ⟩ fun z hz ↦ by
      rw [positiveEndBandChart_bandCoord]
      exact (contDiffAt_comp_endBandCoord q hξ2 hξp
        (ne_positiveEndBandChart_center_iff.1 hz)).differentiableAt two_ne_zero
  rw [Subtype.coe_mk, transferSection_comp_positiveEndChart q β hξ] at h₁
  rw [endRestrict_eq_jetLp q hξ hg]
  exact h₁.trans (ConformalSobolev.jetOperator_cutoffCoeff_ae_eq isWeight_cylindricalWeight hβ
    (fun z hz ↦ (hcut z hz).1) (fun z hz ↦ (hcut z hz).2) hξ hg).symm

end TransferRestrict

end TauCeti.Floer
