/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
public import TauCeti.Analysis.Sobolev.Conformal.Cutoff
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Transfer

/-!
# Reading sections of the pair of pants along an end chart

The linearized Floer operator on the pair of pants `S = ℂ ∖ {0, 1}` is realized on the Sobolev
space `W^{1,2}_0(S, V)` of the cylindrical metric (`TauCeti.ConformalSobolev.H1 V S ρ` for the
cylindrical weight `ρ = TauCeti.Floer.cylindricalWeight`), and the operators of the cylinders glued
into its ends on `W^{1,2}(ℝ × S¹, V)` (`TauCeti.CylinderSobolev.H1`). The transfer along an end
chart (`TauCeti.ConformalBandChart.transfer`) moves sections of the cylinder to `S`. This file
constructs the map in the other direction: a section `ξ` of `S` is read in the positive end chart
`φ'_q` of an end `q` (`TauCeti.Floer.positiveEndChart`) as the section `ξ ∘ φ'_q` of the cylinder.
It is the restriction along a conformal band chart (`TauCeti.ConformalBandChart.restrictH1`) for
the end chart and the constant cutoff `1`.

* **The constant cutoff is admissible.** The chart `φ'_q` maps the band `ℝ × [0, 1)` onto the
  plane with the center `c_q` of the end removed, the distance to `c_q` being `|b_q| exp (∓2πs)`.
  A compact subset of `S` lies at a positive distance from `c_q` and is bounded, so `φ'_q` misses
  it for `|s|` large
  (`TauCeti.Floer.exists_forall_le_abs_positiveEndBandChart_chart_notMem`). No cutoff is needed:
  the band covers all of `S`, the other punctures included. Since the cylindrical weight is
  at least `|w - c_q|⁻²` and the conformal scale is `r = 2π |w - c_q|`, the weighted conformal
  scale `r √ρ` is at least `2π` everywhere
  (`TauCeti.Floer.two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight`).
* **The restriction.** Hence the restriction along the end chart with the cutoff `1` is the
  bounded operator `TauCeti.Floer.endRestrictL` from `W^{1,2}_0(S, V)` to `W^{1,2}(ℝ × S¹, V)`, of
  norm at most `1 / (2π) + 2 ≤ 3` (`TauCeti.Floer.norm_endRestrictL_apply_le`). On the conformal jet
  of a test section `ξ` of `S` it is the jet of `ξ ∘ φ'_q`
  (`TauCeti.ConformalBandChart.restrict_jet_ae_eq`), and beyond the height `T + 1` the transfer
  with the end cutoff at the height `T` inverts it on jets
  (`TauCeti.Floer.transferCoeff_endCutoff_restrictCoeff_one_of_add_one_le`).
* **Transfer after restriction.** Reading a section along the chart and transferring it back with a
  cutoff `β` is multiplication by `β`: on a test section, `β · ((ξ ∘ φ'_q) ∘ ψ) = β ξ` for the
  inverse `ψ` of the chart. So for the cutoffs accepted by the transfer
  (`TauCeti.Floer.transfer_positiveEndBandChart_mem_H1`), the transfer of the restriction of an
  element `x` of `W^{1,2}_0(S, V)` is the product of `x` with `β`
  (`TauCeti.ConformalSobolev.cutoffL`), in `TauCeti.Floer.transfer_endRestrictL`. The bounds on `β`
  required by the transfer give those required by the cutoff
  (`TauCeti.Floer.abs_le_and_norm_fderiv_le_of_transfer_bound`).

The restriction is the cutting operation of linear gluing at an end of the pair of pants. An
element of the kernel of an operator glued from a pair of pants and a cylinder along a long neck is
cut into a piece on `S`, multiplied by a cutoff vanishing far out on the end, and a piece on the
cylinder, multiplied by the complementary cutoff and read along the end chart. For cutoffs
`β₁ + β₂ = 1` with `β₂` accepted by the transfer, `TauCeti.ConformalSobolev.cutoffL_add_cutoffL`
and `TauCeti.Floer.transfer_endRestrictL` show that every element `x` of `W^{1,2}_0(S, V)` is the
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

/-! ### The end chart as a chart for the restriction -/

section Chart

/-- The product `r √ρ(w)` of the conformal scale of the end chart at `ζ` and the square root of the
cylindrical weight at `w = φ'_q(ζ)` is at least `2π`. -/
theorem two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight (q : Puncture)
    (ζ : ℝ × ℝ) :
    2 * π ≤ (positiveEndBandChart q).scale ζ *
      √(cylindricalWeight ((positiveEndBandChart q).chart ζ)) := by
  set d := ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖
  have hd : 0 < d := norm_pos_iff.2 (sub_ne_zero.2
    (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  have hρ := inv_norm_sub_endCenter_le_sqrt_cylindricalWeight q (positiveEndChart q ζ)
  rw [positiveEndBandChart_scale, positiveEndBandChart_chart, positiveEndChartScale_apply]
  calc 2 * π = 2 * π * d * d⁻¹ := by field_simp
    _ ≤ 2 * π * d * √(cylindricalWeight (positiveEndChart q ζ)) :=
      mul_le_mul_of_nonneg_left hρ (by positivity)

/-- The coefficient field of the restriction along the end chart with the cutoff `1` has norm at
most `1 / (2π) + 2 ≤ 3`. -/
theorem norm_restrictCoeff_one_positiveEndBandChart_le (q : Puncture) (ζ : ℝ × ℝ) :
    ‖(positiveEndBandChart q).restrictCoeff (V := V) cylindricalWeight (fun _ ↦ 1) ζ‖ ≤ 3 := by
  refine ((positiveEndBandChart q).norm_restrictCoeff_le two_pi_pos
    (fun ζ _ ↦ two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) (B := 1)
    (fun _ ↦ abs_one.le) (fun _ ↦ by simp) ζ).trans ?_
  have h2 : (2 * π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [two_le_pi])
  linarith

/-- The coefficient field of the restriction along the end chart with the cutoff `1` is essentially
bounded. -/
theorem memLp_restrictCoeff_one_positiveEndBandChart (q : Puncture) :
    MemLp ((positiveEndBandChart q).restrictCoeff (V := V) cylindricalWeight (fun _ ↦ 1)) ∞
      StripSobolev.stripMeasure :=
  (positiveEndBandChart q).memLp_restrictCoeff measurable_cylindricalWeight contDiff_const
    two_pi_pos (fun ζ _ ↦ two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
    (B := 1) (fun _ ↦ abs_one.le) (fun _ ↦ by simp)

/-- **The far-end transfer inverts the restriction on jets.** Beyond the height `T + 1`, a
conformal jet read along the end chart with the cutoff `1` and transferred back with the end cutoff
at the height `T` is the jet itself. -/
theorem transferCoeff_endCutoff_restrictCoeff_one_of_add_one_le {q : Puncture} {T : ℝ}
    {ζ : ℝ × ℝ} (hζ : T + 1 ≤ ζ.1) (v : V × V × V) :
    (positiveEndBandChart q).transferCoeff cylindricalWeight (endCutoff q T) ζ
      ((positiveEndBandChart q).restrictCoeff cylindricalWeight (fun _ ↦ 1) ζ v) = v := by
  rw [transferCoeff_endCutoff_of_add_one_le hζ]
  exact (positiveEndBandChart q).transferCoeff_one_restrictCoeff_one_apply
    (two_pi_pos.trans_le
      (two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)).ne' v

end Chart

/-! ### The restriction -/

section Restriction

/-- **The restriction along an end chart** as a bounded operator from `W^{1,2}_0(S, V)` to
`W^{1,2}(ℝ × S¹, V)`: an element of `W^{1,2}_0(S, V)` read in the positive end chart of `q`, the
restriction along a conformal band chart (`TauCeti.ConformalBandChart.restrictH1`) with the cutoff
`1`. On the conformal jet of a test section `ξ` of `S` it is the jet of `ξ ∘ φ'_q`
(`TauCeti.ConformalBandChart.restrict_jet_ae_eq`). -/
def endRestrictL (q : Puncture) :
    ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ] CylinderSobolev.H1 V :=
  (positiveEndBandChart q).restrictH1 measurable_cylindricalWeight
    ((positiveEndBandChart_chart q).symm ▸ contDiff_positiveEndChart q 2) contDiff_const
    (fun _ hKS hK ↦ (exists_forall_le_abs_positiveEndBandChart_chart_notMem q hKS hK).imp
      fun _ hN ζ hζ ↦ Or.inr (hN ζ hζ))
    two_pi_pos (fun ζ _ ↦ two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ)
    (B := 1) (fun _ ↦ abs_one.le) (fun _ ↦ by simp)

/-- As an `L²` jet, `endRestrictL` is the restriction along the end chart with the cutoff `1`. -/
@[simp]
theorem coe_endRestrictL (q : Puncture)
    (x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) :
    (endRestrictL q x : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
      (positiveEndBandChart q).restrict cylindricalWeight (fun _ ↦ 1)
        (x : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) :=
  (positiveEndBandChart q).coe_restrictH1 _ _ _ _ _ _ _ _ x

/-- The restriction along an end chart has norm at most `3`. -/
theorem norm_endRestrictL_apply_le (q : Puncture)
    (x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) :
    ‖endRestrictL q x‖ ≤ 3 * ‖x‖ := by
  have h := norm_jetOperator_apply_le (memLp_restrictCoeff_one_positiveEndBandChart (V := V) q)
    (ae_of_all _ (norm_restrictCoeff_one_positiveEndBandChart_le q))
    ((positiveEndBandChart q).lpEquiv.symm
      (x : Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)))
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← Submodule.norm_coe, coe_endRestrictL, ConformalBandChart.restrict_apply,
    ← Submodule.norm_coe x]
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
theorem transfer_endRestrictL (q : Puncture) {β : ℝ × ℝ → ℝ} (hβ : ContDiff ℝ 2 β)
    (hβS : ∀ z ∈ tsupport β, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      z ∈ thricePuncturedSphereReal)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ q.endCenter →
      |β z| ≤ B ∧ ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ *
        (√(cylindricalWeight z) * |β z|) ≤ B ∧
        ‖Complex.equivRealProdCLM.symm z - q.endCenter‖ * ‖fderiv ℝ β z‖ ≤ B)
    (x : ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight) :
    (positiveEndBandChart q).transfer cylindricalWeight β
        (endRestrictL q x : Lp (V × V × V) 2 StripSobolev.stripMeasure) =
      (ConformalSobolev.cutoffL isWeight_cylindricalWeight hβ
        (fun _ hz ↦ (abs_le_and_norm_fderiv_le_of_transfer_bound q hB hz).1)
        (fun _ hz ↦ (abs_le_and_norm_fderiv_le_of_transfer_bound q hB hz).2) x :
          Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) := by
  have hN := memLp_transferCoeff_positiveEndBandChart (V := V) q (hβ.of_le one_le_two) hβS hB
  have hcut := fun z (hz : z ∈ thricePuncturedSphereReal) ↦
    abs_le_and_norm_fderiv_le_of_transfer_bound q hB hz
  set Φ := positiveEndBandChart q
  rw [ConformalSobolev.coe_cutoffL, coe_endRestrictL]
  refine ConformalSobolev.H1_subset_of_isClosed (V := V)
    (S := {f | Φ.transfer cylindricalWeight β (Φ.restrict cylindricalWeight (fun _ ↦ 1) f) =
      jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ConformalSobolev.cutoffCoeff V cylindricalWeight β) f})
    (isClosed_eq ((Φ.transfer cylindricalWeight β).comp
      (Φ.restrict cylindricalWeight (fun _ ↦ 1))).continuous
      (jetOperator 2 _ _).continuous) ?_ x.property
  intro g hg
  obtain ⟨ξ, hξ, hg⟩ := ConformalSobolev.mem_jetSubmodule_iff.1 hg
  refine Lp.ext ?_
  -- Read along the end chart with the cutoff `1`, the test section `ξ` is `ξ ∘ φ'_q`.
  have hξφ : ξ ∘ positiveEndChart q ∈ CylinderSobolev.testSection V := by
    have h := Φ.smul_comp_chart_mem_testSection
      ((positiveEndBandChart_chart q).symm ▸ contDiff_positiveEndChart q 2)
      (contDiff_const (c := (1 : ℝ)))
      (fun _ hKS hK ↦ (exists_forall_le_abs_positiveEndBandChart_chart_notMem q hKS hK).imp
        fun _ hN ζ hζ ↦ Or.inr (hN ζ hζ)) hξ
    simpa only [one_smul, Φ, positiveEndBandChart_chart, Function.comp_def] using h
  have hR : Φ.restrict cylindricalWeight (fun _ ↦ 1) g =
      StripSobolev.jetLp 2 (CylinderSobolev.testSection V) ⟨_, hξφ⟩ := by
    refine Lp.ext ((Φ.restrict_jet_ae_eq measurable_cylindricalWeight contDiff_const two_pi_pos
      (fun ζ _ ↦ two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight q ζ) (B := 1)
      (fun _ ↦ abs_one.le) (fun _ ↦ by simp) hξ hg).trans ?_)
    simp only [one_smul, Φ, positiveEndBandChart_chart]
    exact (StripSobolev.coeFn_jetLp 2 (S := CylinderSobolev.testSection V) ⟨_, hξφ⟩).symm
  obtain ⟨hξ2, hξp, -⟩ := CylinderSobolev.mem_testSection_iff.1 hξφ
  have h₁ := Φ.transfer_jetLp_ae_eq (hβ.of_le one_le_two) hN ⟨_, hξφ⟩ fun z hz ↦ by
      rw [positiveEndBandChart_bandCoord]
      exact (contDiffAt_comp_endBandCoord q hξ2 hξp
        (ne_positiveEndBandChart_center_iff.1 hz)).differentiableAt two_ne_zero
  rw [Subtype.coe_mk, transferSection_comp_positiveEndChart q β hξ] at h₁
  rw [hR]
  exact h₁.trans (ConformalSobolev.jetOperator_cutoffCoeff_ae_eq isWeight_cylindricalWeight hβ
    (fun z hz ↦ (hcut z hz).1) (fun z hz ↦ (hcut z hz).2) hξ hg).symm

end TransferRestrict

end TauCeti.Floer
