/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Restriction
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# A conformal band chart onto a punctured plane identifies the Sobolev spaces

Let `Φ` be a conformal band chart of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`), with
chart `φ`, conformal scale `r` and center `c`, and let `ρ` be a weight on `U`. The transfer along
`Φ` with a cutoff (`TauCeti.ConformalBandChart.transfer`) moves sections of the cylinder
`ℝ × S¹` to `U`, and the restriction with a cutoff (`TauCeti.ConformalBandChart.restrict`) reads
sections of `U` back on the cylinder. With the constant cutoff `1` on both sides they are mutually
inverse on `L²` jets as soon as `r √ρ` read along the chart never vanishes
(`TauCeti.ConformalBandChart.restrict_transfer_one`,
`TauCeti.ConformalBandChart.transfer_restrict_one`): on jets, the restriction with the cutoff `1`
undoes the transfer with the cutoff `1`
(`TauCeti.ConformalBandChart.restrictCoeff_one_transferCoeff_one_apply`), and conversely
(`TauCeti.ConformalBandChart.transferCoeff_one_restrictCoeff_one_apply`).

Both are bounded operators between `W^{1,2}(ℝ × S¹, V)` and `W^{1,2}_0(U, V)` when `U` is the whole
plane with the center removed (up to the center itself), `r √ρ ≥ c > 0` on the whole cylinder and
the chart leaves every compact subset of `U` as `|s| → ∞`, the situation in which the restriction
needs no cutoff. This is the case of a plane with one puncture, such as `ℂ ∖ {1}` with the
cylindrical weight `|w - 1|⁻²` near the puncture and `|w|⁻²` near infinity, read through the
cylinder coordinates of the puncture: both ends of the cylinder are ends of the punctured plane,
and nothing of `U` is left over. Then the transfer is an isomorphism

`W^{1,2}(ℝ × S¹, V) ≃ W^{1,2}_0(U, V)`

(`TauCeti.ConformalBandChart.h1Equiv`), with inverse the restriction. A first-order operator on
`U` with an essentially bounded coefficient field `M` on conformal jets is therefore conjugate,
through this isomorphism and the `L²` isometry of the chart, to the first-order operator on the
cylinder with the coefficient field `ζ ↦ M(φ(ζ)) ∘ T(ζ)`, for the jet coefficient `T` of the
transfer (`TauCeti.ConformalBandChart.jetOperator_comp_subtypeL_eq`). The two have the same
kernel up to isomorphism and the same cokernel, so one is Fredholm exactly when the other is
(`TauCeti.ConformalBandChart.isFredholm_jetOperator_comp_subtypeL_iff`), with the same index
(`TauCeti.ConformalBandChart.index_jetOperator_comp_subtypeL_eq`). Operators on a punctured plane
are thereby reduced to operators on the cylinder, whose Fredholm theory is governed by their
asymptotic operators at the two ends.

## Main definitions

* `TauCeti.ConformalBandChart.h1Equiv`: the transfer with the cutoff `1` as an isomorphism from
  `W^{1,2}(ℝ × S¹, V)` onto `W^{1,2}_0(U, V)`, with inverse the restriction with the cutoff `1`.

## Main results

* `TauCeti.ConformalBandChart.restrict_transfer_one`,
  `TauCeti.ConformalBandChart.transfer_restrict_one`: the transfer and the restriction with the
  cutoff `1` are mutually inverse on `L²` jets.
* `TauCeti.ConformalBandChart.jetOperator_comp_subtypeL_eq`: a first-order operator on `U` is
  conjugate to the first-order operator on the cylinder read through the chart.
* `TauCeti.ConformalBandChart.isFredholm_jetOperator_comp_subtypeL_iff`,
  `TauCeti.ConformalBandChart.index_jetOperator_comp_subtypeL_eq`: the two operators are Fredholm
  together, with the same index.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on punctured Riemann surfaces with cylindrical ends.
-/

public section

noncomputable section

open Set Function MeasureTheory
open scoped ENNReal

namespace TauCeti

namespace ConformalBandChart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {U : Set (ℝ × ℝ)}
  (Φ : ConformalBandChart U) {ρ : ℝ × ℝ → ℝ}

/-! ### The transfer and the restriction with the cutoff `1` are inverse -/

/-- **The restriction inverts the transfer on jets** for the cutoff `1`: where `r √ρ ≠ 0`, a jet of
the cylinder transferred to `U` and read back along the chart, both with the cutoff `1`, is the jet
itself. This is the converse of
`TauCeti.ConformalBandChart.transferCoeff_one_restrictCoeff_one_apply`. -/
theorem restrictCoeff_one_transferCoeff_one_apply {ζ : ℝ × ℝ}
    (hk : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≠ 0) (v : V × V × V) :
    Φ.restrictCoeff ρ (fun _ ↦ 1) ζ (Φ.transferCoeff ρ (fun _ ↦ 1) ζ v) = v := by
  have hr : Φ.scale ζ ≠ 0 := (Φ.scale_pos ζ).ne'
  -- `(a, b) / r` is a unit vector.
  have hab : (fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ *
        ((fderiv ℝ Φ.chart ζ (1, 0)).1 / Φ.scale ζ) +
      (fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ *
        ((fderiv ℝ Φ.chart ζ (1, 0)).2 / Φ.scale ζ) = 1 := by
    field_simp
    linarith [Φ.sq_scale ζ]
  rw [transferCoeff_apply, restrictCoeff_apply]
  simp only [fderiv_const_apply, zero_apply, mul_zero, zero_smul, zero_add, mul_one, one_mul,
    deriv_const']
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [smul_smul]
    rw [show (Φ.scale ζ * √(ρ (Φ.chart ζ)))⁻¹ * (Φ.scale ζ * √(ρ (Φ.chart ζ))) = 1 from
      inv_mul_cancel₀ hk, one_smul]
  -- The derivative components are rotated by the unit vector `(a, b) / r` and rotated back.
  all_goals
    simp only [smul_add, smul_sub, smul_smul]
    match_scalars
    all_goals first | ring1 | linear_combination hab

variable {Φ}

/-- **The restriction inverts the transfer** for the cutoff `1`: if `r √ρ` read along the chart
never vanishes, an `L²` jet of the strip transferred to `U` and read back along the chart, both
with the cutoff `1`, is the jet itself. -/
theorem restrict_transfer_one (hk : ∀ ζ, Φ.scale ζ * √(ρ (Φ.chart ζ)) ≠ 0)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (hR : MemLp (Φ.restrictCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (f : Lp (V × V × V) 2 StripSobolev.stripMeasure) :
    Φ.restrict ρ (fun _ ↦ 1) (Φ.transfer ρ (fun _ ↦ 1) f) = f := by
  rw [restrict_apply, transfer_apply, LinearIsometryEquiv.symm_apply_apply,
    ← ContinuousLinearMap.comp_apply, jetOperator_comp_jetOperator hR hN,
    show (fun ζ ↦ (Φ.restrictCoeff ρ (fun _ ↦ 1) ζ).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)) =
      fun _ ↦ ContinuousLinearMap.id ℝ (V × V × V) from
      funext fun ζ ↦ ContinuousLinearMap.ext (Φ.restrictCoeff_one_transferCoeff_one_apply (hk ζ)),
    jetOperator_id, ContinuousLinearMap.id_apply]

/-- **The transfer inverts the restriction** for the cutoff `1`: if `r √ρ` read along the chart
never vanishes, an `L²` jet of `U` read along the chart and transferred back, both with the cutoff
`1`, is the jet itself. -/
theorem transfer_restrict_one (hk : ∀ ζ, Φ.scale ζ * √(ρ (Φ.chart ζ)) ≠ 0)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (hR : MemLp (Φ.restrictCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (g : Lp (V × V × V) 2 (volume.restrict U)) :
    Φ.transfer ρ (fun _ ↦ 1) (Φ.restrict ρ (fun _ ↦ 1) g) = g := by
  rw [transfer_apply, restrict_apply, ← ContinuousLinearMap.comp_apply,
    jetOperator_comp_jetOperator hN hR,
    show (fun ζ ↦ (Φ.transferCoeff ρ (fun _ ↦ 1) ζ).comp (Φ.restrictCoeff ρ (fun _ ↦ 1) ζ)) =
      fun _ ↦ ContinuousLinearMap.id ℝ (V × V × V) from
      funext fun ζ ↦ ContinuousLinearMap.ext (Φ.transferCoeff_one_restrictCoeff_one_apply (hk ζ)),
    jetOperator_id, ContinuousLinearMap.id_apply, LinearIsometryEquiv.apply_symm_apply]

/-! ### The isomorphism of Sobolev spaces -/

variable {c : ℝ}

/-- The coefficient field of the restriction with the cutoff `1` is essentially bounded when
`r √ρ ≥ c > 0` on the whole cylinder. -/
theorem memLp_restrictCoeff_one (hρ : Measurable ρ) (hc : 0 < c)
    (hrc : ∀ ζ, c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    MemLp (Φ.restrictCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure :=
  Φ.memLp_restrictCoeff hρ contDiff_const hc (fun ζ _ ↦ hrc ζ) (B := 1) (fun _ ↦ by simp)
    (fun _ ↦ by simp)

variable (Φ) in
/-- **The transfer along a conformal band chart onto a punctured plane is an isomorphism of
Sobolev spaces.** Suppose that `U` contains every point of the plane other than the center, that
the band coordinates read `C²` sections of the cylinder of period one in the angular coordinate as
`C²` maps away from the center, that the jet coefficient of the transfer with the cutoff `1` is
essentially bounded, that the chart is `C²` and leaves every compact subset of `U` as `|s| → ∞`,
and that `r √ρ ≥ c > 0` on the whole cylinder for a measurable weight `ρ`. Then the transfer with
the cutoff `1` is an isomorphism from `W^{1,2}(ℝ × S¹, V)` onto `W^{1,2}_0(U, V)`, with inverse the
restriction with the cutoff `1`. -/
def h1Equiv
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hU : ∀ z, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ, c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))) :
    CylinderSobolev.H1 V ≃L[ℝ] ConformalSobolev.H1 V U ρ :=
  have hk (ζ : ℝ × ℝ) : Φ.scale ζ * √(ρ (Φ.chart ζ)) ≠ 0 := (hc.trans_le (hrc ζ)).ne'
  have hR := memLp_restrictCoeff_one (V := V) (Φ := Φ) hρ hc hrc
  ContinuousLinearEquiv.ofContinuousLinearMap
    (Φ.transferH1 (β := fun _ ↦ 1) hψ contDiff_const (fun z _ hz ↦ hU z hz) hN)
    (Φ.restrictH1 (χ := fun _ ↦ 1) hρ hφ contDiff_const
      (fun K hK hKc ↦ (hend K hK hKc).imp fun _ h ζ hζ ↦ Or.inr (h ζ hζ)) hc
      (fun ζ _ ↦ hrc ζ) (B := 1) (fun _ ↦ by simp) (fun _ ↦ by simp))
    (ContinuousLinearMap.ext fun y ↦ Subtype.ext (by
      rw [ContinuousLinearMap.comp_apply, coe_transferH1, coe_restrictH1]
      exact transfer_restrict_one hk hN hR y))
    (ContinuousLinearMap.ext fun x ↦ Subtype.ext (by
      rw [ContinuousLinearMap.comp_apply, coe_restrictH1, coe_transferH1]
      exact restrict_transfer_one hk hN hR x))

section H1Equiv

variable
    {hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z}
    {hU : ∀ z, z ≠ Φ.center → z ∈ U}
    {hN : MemLp (Φ.transferCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure}
    {hρ : Measurable ρ} {hφ : ContDiff ℝ 2 Φ.chart}
    {hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → Φ.chart ζ ∉ K}
    {hc : 0 < c} {hrc : ∀ ζ, c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ))}

/-- As an `L²` jet, the isomorphism of Sobolev spaces is the transfer with the cutoff `1`. -/
@[simp]
theorem coe_h1Equiv (x : CylinderSobolev.H1 V) :
    (Φ.h1Equiv hψ hU hN hρ hφ hend hc hrc x : Lp (V × V × V) 2 (volume.restrict U)) =
      Φ.transfer ρ (fun _ ↦ 1) (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  Φ.coe_transferH1 hψ contDiff_const _ hN x

/-- As an `L²` jet, the inverse of the isomorphism of Sobolev spaces is the restriction with the
cutoff `1`. -/
@[simp]
theorem coe_h1Equiv_symm (y : ConformalSobolev.H1 V U ρ) :
    ((Φ.h1Equiv hψ hU hN hρ hφ hend hc hrc).symm y :
        Lp (V × V × V) 2 StripSobolev.stripMeasure) =
      Φ.restrict ρ (fun _ ↦ 1) (y : Lp (V × V × V) 2 (volume.restrict U)) :=
  Φ.coe_restrictH1 hρ hφ contDiff_const _ hc _ (B := 1) (fun _ ↦ by simp) (fun _ ↦ by simp) y

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  {M : ℝ × ℝ → V × V × V →L[ℝ] W}

/-- **First-order operators on a punctured plane are operators on the cylinder.** A first-order
operator on `U` with an essentially bounded coefficient field `M` on conformal jets, restricted to
`W^{1,2}_0(U, V)`, is the first-order operator on the cylinder with the coefficient field
`ζ ↦ M(φ(ζ)) ∘ T(ζ)`, for the jet coefficient `T` of the transfer with the cutoff `1`, restricted
to `W^{1,2}(ℝ × S¹, V)`, read through the isomorphism `TauCeti.ConformalBandChart.h1Equiv` of
Sobolev spaces and the `L²` isometry `TauCeti.ConformalBandChart.lpEquiv` of the chart. -/
theorem jetOperator_comp_subtypeL_eq (hM : MemLp M ∞ (volume.restrict U)) :
    (jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL =
      ((Φ.lpEquiv (W := W)).toContinuousLinearEquiv : Lp W 2 StripSobolev.stripMeasure →L[ℝ] _).comp
        (((jetOperator 2 StripSobolev.stripMeasure
            fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).comp
          ((Φ.h1Equiv hψ hU hN hρ hφ hend hc hrc).symm : ConformalSobolev.H1 V U ρ →L[ℝ] _)) := by
  ext1 y
  obtain ⟨x, rfl⟩ := (Φ.h1Equiv hψ hU hN hρ hφ hend hc hrc).surjective y
  simp only [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, coe_h1Equiv]
  exact Φ.jetOperator_transfer hN hM _

/-- **First-order operators on a punctured plane and on the cylinder are Fredholm together.**
Under the hypotheses of `TauCeti.ConformalBandChart.h1Equiv`, a first-order operator on
`W^{1,2}_0(U, V)` with an essentially bounded coefficient field `M` on conformal jets is Fredholm
exactly when the first-order operator on `W^{1,2}(ℝ × S¹, V)` with the coefficient field
`ζ ↦ M(φ(ζ)) ∘ T(ζ)` read through the chart is. -/
theorem isFredholm_jetOperator_comp_subtypeL_iff
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hU : ∀ z, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ, c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hM : MemLp M ∞ (volume.restrict U)) :
    ((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL).IsFredholm ↔
      ((jetOperator 2 StripSobolev.stripMeasure
          fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)).comp
        (CylinderSobolev.H1 V).subtypeL).IsFredholm := by
  rw [jetOperator_comp_subtypeL_eq (hψ := hψ) (hU := hU) (hN := hN) (hρ := hρ) (hφ := hφ)
    (hend := hend) (hc := hc) (hrc := hrc) hM, ContinuousLinearMap.isFredholm_equiv_comp,
    ContinuousLinearMap.isFredholm_comp_equiv]

/-- **First-order operators on a punctured plane and on the cylinder have the same index.** Under
the hypotheses of `TauCeti.ConformalBandChart.h1Equiv`, a first-order operator on
`W^{1,2}_0(U, V)` with an essentially bounded coefficient field `M` on conformal jets has the index
of the first-order operator on `W^{1,2}(ℝ × S¹, V)` with the coefficient field
`ζ ↦ M(φ(ζ)) ∘ T(ζ)` read through the chart. -/
theorem index_jetOperator_comp_subtypeL_eq
    (hψ : ∀ ξ : ℝ × ℝ → V, ContDiff ℝ 2 ξ → (∀ s t, ξ (s, t + 1) = ξ (s, t)) →
      ∀ z, z ≠ Φ.center → ContDiffAt ℝ 2 (ξ ∘ Φ.bandCoord) z)
    (hU : ∀ z, z ≠ Φ.center → z ∈ U)
    (hN : MemLp (Φ.transferCoeff (V := V) ρ (fun _ ↦ 1)) ∞ StripSobolev.stripMeasure)
    (hρ : Measurable ρ) (hφ : ContDiff ℝ 2 Φ.chart)
    (hend : ∀ K ⊆ U, IsCompact K → ∃ N, ∀ ζ : ℝ × ℝ, N ≤ |ζ.1| → Φ.chart ζ ∉ K)
    (hc : 0 < c) (hrc : ∀ ζ, c ≤ Φ.scale ζ * √(ρ (Φ.chart ζ)))
    (hM : MemLp M ∞ (volume.restrict U)) :
    ((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL).index =
      ((jetOperator 2 StripSobolev.stripMeasure
          fun ζ ↦ (M (Φ.chart ζ)).comp (Φ.transferCoeff ρ (fun _ ↦ 1) ζ)).comp
        (CylinderSobolev.H1 V).subtypeL).index := by
  rw [jetOperator_comp_subtypeL_eq (hψ := hψ) (hU := hU) (hN := hN) (hρ := hρ) (hφ := hφ)
    (hend := hend) (hc := hc) (hrc := hrc) hM, ContinuousLinearMap.index_equiv_comp,
    ContinuousLinearMap.index_comp_equiv]

end H1Equiv

end ConformalBandChart

end TauCeti
