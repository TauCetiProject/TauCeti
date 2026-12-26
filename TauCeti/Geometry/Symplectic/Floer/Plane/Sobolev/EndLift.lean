/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator
public import TauCeti.Analysis.Sobolev.Strip.Jet
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Analysis.Sobolev.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Plane.Linearization
import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.BandChart
import TauCeti.Geometry.Symplectic.JHolomorphic.RealChart

/-!
# The linearized operator of a PSS plane read in the end lift

The linearized Floer operator `D_u` of a PSS plane acts on `W^{1,2}(ℂ, V)` through its coefficient
field `M` on the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of the cylindrical weight `ρ` of the plane
(`TauCeti.SymplecticForm.floerConformalJetCoeff`). Transferring sections of the cylinder to the
plane along the end lift `φ(s, t) = exp (2π (s + i t))` of the positive plane
(`TauCeti.Floer.PSSPlane.endLiftBandChart`) turns `D_u` into the first-order operator on the strip
whose coefficient field at `ζ` is `M(φ(ζ))` composed with the jet coefficient of the transfer
(`TauCeti.ConformalBandChart.transferCoeff`). This file identifies that coefficient field on the
end with the linearized operator of the end datum `H(t) dt` along `u ∘ φ`, followed by a pointwise
rotation. This is how the operator of a plane is compared with the operators of the cylinders glued
into its end.

* **The rotation of the end lift.** The derivative of `φ` at `(s, t)` maps the unit longitudinal
  vector to `r (cos (2π t), sin (2π t))`, for the conformal scale `r` of `φ`
  (`TauCeti.Floer.PSSPlane.fderiv_realChart_positive_one_zero`). For an almost complex structure
  `J`, the rotation `cos (2π t) + sin (2π t) J` (`TauCeti.Floer.PSSPlane.endRotation`) is
  `r⁻¹ (a + b J)` for `(a, b) = dφ (1, 0)`
  (`TauCeti.Floer.PSSPlane.endLiftScale_inv_smul_fderiv_realChart_positive`). It is the rotation
  of `J` by a unit vector (`TauCeti.AlmostComplexStructure.rotation`), so it is invertible, with
  inverse the rotation of `-J` (`TauCeti.AlmostComplexStructure.rotation_comp_rotation_neg`), has
  norm at most `1 + ‖J‖` and depends `1`-Lipschitz on `J`
  (`TauCeti.AlmostComplexStructure.norm_rotation_sub_rotation_le`). So composing an essentially
  bounded coefficient field with the rotation of a field of structures changes neither the
  Fredholm property nor the index of its jet operator
  (`TauCeti.Floer.PSSPlane.isFredholm_and_index_jetOperator_endRotation_comp`). The rotation of a
  fixed structure is essentially bounded (`TauCeti.Floer.PSSPlane.memLp_endRotation`).
* **The operator in the end lift.** Where the structures are `J_e(t)` and the perturbation is that
  of the plane, beyond the height `2` of the end, the coefficient field of `D_u` read through the
  transfer differs from the rotation of `J_e(t, u)` composed with the coefficient field of the
  linearized operator of the end datum along `u ∘ φ` by at most `(1 + ‖J_e‖)² ‖dJ_e‖` times the
  Floer operator of the end datum
  (`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`);
  where `u` solves the Floer equation the two agree. Since `φ` is holomorphic, the zeroth-order
  parts satisfy `C_end = a C - b J C - b (dJ(·)) F` off solutions (in the namespace
  `TauCeti.SymplecticForm`, `floerLinearizationCoeff_comp_realChart_cylindricalEndLift_eq_sub`), and
  `(a - b J)⁻¹` is `(a + b J) / r²`; the factor `r` of the transfer leaves `(a + b J) / r`, the
  rotation. This is the comparison along any conformal band chart
  (`TauCeti.SymplecticForm.norm_floerConformalJetCoeff_chart_comp_transferCoeff_sub_le`), for the
  end lift as a band chart (`TauCeti.Floer.PSSPlane.endLiftBandChart`).

The end lift is that of the positive plane. For the negative plane given by a Hamiltonian `H`,
whose datum read in this end lift is the datum of the positive plane for `-H(-t)`
(`TauCeti.Floer.PSSPlane.perturbation_negative`), the results apply to that reversed Hamiltonian.

## Main definitions

* `TauCeti.Floer.PSSPlane.endRotation J t`: the rotation `cos (2π t) + sin (2π t) J`.

## Main results

* `TauCeti.SymplecticForm.norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`: the
  linearized operator of the plane read in the end lift is the rotated operator of the end datum,
  up to the Floer operator.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on real Cauchy–Riemann operators on surfaces with cylindrical ends.
* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  perturbed planes of the PSS maps.
-/

public section

noncomputable section

open Set Function Real MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal

namespace TauCeti.Floer.PSSPlane

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The rotation of the end lift -/

/-- The **rotation of the end lift** at the angle `t`, for an almost complex structure `J`:
`cos (2π t) + sin (2π t) J`, the rotation of `J` by the unit vector `(cos (2π t), sin (2π t))`
(`TauCeti.AlmostComplexStructure.rotation`). The derivative of the end lift
`φ(s, t) = exp (2π (s + i t))` of the positive plane maps the unit longitudinal vector to
`r (cos (2π t), sin (2π t))`, for the conformal scale `r` of `φ`
(`TauCeti.Floer.PSSPlane.endLiftScale_inv_smul_fderiv_realChart_positive`), so this is
`r⁻¹ (a + b J)` for `(a, b) = dφ (1, 0)`: the rotation by which the linearized operator of the
plane, read along `φ`, differs from the linearized operator of the end datum. It is invertible,
with inverse the rotation of `-J` (`TauCeti.Floer.PSSPlane.endRotation_comp_endRotation_neg`,
`TauCeti.Floer.PSSPlane.endRotation_neg_comp_endRotation`). -/
@[expose] def endRotation (J : AlmostComplexStructure V) (t : ℝ) : V →L[ℝ] V :=
  J.rotation (Real.cos (2 * π * t), Real.sin (2 * π * t))

theorem endRotation_def (J : AlmostComplexStructure V) (t : ℝ) :
    endRotation J t = J.rotation (Real.cos (2 * π * t), Real.sin (2 * π * t)) :=
  (rfl)

@[simp]
theorem endRotation_apply (J : AlmostComplexStructure V) (t : ℝ) (v : V) :
    endRotation J t v = Real.cos (2 * π * t) • v + Real.sin (2 * π * t) • J v := by
  simp [endRotation_def]

/-- The rotation of the end lift for `J` has the right inverse the rotation for `-J`. -/
@[simp]
theorem endRotation_comp_endRotation_neg (J : AlmostComplexStructure V) (t : ℝ) :
    (endRotation J t).comp (endRotation (-J) t) = ContinuousLinearMap.id ℝ V := by
  rw [endRotation_def, endRotation_def]
  exact J.rotation_comp_rotation_neg (Real.cos_sq_add_sin_sq _)

/-- The rotation of the end lift for `J` has the left inverse the rotation for `-J`. -/
@[simp]
theorem endRotation_neg_comp_endRotation (J : AlmostComplexStructure V) (t : ℝ) :
    (endRotation (-J) t).comp (endRotation J t) = ContinuousLinearMap.id ℝ V := by
  rw [endRotation_def, endRotation_def]
  exact J.rotation_neg_comp_rotation (Real.cos_sq_add_sin_sq _)

/-- The rotation of the end lift for a fixed almost complex structure is essentially bounded on the
strip. -/
theorem memLp_endRotation (J : AlmostComplexStructure V) :
    MemLp (fun ζ : ℝ × ℝ ↦ endRotation J ζ.2) ∞ StripSobolev.stripMeasure := by
  refine CylinderSobolev.memLp_top_comp_snd (f := fun t ↦ endRotation J t) ?_
  simp only [endRotation_def, AlmostComplexStructure.rotation_def]
  fun_prop

/-- **Rotating by the end lift keeps a jet operator Fredholm of the same index.** For a field `L`
of almost complex structures on the cylinder, the rotation `cos (2π t) + sin (2π t) L(s, t)` of
the end lift is invertible, with inverse the rotation of `-L(s, t)`, so composing an essentially
bounded coefficient field with it changes neither the Fredholm property nor the index of its
operator on a space of jets mapped in by `ι`. -/
theorem isFredholm_and_index_jetOperator_endRotation_comp {p : ℝ≥0∞} [Fact (1 ≤ p)]
    {μ : Measure (ℝ × ℝ)} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {L : ℝ × ℝ → AlmostComplexStructure V} {N : ℝ × ℝ → V × V × V →L[ℝ] V}
    (hR : MemLp (fun ζ : ℝ × ℝ ↦ endRotation (L ζ) ζ.2) ∞ μ)
    (hR' : MemLp (fun ζ : ℝ × ℝ ↦ endRotation (-L ζ) ζ.2) ∞ μ) (hN : MemLp N ∞ μ)
    {ι : X →L[ℝ] Lp (V × V × V) p μ} (h : ((jetOperator p μ N).comp ι).IsFredholm) :
    ((jetOperator p μ fun ζ ↦ (endRotation (L ζ) ζ.2).comp (N ζ)).comp ι).IsFredholm ∧
      ((jetOperator p μ fun ζ ↦ (endRotation (L ζ) ζ.2).comp (N ζ)).comp ι).index =
        ((jetOperator p μ N).comp ι).index := by
  have h₁ : ∀ᵐ ζ ∂μ, (endRotation (L ζ) ζ.2).comp (endRotation (-L ζ) ζ.2) =
      ContinuousLinearMap.id ℝ V := .of_forall fun ζ ↦ endRotation_comp_endRotation_neg _ _
  have h₂ : ∀ᵐ ζ ∂μ, (endRotation (-L ζ) ζ.2).comp (endRotation (L ζ) ζ.2) =
      ContinuousLinearMap.id ℝ V := .of_forall fun ζ ↦ endRotation_neg_comp_endRotation _ _
  exact ⟨isFredholm_jetOperator_comp_comp hR hR' hN h₁ h₂ h,
    index_jetOperator_comp_comp hR hR' hN h₁ h₂ ι⟩

/-- **The rotation part of the end lift.** For `(a, b) = dφ (1, 0)` and the conformal scale `r` of
the end lift `φ` at `ζ = (s, t)`, the map `r⁻¹ (a + b J)` is the rotation of `J` at `t`. -/
theorem endLiftScale_inv_smul_fderiv_realChart_positive (J : AlmostComplexStructure V)
    (ζ : ℝ × ℝ) :
    (endLiftScale ζ)⁻¹ •
        ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 •
            ContinuousLinearMap.id ℝ V +
          (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 •
            J.toLinearMap.toContinuousLinearMap) =
      endRotation J ζ.2 := by
  have hr := (endLiftScale_pos ζ).ne'
  rw [fderiv_realChart_positive_one_zero, endRotation_def, AlmostComplexStructure.rotation_def,
    smul_add, smul_smul, smul_smul, inv_mul_cancel_left₀ hr, inv_mul_cancel_left₀ hr]

end TauCeti.Floer.PSSPlane

/-! ### The linearized operator of the plane in the end lift -/

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The Floer operator of the plane in the end lift.** Under the hypotheses of
`norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`, the conformal scale `r` of the end
lift at `ζ` times the Floer operator of the plane at `φ(ζ)` is at most `1 + ‖J_e‖` times the Floer
operator of the end datum along `f ∘ φ` at `ζ`. -/
private theorem endLiftScale_mul_norm_floerOperator_le (ω : SymplecticForm V) {H : ℝ → V → ℝ}
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {f : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hf : DifferentiableAt ℝ f (realChart positive.cylindricalEndLift ζ)) :
    endLiftScale ζ * ‖ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) f
        (realChart positive.cylindricalEndLift ζ)‖ ≤
      (1 + ‖(Je ζ.2
          (f (realChart positive.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) *
        ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (f ∘ realChart positive.cylindricalEndLift) ζ‖ := by
  have h := ω.det_mul_norm_floerOperator_sq_le_comp_realChart_cylindricalEndLift (p := positive)
    (Ks := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    hH hHs (by rwa [endSign_positive, one_mul]) hJ rfl rfl hf
  rw [← sq_endLiftScale, ← mul_pow] at h
  exact (pow_le_pow_iff_left₀ (mul_nonneg (endLiftScale_pos ζ).le (norm_nonneg _))
    (by positivity) two_ne_zero).1 h

/-- **The coefficient field of the plane in the end lift.** Let `ζ = (s, t)` with `s ≥ 2`, let the
structures at `φ(ζ)` be `J(φ(ζ), ·) = J_e(t)`, where `φ` is the end lift of the positive plane,
let `H` be a jointly `C²` Hamiltonian of period one, and let `f` be differentiable at `φ(ζ)`. Then
the coefficient field on conformal jets of the linearized operator of the plane along `f` at
`φ(ζ)`, composed with the jet coefficient of the transfer along `φ`, differs from the rotation of
`J_e(t, f(φ(ζ)))` (`TauCeti.Floer.PSSPlane.endRotation`) composed with the coefficient field on
jets of the linearized operator of the end datum `H(t) dt` along `f ∘ φ` at `ζ` by at most
`(1 + ‖J_e‖)² ‖dJ_e‖` times the Floer operator of the end datum along `f ∘ φ` at `ζ`. Where `f`
solves the Floer equation the two agree. -/
theorem norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {f : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hf : DifferentiableAt ℝ f (realChart positive.cylindricalEndLift ζ)) :
    ‖(ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) f
          (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        (endRotation (Je ζ.2 (f (realChart positive.cylindricalEndLift ζ))) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) (f ∘ realChart positive.cylindricalEndLift) ζ)‖ ≤
      (1 + ‖(Je ζ.2
          (f (realChart positive.cylindricalEndLift ζ))).toLinearMap.toContinuousLinearMap‖) ^ 2 *
        ‖fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
          (f (realChart positive.cylindricalEndLift ζ))‖ *
        ‖ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ H p.2) (f ∘ realChart positive.cylindricalEndLift) ζ‖ := by
  rw [← endLiftScale_inv_smul_fderiv_realChart_positive]
  have hHt (t : ℝ) : ContDiff ℝ 2 (H t) :=
    hHs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun x : V ↦ (t, x))
  -- The off-solution identity of the zeroth-order parts, with the end data `J_e(t)`.
  have hCe := ω.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_eq_sub (p := positive)
    hH hHt (J := J) (by rwa [endSign_positive, one_mul]) hf
  rw [ω.floerLinearizationCoeff_congr_data _
    (J' := fun ζ' y ↦ (Je ζ'.2 y).toLinearMap.toContinuousLinearMap) (by simp only [hJ]) rfl rfl,
    stdComplexLineReal] at hCe
  have hF := endLiftScale_mul_norm_floerOperator_le ω hH hHs hζ hJ hf
  -- Read everything through the end lift as a conformal band chart.
  rw [← hJ] at hF ⊢
  rw [← endLiftBandChart_chart] at hCe hF ⊢
  rw [← endLiftBandChart_scale] at hF ⊢
  exact ω.norm_floerConformalJetCoeff_chart_comp_transferCoeff_sub_le endLiftBandChart
    (Je := fun p ↦ Je p.2) (isWeight_cylindricalWeight.pos _ (mem_univ _))
    (by rw [endLiftBandChart_chart, hJ]) hCe hF

end TauCeti.SymplecticForm
