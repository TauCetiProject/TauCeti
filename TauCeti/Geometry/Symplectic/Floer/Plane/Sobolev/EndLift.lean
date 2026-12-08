/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Transfer
import TauCeti.Geometry.Symplectic.Floer.Plane.Linearization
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
  (`TauCeti.Floer.PSSPlane.endLiftScale_inv_smul_fderiv_realChart_positive`). It is invertible, with
  inverse the rotation of `-J` (`TauCeti.Floer.PSSPlane.endRotation_comp_endRotation_neg`,
  `TauCeti.Floer.PSSPlane.endRotation_neg_comp_endRotation`), has norm at most `1 + ‖J‖`
  (`TauCeti.Floer.PSSPlane.norm_endRotation_le`), and depends `1`-Lipschitz on `J`
  (`TauCeti.Floer.PSSPlane.norm_endRotation_comp_sub_comp_le`).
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
  rotation.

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

open Set Function Real
open TauCeti.Complex (realChart)

namespace TauCeti.Floer.PSSPlane

open ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The rotation of the end lift -/

/-- The **rotation of the end lift** at the angle `t`, for an almost complex structure `J`:
`cos (2π t) + sin (2π t) J`. The derivative of the end lift `φ(s, t) = exp (2π (s + i t))` of the
positive plane maps the unit longitudinal vector to `r (cos (2π t), sin (2π t))`, for the conformal
scale `r` of `φ` (`TauCeti.Floer.PSSPlane.endLiftScale_inv_smul_fderiv_realChart_positive`), so
this is `r⁻¹ (a + b J)` for `(a, b) = dφ (1, 0)`: the rotation by which the linearized operator of
the plane, read along `φ`, differs from the linearized operator of the end datum. It is invertible,
with inverse the rotation of `-J` (`TauCeti.Floer.PSSPlane.endRotation_comp_endRotation_neg`). -/
def endRotation (J : AlmostComplexStructure V) (t : ℝ) : V →L[ℝ] V :=
  Real.cos (2 * π * t) • ContinuousLinearMap.id ℝ V +
    Real.sin (2 * π * t) • J.toLinearMap.toContinuousLinearMap

theorem endRotation_def (J : AlmostComplexStructure V) (t : ℝ) :
    endRotation J t = Real.cos (2 * π * t) • ContinuousLinearMap.id ℝ V +
      Real.sin (2 * π * t) • J.toLinearMap.toContinuousLinearMap :=
  (rfl)

@[simp]
theorem endRotation_apply (J : AlmostComplexStructure V) (t : ℝ) (v : V) :
    endRotation J t v = Real.cos (2 * π * t) • v + Real.sin (2 * π * t) • J v := by
  simp [endRotation_def]

/-- The rotation of `J` has the right inverse the rotation of `-J`. -/
@[simp]
theorem endRotation_comp_endRotation_neg (J : AlmostComplexStructure V) (t : ℝ) :
    (endRotation J t).comp (endRotation (-J) t) = ContinuousLinearMap.id ℝ V := by
  have h := Real.cos_sq_add_sin_sq (2 * π * t)
  ext v
  simp only [ContinuousLinearMap.comp_apply, endRotation_apply, AlmostComplexStructure.neg_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, map_neg, J.apply_apply]
  linear_combination (norm := module) h • v

/-- The rotation of `J` has the left inverse the rotation of `-J`. -/
@[simp]
theorem endRotation_neg_comp_endRotation (J : AlmostComplexStructure V) (t : ℝ) :
    (endRotation (-J) t).comp (endRotation J t) = ContinuousLinearMap.id ℝ V := by
  have h := Real.cos_sq_add_sin_sq (2 * π * t)
  ext v
  simp only [ContinuousLinearMap.comp_apply, endRotation_apply, AlmostComplexStructure.neg_apply,
    ContinuousLinearMap.id_apply, map_add, map_smul, J.apply_apply]
  linear_combination (norm := module) h • v

/-- The rotation of `J` has norm at most `1 + ‖J‖`. -/
theorem norm_endRotation_le (J : AlmostComplexStructure V) (t : ℝ) :
    ‖endRotation J t‖ ≤ 1 + ‖J.toLinearMap.toContinuousLinearMap‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_smul, Real.norm_eq_abs]
  · exact (mul_le_mul (abs_cos_le_one _) ContinuousLinearMap.norm_id_le (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  · exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)

/-- **Comparing rotated maps.** The composites of the rotations of `J` and `J'` with maps `F` and
`F'` differ by at most `(1 + ‖J‖) ‖F - F'‖ + ‖J - J'‖ ‖F'‖`. -/
theorem norm_endRotation_comp_sub_comp_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (J J' : AlmostComplexStructure V) (t : ℝ) (F F' : W →L[ℝ] V) :
    ‖(endRotation J t).comp F - (endRotation J' t).comp F'‖ ≤
      (1 + ‖J.toLinearMap.toContinuousLinearMap‖) * ‖F - F'‖ +
        ‖J.toLinearMap.toContinuousLinearMap - J'.toLinearMap.toContinuousLinearMap‖ *
          ‖F'‖ := by
  have hsub : ‖endRotation J t - endRotation J' t‖ ≤
      ‖J.toLinearMap.toContinuousLinearMap - J'.toLinearMap.toContinuousLinearMap‖ := by
    rw [endRotation_def, endRotation_def, add_sub_add_left_eq_sub, ← smul_sub, norm_smul,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_sin_le_one _)
  rw [show (endRotation J t).comp F - (endRotation J' t).comp F' =
      (endRotation J t).comp (F - F') + (endRotation J t - endRotation J' t).comp F' by
    simp only [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel]
  refine (norm_add_le _ _).trans (add_le_add ((opNorm_comp_le _ _).trans ?_)
    ((opNorm_comp_le _ _).trans ?_)) <;> refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  · exact norm_endRotation_le J t
  · exact hsub

/-- The rotation depends continuously on the almost complex structure and the angle. -/
theorem continuous_endRotation {X : Type*} [TopologicalSpace X] {J : X → AlmostComplexStructure V}
    {t : X → ℝ} (hJ : Continuous fun x ↦ (J x).toLinearMap.toContinuousLinearMap)
    (ht : Continuous t) : Continuous fun x ↦ endRotation (J x) (t x) := by
  simp only [endRotation_def]
  fun_prop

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
  rw [fderiv_realChart_positive_one_zero, endRotation_def, smul_add, smul_smul, smul_smul,
    inv_mul_cancel_left₀ hr, inv_mul_cancel_left₀ hr]

end TauCeti.Floer.PSSPlane

/-! ### The linearized operator of the plane in the end lift -/

namespace TauCeti.SymplecticForm

open Floer Floer.PSSPlane ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The coefficient field of the plane in the end lift, pointwise.** Under the hypotheses of
`norm_floerConformalJetCoeff_endLift_comp_transferCoeff_sub_le`, the coefficient field on conformal
jets of the plane along `f` at `φ(ζ)`, composed with the jet coefficient of the transfer, minus
`r⁻¹ (a + b J_e)` composed with the coefficient field on jets of the end datum along `f ∘ φ` at
`ζ`, maps a jet `v` to `r⁻¹ b (a + b J_e) (dJ_e(v₀) F)`, where `F` is the Floer operator of the
plane at `φ(ζ)`, `(a, b) = dφ (1, 0)` and `r` is the conformal scale of `φ`: the two agree up to
the Floer operator, since `(a + b J_e) (a - b J_e) = r²`. -/
private theorem floerConformalJetCoeff_comp_transferCoeff_sub_apply (ω : SymplecticForm V)
    {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Je : ℝ → V → AlmostComplexStructure V}
    {f : ℝ × ℝ → V} {ζ : ℝ × ℝ} (hζ : 2 ≤ ζ.1)
    (hJ : J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    (hf : DifferentiableAt ℝ f (realChart positive.cylindricalEndLift ζ)) (v : V × V × V) :
    ((ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) f
          (realChart positive.cylindricalEndLift ζ)).comp
            (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        ((endLiftScale ζ)⁻¹ •
          ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 •
              ContinuousLinearMap.id ℝ V +
            (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 •
              (Je ζ.2 (f (realChart positive.cylindricalEndLift
                ζ))).toLinearMap.toContinuousLinearMap)).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) (f ∘ realChart positive.cylindricalEndLift) ζ)) v =
      ((endLiftScale ζ)⁻¹ * (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2) •
        ((fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).1 •
            fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
              (f (realChart positive.cylindricalEndLift ζ)) v.1
              (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
                (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
                f (realChart positive.cylindricalEndLift ζ)) +
          (fderiv ℝ (realChart positive.cylindricalEndLift) ζ (1, 0)).2 •
            Je ζ.2 (f (realChart positive.cylindricalEndLift ζ))
              (fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap)
                (f (realChart positive.cylindricalEndLift ζ)) v.1
                (ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
                  (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
                  (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
                  f (realChart positive.cylindricalEndLift ζ)))) := by
  have hdet := sq_endLiftScale_eq_sq_add_sq ζ
  -- The end data only matter at `ζ`, where `J(φ(·), ·)` is `J_e(t)`.
  have hJζ :
      (fun y ↦ (J (realChart positive.cylindricalEndLift ζ) y).toLinearMap.toContinuousLinearMap) =
      fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap := by
    simp only [hJ]
  have hHt (t : ℝ) : ContDiff ℝ 2 (H t) :=
    hHs.comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ 2 fun x : V ↦ (t, x))
  have hCe := ω.floerLinearizationCoeff_comp_realChart_cylindricalEndLift_eq_sub (p := positive)
    hH hHt (J := J) (by rwa [endSign_positive, one_mul]) hf
  rw [ω.floerLinearizationCoeff_congr_data _
    (J' := fun ζ' y ↦ (Je ζ'.2 y).toLinearMap.toContinuousLinearMap) hJζ rfl rfl, hJ] at hCe
  rw [stdComplexLineReal] at hCe
  have hCv := congrArg (fun A : V →L[ℝ] V ↦ A v.1) hCe
  simp only [sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap'] at hCv
  set φ := realChart positive.cylindricalEndLift
  set L := Je ζ.2 (f (φ ζ)) with hL_def
  set r := endLiftScale ζ with hr_def
  set ρ := √(cylindricalWeight (φ ζ)) with hρ_def
  have hρ : 0 < ρ := Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ (mem_univ _))
  simp only [sub_apply, ContinuousLinearMap.comp_apply, floerConformalJetCoeff_apply,
    ConformalBandChart.transferCoeff_apply, endLiftBandChart_chart, endLiftBandChart_scale,
    floerJetCoeff_apply, fderiv_const_apply, Function.comp_apply, smul_apply, add_apply,
    ContinuousLinearMap.id_apply, zero_apply, mul_zero, zero_smul, zero_add, one_mul, mul_one,
    LinearMap.coe_toContinuousLinearMap', hCv, map_add, map_sub, map_smul, hJ]
  simp only [← hL_def, ← hr_def, ← hρ_def, L.apply_apply, smul_smul]
  -- The weight factor cancels, and `r⁻¹ (a² + b²) = r`.
  rw [show ρ⁻¹ * (r * ρ) = r⁻¹ * ((fderiv ℝ φ ζ (1, 0)).1 ^ 2 + (fderiv ℝ φ ζ (1, 0)).2 ^ 2) by
    rw [← hdet]; field_simp]
  module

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
  have hr := endLiftScale_pos ζ
  have hab := fderiv_realChart_positive_one_zero ζ
  have hF := endLiftScale_mul_norm_floerOperator_le ω hH hHs hζ hJ hf
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rw [floerConformalJetCoeff_comp_transferCoeff_sub_apply ω hH hHs hζ hJ hf v]
  set φ := realChart positive.cylindricalEndLift
  have ha : |(fderiv ℝ φ ζ (1, 0)).1| ≤ endLiftScale ζ := by
    rw [hab, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_cos_le_one _)
  have hb : |(fderiv ℝ φ ζ (1, 0)).2| ≤ endLiftScale ζ := by
    rw [hab, abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (abs_sin_le_one _)
  set L := Je ζ.2 (f (φ ζ))
  set a := (fderiv ℝ φ ζ (1, 0)).1
  set b := (fderiv ℝ φ ζ (1, 0)).2
  set r := endLiftScale ζ
  set dJ := fderiv ℝ (fun y ↦ (Je ζ.2 y).toLinearMap.toContinuousLinearMap) (f (φ ζ))
  set ℓ := ‖L.toLinearMap.toContinuousLinearMap‖
  set F := ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) f (φ ζ)
  set Fe := ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
    (fun _ _ ↦ 0) (fun p ↦ H p.2) (f ∘ φ) ζ
  have hX : r * ‖dJ v.1 F‖ ≤ (1 + ℓ) * ‖dJ‖ * ‖Fe‖ * ‖v‖ := by
    calc r * ‖dJ v.1 F‖ ≤ r * (‖dJ‖ * ‖v‖ * ‖F‖) := by
          gcongr
          exact (le_opNorm₂ dJ v.1 F).trans (by gcongr; exact norm_fst_le v)
      _ = ‖dJ‖ * ‖v‖ * (r * ‖F‖) := by ring
      _ ≤ ‖dJ‖ * ‖v‖ * ((1 + ℓ) * ‖Fe‖) := by gcongr
      _ = _ := by ring
  -- `|r⁻¹ b| ≤ 1` and `‖(a + b J) X‖ ≤ r (1 + ℓ) ‖X‖`.
  calc ‖(r⁻¹ * b) • (a • dJ v.1 F + b • L (dJ v.1 F))‖ ≤
        1 * (r * ‖dJ v.1 F‖ + r * (ℓ * ‖dJ v.1 F‖)) := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hr]
        gcongr
        · exact (inv_mul_le_one₀ hr).2 hb
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
          rw [norm_smul, Real.norm_eq_abs]
        · gcongr
        · gcongr
          exact L.toLinearMap.toContinuousLinearMap.le_opNorm _
    _ = (1 + ℓ) * (r * ‖dJ v.1 F‖) := by ring
    _ ≤ (1 + ℓ) * ((1 + ℓ) * ‖dJ‖ * ‖Fe‖ * ‖v‖) := by gcongr
    _ = _ := by ring

end TauCeti.SymplecticForm
