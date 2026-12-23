/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Rotation
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.LinearAlgebra.Determinant.Surjective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# Gluing a rotated Floer cylinder into the end of a band chart: determinant lines

Let `Φ` be a conformal band chart of a domain `U ⊆ ℝ × ℝ` (`TauCeti.ConformalBandChart`) and `ρ` a
weight on `U`. When a Floer cylinder `v` of the structures `J_t` is glued into the end of `Φ`, its
linearized operator `D_v : W^{1,2}(ℝ × S¹, V) → L²` is read in the chart of the end as `D_v`
followed by the rotation of `J_t(v)` by a continuous field `c` of unit vectors
(`TauCeti.AlmostComplexStructure.rotation`), the unit tangent of the end. At an end of the pair of
pants this is the rotation of its end chart (`TauCeti.Floer.endModelRotation`), at the end of the
PSS plane it is `TauCeti.Floer.PSSPlane.endRotation`, and at an input end of a sphere with moving
input ends it is the rotation by `TauCeti.Floer.movingEndsInputUnitTangent`. That the rotated
operator has the kernel of `D_v`, is onto when `D_v` is, and has a bijective gluing map of the
kernels is proved in `TauCeti.Geometry.Symplectic.Floer.Pregluing.Rotation`
(`TauCeti.SymplecticForm.ker_jetOperator_rotation_comp_floerJetCoeff`,
`TauCeti.SymplecticForm.surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero` and
`TauCeti.SymplecticForm.bijective_endGluingKerMap_rotation_comp_floerJetCoeff`). This file treats a
general field `c`, in the namespace `TauCeti.SymplecticForm`:

* **The isomorphism for any stabilizers**
  (`TauCeti.SymplecticForm.rotationFloerCylinderEndGluingDetLineEquiv`). For finite-dimensional
  stabilizers `ι₁` of `D_u` and `ι₂` of the rotated `D_v` making the stabilized operators onto,
  and a right inverse `Q` of `D_w` stabilized by the glued stabilizer with a bijective gluing map,
  it is the gluing isomorphism at the end of `Φ`
  (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) after the identification
  `det D_v ≃ det N` of `D_v` with its reading `N` in the chart
  (`TauCeti.detLineJetOperatorCompEquiv`). It applies to pieces that are not regular.
* **The isomorphism for regular pieces**
  (`TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv`). For regular pieces,
  `D_u` and `D_v` onto, and a right inverse `Q` of the operator `D_w` along a glued map `w` such
  that the pregluing of the kernels followed by the projection `p ↦ p - Q (D_w p)` is a bijection
  `ker D_u × ker D_v ≃ ker D_w`, it is the isomorphism

  `det D_u ⊗ det D_v ≃ det D_w`

  of the gluing of determinant lines at the end of `Φ`
  (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) for the zero stabilizers on `Unit` and the
  right inverse `Q × 0`, after the identification `det D_v ≃ det N` of `D_v` with its reading `N`
  in the chart (`TauCeti.detLineJetOperatorCompEquiv`): the isomorphism for any stabilizers at the
  zero stabilizers on `Unit`. At an input end of a sphere with moving input ends it is
  `TauCeti.SymplecticForm.movingEndsInputGluingDetLineEquiv`.
* **Its reading through the kernels**
  (`TauCeti.SymplecticForm.detLineEquivOfSurjective_rotationEndGluingDetLineEquiv`). Read through
  the determinant lines of the kernels, it sends `a ⊗ b` to the exterior product of `a` and `b`
  transported along the gluing isomorphism of the kernels, with no sign. The computation holds
  for any invertible multiplication `G` in place of the rotation
  (`detLineEquivOfSurjective_endGluingDetLineEquiv_detLineJetOperatorCompEquiv`), and also gives
  the readings at the ends of the pair of pants and of the PSS plane. From these readings, the
  isomorphisms glued there are this one at their fields
  (`TauCeti.SymplecticForm.preglueEndDetLineEquiv_eq_rotationEndGluingDetLineEquiv` and
  `TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv_eq_rotationEndGluingDetLineEquiv`).
* **Independence of the right inverse, from the stabilized form**
  (`exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv`).

## Main definitions

* `TauCeti.SymplecticForm.rotationFloerCylinderEndGluingDetLineEquiv`: the gluing isomorphism
  `det D ⊗ det D_v ≃ det D'` for any stabilizers at the end of a band chart, with `D_v` read
  through a rotation by unit vectors.
* `TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_w` for regular pieces at the end of a band chart, with `D_v` read
  through a rotation by unit vectors.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open Set Function MeasureTheory
open scoped ENNReal TensorProduct

namespace TauCeti.SymplecticForm

open ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}
  {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]

/-- **The determinant-line isomorphism of gluing a rotated Floer cylinder into the end of a band
chart, for any stabilizers.** Let `D` and `D'` be the operators on `W^{1,2}_0(U)` of coefficient
fields `M` and `M'` on a domain `U` with a band chart `B` at an end, and let `v` solve the Floer
equation of a Hamiltonian `H_{(s, t)}` on the cylinder with the structures `J_t`, with linearized
operator `D_v` and its reading `N` in the chart: `D_v` followed by the rotation of `J_t(v)` by a
continuous field `c` of unit vectors. Let `D` and `N`, stabilized by finite-dimensional stabilizers
`ι₁` and `ι₂`, be onto, and let the gluing map along a right inverse `Q` of `D'` stabilized by the
glued stabilizer be bijective, for the pregluing along the transfer `Tr`. The gluing isomorphism at
the end of `B` (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) after `det D_v ≃ det N`
(`TauCeti.detLineJetOperatorCompEquiv`) on the second factor is the isomorphism

`det D ⊗ det D_v ≃ det D'`.

It applies to pieces that are not regular. Its case of the zero stabilizers on `Unit`, for onto
`D_u` and `D_v`, is `TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv`, and at the end of
the PSS plane, where `c` is `(cos (2π t), sin (2π t))`, it is
`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`. At an end of the pair of pants, where
`c` is the unit tangent of the end model, the same construction is
`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`. -/
noncomputable def rotationFloerCylinderEndGluingDetLineEquiv (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c) (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 StripSobolev.stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {B : ConformalBandChart U} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ}
    {R : ℝ} {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (B.endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective (B.endGluingKerMap Tr M
      (fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ)) :
    (((jetOperator 2 (volume.restrict U) M).comp (ConformalSobolev.H1 V U ρ).subtypeL :
        ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
        ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 (volume.restrict U) M').comp (ConformalSobolev.H1 V U ρ).subtypeL :
        ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
        ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine :=
  have hRot := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hcc hc hvB
  (TensorProduct.congr (LinearEquiv.refl ℝ _)
    ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
      (floerSobolevOperator_def ω 2 _ _ _ v))).trans
      (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
        (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_comp_rotation_neg (hc ζ))
        (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_neg_comp_rotation (hc ζ))
        (CylinderSobolev.H1 V).subtypeL))).trans
    (B.endGluingDetLineEquiv hQ h₁ h₂ h)

/-- `TauCeti.SymplecticForm.rotationFloerCylinderEndGluingDetLineEquiv` is the gluing isomorphism
at the end of the band chart (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) after the
isomorphism `det D_v ≃ det N` along the rotation by `c` (`TauCeti.detLineJetOperatorCompEquiv`) on
the second factor. -/
theorem rotationFloerCylinderEndGluingDetLineEquiv_apply (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c) (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict U)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 StripSobolev.stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {B : ConformalBandChart U} {Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ}
    {R : ℝ} {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict U) M').comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod (B.endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict U) M).comp
      (ConformalSobolev.H1 V U ρ).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective (B.endGluingKerMap Tr M
      (fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ)) (t) :
    ω.rotationFloerCylinderEndGluingDetLineEquiv hHv hJq hcc hc hv hvB hQ h₁ h₂ h t =
      B.endGluingDetLineEquiv hQ h₁ h₂ h
        (TensorProduct.congr (LinearEquiv.refl ℝ _)
          ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
            (floerSobolevOperator_def ω 2 _ _ _ v))).trans
            (detLineJetOperatorCompEquiv
              (ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hcc hc hvB).1
              (ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hcc hc hvB).2.1
              (ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hcc hc hvB).2.2
              (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_comp_rotation_neg (hc ζ))
              (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_neg_comp_rotation (hc ζ))
              (CylinderSobolev.H1 V).subtypeL)) t) :=
  (rfl)

/-- **The determinant-line isomorphism of gluing a rotated Floer cylinder into the end of a band
chart.** Let `D_u` be the linearized operator on a domain `U` with weight `ρ` of a map `u`, and
`D_v` that of a solution `v` of the Floer equation of a Hamiltonian `H_{(s, t)}` on the cylinder
with the structures `J_t`, both onto with finite-dimensional kernels, as for regular pieces. Let
`Q` be a right inverse of the linearized operator `D_w` of Floer data `(J, K'_s, K'_t)` along a map
`w`, such that the pregluing of the kernels at the gluing parameter `R` along the transfer `Tr`
followed by the projection `p ↦ p - Q (D_w p)` is a bijection `ker D_u × ker D_v → ker D_w`. Here
`D_v` is read in the band chart `B` through the rotation of `J_t(v)` by a continuous field `c` of
unit vectors. For the input end `i` of a sphere with moving input ends with centers `c'` and
scales `a`, the field `c` is the unit tangent `TauCeti.Floer.movingEndsInputUnitTangent (a i)`,
`B = movingEndBandChart c' a (some i)` and `Tr = movingEndFarTransfer ha hsep hout (some i)`, and
along `w_R = preglueAffineEnd (c' i) (a i) 0 x u v R` the hypothesis holds for long necks and right
inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`).
This is the ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

of the gluing of a cylinder into the end of `B` (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`)
for the stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, after the
identification `det D_v ≃ det N` of `D_v` with its reading `N` in the chart
(`TauCeti.detLineJetOperatorCompEquiv`) on the second factor, between the identifications of
`det D_u` and `det D_w` with the determinant lines of the operators of their coefficient fields.
So it is the case of the zero stabilizers on `Unit` of
`TauCeti.SymplecticForm.rotationFloerCylinderEndGluingDetLineEquiv`. -/
noncomputable def rotationEndGluingDetLineEquiv (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c) (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1)
    (B : ConformalBandChart U) (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U
        ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
          ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w :
          ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
          ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine :=
  have := ω.finiteDimensional_ker_jetOperator_rotation_comp_floerJetCoeff hHv hJq hv hcc hc hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff U
    ρ ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks Kt u)))
      (LinearEquiv.refl ℝ _)).trans
    ((ω.rotationFloerCylinderEndGluingDetLineEquiv hHv hJq hcc hc hv hvB
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)
      (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
      (ω.surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero hHv hJq hv hcc hc hvB hDv)
      (ω.bijective_endGluingKerMap_rotation_comp_floerJetCoeff B Tr hHv hJq hv hcc hc hvB R hQ
        h)).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks' Kt' w)).symm))

/-- `TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv` is the gluing isomorphism at the end of
`B` (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) for the zero stabilizers on `Unit` and the
right inverse `Q × 0`, after the identification `det D_v ≃ det N` along the rotation by `c`
(`TauCeti.detLineJetOperatorCompEquiv`) on the second factor, between the identifications of
`det D_u` and `det D_w` with the determinant lines of the operators of their coefficient fields. -/
theorem rotationEndGluingDetLineEquiv_apply (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c) (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1)
    (B : ConformalBandChart U) (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U
        ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (hG : MemLp (fun ζ ↦ (Jq ζ.2 (v ζ)).rotation (c ζ)) ∞ StripSobolev.stripMeasure)
    (hG' : MemLp (fun ζ ↦ (-Jq ζ.2 (v ζ)).rotation (c ζ)) ∞ StripSobolev.stripMeasure)
    (hN : MemLp (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v) ∞ StripSobolev.stripMeasure)
    (hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp ((-Jq ζ.2 (v ζ)).rotation (c ζ)) =
        ContinuousLinearMap.id ℝ V)
    (hG'G : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      ((-Jq ζ.2 (v ζ)).rotation (c ζ)).comp ((Jq ζ.2 (v ζ)).rotation (c ζ)) =
        ContinuousLinearMap.id ℝ V)
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))))
    (hA₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)))
    (hb : Function.Bijective (B.endGluingKerMap Tr
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)))
    (t : ((ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
          ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine) :
    rotationEndGluingDetLineEquiv ω hHv hJq hcc hc B Tr hv hvB hDu hDv R hQ h t =
      LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks' Kt' w).symm)
        (B.endGluingDetLineEquiv (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)
          hA₁ hA₂ hb
          (TensorProduct.congr
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks Kt u)))
            ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerSobolevOperator_def ω 2 _ _ _ v))).trans
              (detLineJetOperatorCompEquiv hG hG' hN hGG' hG'G (CylinderSobolev.H1 V).subtypeL))
            t)) := by
  -- The isomorphism is the stabilized one between the identification of `det D_u` and `det D_w`;
  -- the two identifications on the factors of the tensor product combine into one.
  delta rotationEndGluingDetLineEquiv
  dsimp only
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    rotationFloerCylinderEndGluingDetLineEquiv_apply, TensorProduct.congr_congr,
    LinearEquiv.trans_refl, LinearEquiv.refl_trans]

/-- **Independence of the right inverse, from the stabilized gluing isomorphisms.** Under the
hypotheses of `TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv` for two right inverses `Q` and
`Q'` of `D_w`, suppose that the gluing isomorphisms at the end of the band chart `B`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), for the stabilizations by the zero maps on
`Unit` and the right inverses `Q' × 0` and `Q × 0`, differ by a positive factor. Then so do the
isomorphisms `det D_u ⊗ det D_v ≃ det D_w` built from `Q'` and from `Q`. This reduces the
independence of the glued orientation of regular pieces to its stabilized form. -/
theorem exists_pos_rotationEndGluingDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c) (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1)
    (B : ConformalBandChart U) (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q Q' : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (hR : ∃ (hb : Function.Bijective (B.endGluingKerMap Tr
        (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          u)
        (fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ))
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)))
      (hb' : Function.Bijective (B.endGluingKerMap Tr
        (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          u)
        (fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (c ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ))
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ')))
      (a : ℝ), 0 < a ∧ ∀ hA₁ hA₂ t,
        B.endGluingDetLineEquiv (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ')
            hA₁ hA₂ hb' t =
          a • B.endGluingDetLineEquiv
            (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ) hA₁ hA₂ hb t)
    (h h') :
    ∃ a : ℝ, 0 < a ∧ ∀ t,
      rotationEndGluingDetLineEquiv ω hHv hJq hcc hc B Tr hv hvB hDu hDv R hQ' h' t =
        a • rotationEndGluingDetLineEquiv ω hHv hJq hcc hc B Tr hv hvB hDu hDv R hQ h t := by
  obtain ⟨hb, hb', a, ha, hat⟩ := hR
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hcc hc hvB
  have hGG' := Filter.Eventually.of_forall (f := ae StripSobolev.stripMeasure)
    fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_comp_rotation_neg (hc ζ)
  have hG'G := Filter.Eventually.of_forall (f := ae StripSobolev.stripMeasure)
    fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_neg_comp_rotation (hc ζ)
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu
  have hA₂ :=
    ω.surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero hHv hJq hv hcc hc hvB hDv
  refine ⟨a, ha, fun t ↦ ?_⟩
  -- Both isomorphisms are the gluing isomorphisms at the end between the same identifications of
  -- the determinant lines.
  rw [rotationEndGluingDetLineEquiv_apply ω hHv hJq hcc hc B Tr hv hvB hDu hDv R hQ' h' hRot hRot'
      hFv hGG' hG'G hA₁ hA₂ hb',
    rotationEndGluingDetLineEquiv_apply ω hHv hJq hcc hc B Tr hv hvB hDu hDv R hQ h hRot hRot' hFv
      hGG' hG'G hA₁ hA₂ hb]
  exact (congrArg _ (hat hA₁ hA₂ _)).trans (LinearEquiv.map_smul _ _ _)

/-- **The gluing of a cylinder read through a multiplication, on the kernels.** Let `D_u`, `D_v`,
`Q` and `h` be as in `TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv`, and let `N = G ∘ F` be
the coefficient field `F` of `D_v` followed by a multiplication `G` with essentially bounded
inverse `G'`. Read the determinant lines of `D_u`, `D_v` and `D_w` as the determinant lines of
their kernels (`LinearMap.detLineEquivOfSurjective`). Then the gluing isomorphism at the end of `B`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) for the zero stabilizers on `Unit` and the
right inverse `Q × 0`, after the identification `det D_v ≃ det N`
(`TauCeti.detLineJetOperatorCompEquiv`) and between the identifications of `det D_u` and `det D_w`
with the determinant lines of the operators of their coefficient fields, sends `a ⊗ b` to the
exterior product of `a` and `b` (`TauCeti.detLineProdEquiv`) transported along the gluing
isomorphism of the kernels (`TauCeti.ConformalBandChart.endPreglueKerEquiv`). This computes both
`TauCeti.SymplecticForm.detLineEquivOfSurjective_rotationEndGluingDetLineEquiv`, for a rotation by
unit vectors, and its versions for the rotation of the end chart of the pair of pants and for the
end of the PSS plane. -/
theorem detLineEquivOfSurjective_endGluingDetLineEquiv_detLineJetOperatorCompEquiv
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} {Jq : ℝ → V → AlmostComplexStructure V}
    {G G' : ℝ × ℝ → V →L[ℝ] V}
    (B : ConformalBandChart U) (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V}
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U
        ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦ (G ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (hG : MemLp G ∞ StripSobolev.stripMeasure) (hG' : MemLp G' ∞ StripSobolev.stripMeasure)
    (hN : MemLp (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v) ∞ StripSobolev.stripMeasure)
    (hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure, (G ζ).comp (G' ζ) = ContinuousLinearMap.id ℝ V)
    (hG'G : ∀ᵐ ζ ∂StripSobolev.stripMeasure, (G' ζ).comp (G ζ) = ContinuousLinearMap.id ℝ V)
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))))
    (hA₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦ (G ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)))
    (hb : Function.Bijective (B.endGluingKerMap Tr
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (G ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)))
    (a : TauCeti.detLine ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : TauCeti.detLine ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) :
    LinearMap.detLineEquivOfSurjective hQ.surjective
        (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
          (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks' Kt' w).symm)
          (B.endGluingDetLineEquiv (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)
            hA₁ hA₂ hb
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks Kt u))
                ((LinearMap.detLineEquivOfSurjective hDu).symm a) ⊗ₜ
              detLineJetOperatorCompEquiv hG hG' hN hGG' hG'G (CylinderSobolev.H1 V).subtypeL
                (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
                  (floerSobolevOperator_def ω 2 _ _ _ v))
                  ((LinearMap.detLineEquivOfSurjective hDv).symm b))))) =
      (ConformalBandChart.endPreglueKerEquiv Tr R hQ h).detLineCongr
        (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)) := by
  -- Read through `N`, the cylinder piece has the kernel of `D_v`, since `G` is invertible.
  have hker : ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦ (G ζ).comp
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker =
      (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker := by
    rw [floerSobolevOperator_def]
    exact ker_jetOperator_comp_comp hG hN
      (hG'G.mono fun ζ hζ ↦ Function.LeftInverse.injective (DFunLike.congr_fun hζ)) _
  -- The operators of the coefficient fields of `D_u`, `D_w`, `D_v` and `N`.
  obtain ⟨hDu', hQw, hDv', hDv''⟩ := (⟨hDu, hQ, hDv, hA₂⟩ : _ ∧ _ ∧ _ ∧ _)
  rw [floerConformalSobolevOperator_def] at hDu' hQw
  rw [floerSobolevOperator_def] at hDv'
  rw [coprod_zero_right, coe_comp] at hDv''
  -- Read the gluing isomorphism on the kernels of the coefficient fields.
  rw [LinearMap.detLineEquivOfSurjective_detLineCongrOfEq hQw.surjective hQ.surjective,
    LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDu hDu',
    LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDv hDv',
    detLineJetOperatorCompEquiv_def,
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv' hDv''.of_comp,
    -- The gluing isomorphism of the kernels, read on the kernels of the coefficient fields.
    ConformalBandChart.detLineEquivOfSurjective_endGluingDetLineEquiv _ hQw
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ) hDu' hDv''.of_comp _ _ _
      (((LinearEquiv.ofEq _ _ (by rw [floerConformalSobolevOperator_def])).prodCongr
        (LinearEquiv.ofEq _ _ hker.symm)).symm ≪≫ₗ
          (ConformalBandChart.endPreglueKerEquiv Tr R hQ h ≪≫ₗ
          LinearEquiv.ofEq _ _ (by rw [floerConformalSobolevOperator_def])))
      (fun k ↦ by
        simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm,
          LinearEquiv.prodCongr_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofEq_symm,
          ConformalBandChart.endPreglueKerEquiv_apply, coe_projKerOfRightInverse_apply,
          floerConformalSobolevOperator_def])]
  -- Collect the transports of the factors into a transport of `det (ker D_u × ker D_v)`.
  rw [← LinearEquiv.trans_apply b, ← LinearEquiv.detLineCongr_trans, ← TensorProduct.congr_tmul,
    ← TauCeti.detLineCongr_prodCongr_detLineProdEquiv]
  -- Merge the three successive transports into one, along the composite of the isomorphisms.
  rw [← LinearEquiv.trans_apply (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)),
    ← LinearEquiv.detLineCongr_trans,
    ← LinearEquiv.trans_apply (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)),
    ← LinearEquiv.detLineCongr_trans]
  -- All the identifications of kernels are the identity on the underlying sections.
  refine congrArg (LinearEquiv.detLineCongr · _) (LinearEquiv.ext fun k ↦ Subtype.ext ?_)
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofEq_symm, LinearEquiv.ofSubmodules_apply,
    LinearEquiv.refl_apply, ConformalBandChart.endPreglueKerEquiv_apply,
    coe_projKerOfRightInverse_apply]

/-- **The glued orientation of regular pieces, read through the kernels.** Under the hypotheses of
`TauCeti.SymplecticForm.rotationEndGluingDetLineEquiv`, read the determinant lines of the
surjective operators `D_u`, `D_v` and `D_w` as the determinant lines of their kernels
(`LinearMap.detLineEquivOfSurjective`). Then the gluing isomorphism `det D_u ⊗ det D_v ≃ det D_w`
sends `a ⊗ b` to the exterior product of `a` and `b` (`TauCeti.detLineProdEquiv`) transported
along the gluing isomorphism of the kernels `ker D_u × ker D_v ≃ ker D_w`
(`TauCeti.ConformalBandChart.endPreglueKerEquiv`), with no sign. So the glued orientation of
`ker D_w` is that of the glued images of an oriented basis of `ker D_u` followed by an oriented
basis of `ker D_v`. -/
theorem detLineEquivOfSurjective_rotationEndGluingDetLineEquiv (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {c : ℝ × ℝ → ℝ × ℝ} (hcc : Continuous c) (hc : ∀ ζ, (c ζ).1 ^ 2 + (c ζ).2 ^ 2 = 1)
    (B : ConformalBandChart U) (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U
        ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : TauCeti.detLine ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : TauCeti.detLine ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) :
    LinearMap.detLineEquivOfSurjective hQ.surjective
        (rotationEndGluingDetLineEquiv ω hHv hJq hcc hc B Tr hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm a ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm b)) =
      (ConformalBandChart.endPreglueKerEquiv Tr R hQ h).detLineCongr
        (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)) := by
  have := ω.finiteDimensional_ker_jetOperator_rotation_comp_floerJetCoeff hHv hJq hv hcc hc hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff U
    ρ ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hcc hc hvB
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu
  have hA₂ :=
    ω.surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero hHv hJq hv hcc hc hvB hDv
  have hb :=
    ω.bijective_endGluingKerMap_rotation_comp_floerJetCoeff B Tr hHv hJq hv hcc hc hvB R hQ h
  rw [rotationEndGluingDetLineEquiv_apply ω hHv hJq hcc hc B Tr hv hvB hDu hDv R hQ h hRot hRot' hFv
      (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_comp_rotation_neg (hc ζ))
      (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_neg_comp_rotation (hc ζ)) hA₁ hA₂ hb,
    TensorProduct.congr_tmul, LinearEquiv.trans_apply]
  exact detLineEquivOfSurjective_endGluingDetLineEquiv_detLineJetOperatorCompEquiv ω B Tr hDu hDv R
    hQ h hRot hRot' hFv _ _ hA₁ hA₂ hb a b

end TauCeti.SymplecticForm
