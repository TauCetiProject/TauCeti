/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Pregluing.Coefficient
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine
import TauCeti.Analysis.Fredholm.DeterminantLine.Surjective
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.LinearAlgebra.Determinant.DirectSum.Bijective
import TauCeti.LinearAlgebra.Determinant.Surjective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the capped surface pre-glued at its input end

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, on the capped surface `ℂ ∖ {1}`
(`TauCeti.Floer.cappedDomain`), in the real coordinates `ℝ × ℝ ≃ ℂ`, with the cylindrical weight
of the capped surface (`TauCeti.Floer.cappedCylindricalWeight`). Far out on the input end at `1`,
read in its positive end chart `φ'_1`, the Floer data of this family are a family `J_1(t)` of
almost complex structures and the pair-of-pants datum `H_1(t) dt`. At the boundary of a
one-dimensional moduli space of the family, a solution `u` on the capped surface breaks off a Floer
cylinder `v` at the input end, and counting these moduli spaces with signs needs the orientation of
the glued solutions near the broken configuration `(u, v)` to be the product of the orientations of
the pieces. Orientations of moduli spaces are orientations of the determinant lines of their
linearized operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` (for the cylindrical weight
of the capped surface), `D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_w` along a map `w` glued from `u` and
`v` at the input end, such as the pre-glued map `w_R = preglueEnd 1 x u v R`
(`TauCeti.Floer.preglueEnd`). This file constructs it for regular pieces, `D_u` and `D_v` onto, in
the namespace `TauCeti.SymplecticForm`, as the counterpart on the capped surface of
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`, which treats an end of the pair of pants.

* **The isomorphism** (`TauCeti.SymplecticForm.cappedPreglueEndDetLineEquiv`). Stabilize `D_u`,
  `D_v` and `D_w` by the zero maps on `Unit`. For a right inverse `Q` of `D_w`, the map `Q × 0` is a
  right inverse of the stabilized `D_w`
  (`TauCeti.SymplecticForm.rightInverse_prod_zero_coprod_endGluedStabilizer_zero`). If the
  pregluing of the kernels at the gluing parameter `R`, along the far-end transfer of the input end
  (`TauCeti.Floer.cappedFarEndTransfer`), followed by the projection `p ↦ p - Q (D_w p)` is a
  bijection `ker D_u × ker D_v ≃ ker D_w`, as it is along `w_R` for long necks
  (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_cappedDomain`), then
  the stabilized gluing map is a bijection too, and the isomorphism is the gluing isomorphism of
  determinant lines (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) at the end of the band
  chart of the input end (`TauCeti.Floer.cappedBandChart`), between the identifications of
  `det D_u` and `det D_w` with the determinant lines of the operators of their coefficient fields.
  Read in the end chart, the operator of the cylinder piece is `D_v` followed by multiplication by
  the rotation `a' + b' J_t(v)` of the end chart, an invertible field of maps; its determinant line
  is identified with that of `D_v` by `TauCeti.detLineJetOperatorCompEquiv`.
* **The glued orientation read through the kernels**
  (`TauCeti.SymplecticForm.detLineEquivOfSurjective_cappedPreglueEndDetLineEquiv`). Read through
  the identifications of the determinant lines of the surjective operators `D_u`, `D_v` and `D_w`
  with those of their kernels (`LinearMap.detLineEquivOfSurjective`), the isomorphism sends `a ⊗ b`
  to the exterior product of `a ∈ det (ker D_u)` and `b ∈ det (ker D_v)` transported along the
  gluing isomorphism of the kernels (`TauCeti.ConformalBandChart.endPreglueKerEquiv`), with no
  sign.
* **A rigid map**
  (`coe_detLineEquivOfSurjective_cappedPreglueEndDetLineEquiv_of_finrank_eq_zero`, in the namespace
  `TauCeti.SymplecticForm`). If `D_u` has zero kernel, the generator `1` of `det D_u` glued to the
  exterior product of a family `ξ₁, …, ξₙ` in `ker D_v` is the exterior product of the glued vectors
  of the `ξᵢ`. For an index-one cylinder, `ker D_v` is spanned by the infinitesimal translation
  `∂s v`, whose glued vector spans `ker D_{w_R}`
  (`exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_cappedDomain`).
* **Independence of the right inverse**
  (`eventually_forall_exists_pos_cappedPreglueEndDetLineEquiv_apply_eq_smul`, in the namespace
  `TauCeti.SymplecticForm`). Along `w_R`, with Floer data on the capped surface equal to the
  pair-of-pants datum far out on the input end and a Floer cylinder `v` of `H_1`, for every bound
  `C₁` and every large `R`, the isomorphisms built from two right inverses of `D_{w_R}` of norm at
  most `C₁` differ by a positive factor. Since right inverses of norm bounded independently of `R`
  exist, the glued orientation is well defined for long necks. This is the band-chart statement
  `TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` for
  `TauCeti.Floer.cappedBandChart`, applied to the coefficient fields of `D_u`, of `D_v` read in the
  end chart and of `D_{w_R}`, which satisfy its hypotheses by
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedDomain`.

## Main definitions

* `TauCeti.SymplecticForm.cappedPreglueEndDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_w` at the input end of the capped surface, for regular pieces.

## Main results

* `TauCeti.SymplecticForm.detLineEquivOfSurjective_cappedPreglueEndDetLineEquiv`: read through the
  kernels, the gluing isomorphism is the exterior product transported along the gluing of kernels.
* `coe_detLineEquivOfSurjective_cappedPreglueEndDetLineEquiv_of_finrank_eq_zero`, in
  `TauCeti.SymplecticForm`: for a rigid `u`, the glued orientation is given by the glued kernel
  vectors of the cylinder.
* `TauCeti.SymplecticForm.eventually_forall_exists_pos_cappedPreglueEndDetLineEquiv_apply_eq_smul`:
  for long necks, the glued orientation along the capped surface pre-glued at its input end does not
  depend on the right inverse.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If the pregluing of the kernels of `D_u` and `D_v` at the input end of the capped surface
followed by the projection `p ↦ p - Q (D_w p)` is a bijection onto `ker D_w`, then so is the gluing
map of the stabilized kernels of the operators of the coefficient fields, the one of `D_v` rotated
in the end chart, along the right inverse `Q × 0`. -/
private theorem bijective_endGluingKerMap_cappedPreglueEnd (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator cappedDomain
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          cappedFarEndTransfer R (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective (cappedBandChart.endGluingKerMap
      cappedFarEndTransfer
      (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        cappedBandChart R hQ)) := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  generalize rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
    cappedBandChart R hQ = hQ'
  revert hQ' hQ h
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact fun hQ h hQ' ↦
    (ConformalBandChart.bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue
      cappedBandChart R hQ hQ').2 h

/-- **The determinant-line isomorphism along the capped surface pre-glued at its input end.** Let
`D_u` be the linearized operator of a map `u` on the capped surface `ℂ ∖ {1}` for its cylindrical
weight, and `D_v` that of a solution `v` of the Floer equation of a Hamiltonian `H_{(s, t)}` on the
cylinder with the structures `J_t`, both onto with finite-dimensional kernels, as for regular
pieces. Let `Q` be a right inverse of the linearized operator `D_w` of Floer data
`(J, K'_s, K'_t)` along a map `w`, such that the pregluing of the kernels at the gluing parameter
`R` at the input end (along `TauCeti.Floer.cappedFarEndTransfer`), followed by the projection
`p ↦ p - Q (D_w p)`, is a bijection `ker D_u × ker D_v → ker D_w`. Along the map
`w_R = preglueEnd 1 x u v R`, for Floer data on the capped surface equal to the pair-of-pants
datum far out on the input end and a Floer cylinder `v`, this holds for long necks and right
inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_cappedDomain`). This is
the ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

of the gluing of determinant lines at the end of the band chart of the input end
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv` for `TauCeti.Floer.cappedBandChart`), for the
stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, after `det D_v ≃ det N`
(`TauCeti.detLineJetOperatorCompEquiv`) for the reading `N` of `D_v` in the end chart, between the
identifications of `det D_u` and `det D_w` with the determinant lines of the operators of their
coefficient fields. -/
noncomputable def cappedPreglueEndDetLineEquiv (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator cappedDomain
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          cappedFarEndTransfer R (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict cappedDomain)) :
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict cappedDomain)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w :
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict cappedDomain)) :
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict cappedDomain)).detLine :=
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω one
    hHv hJ₁ hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff cappedDomain
    cappedCylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hRot := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := cappedDomain)
          (ρ := cappedCylindricalWeight) ω _ Ks Kt u)))
      ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerSobolevOperator_def ω 2 _ _ _ v))).trans
        (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
          (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg one _ ζ)
          (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation one _ ζ)
          (CylinderSobolev.H1 V).subtypeL))).trans
    ((cappedBandChart.endGluingDetLineEquiv
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
          cappedBandChart R hQ)
        (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
        (surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω one hHv hJ₁ hv
          hvB hDv)
        (bijective_endGluingKerMap_cappedPreglueEnd ω hHv hJ₁ hv hvB R hQ h)).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := cappedDomain)
          (ρ := cappedCylindricalWeight) ω _ Ks' Kt' w)).symm))

/-- `TauCeti.SymplecticForm.cappedPreglueEndDetLineEquiv` is the gluing isomorphism of determinant
lines at the end of the band chart of the input end of the capped surface
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), for the stabilizations by the zero maps on
`Unit` and the right inverse `Q × 0`, after `det D_v ≃ det N` on the second factor, between the
identifications of `det D_u` and `det D_w` with the determinant lines of the operators of their
coefficient fields. -/
theorem cappedPreglueEndDetLineEquiv_apply (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator cappedDomain
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          cappedFarEndTransfer R (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict cappedDomain)
      (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker]
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict cappedDomain)
        (ω.floerConformalJetCoeff cappedCylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w)).comp
        (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod
          (cappedBandChart.endGluedStabilizer
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict cappedDomain))
            (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) R)))
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict cappedDomain)
      (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight).subtypeL).coprod
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict cappedDomain))))
    (hA₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)))
    (hb : Function.Bijective (cappedBandChart.endGluingKerMap
      cappedFarEndTransfer
      (ω.floerConformalJetCoeff cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation one (fun t ↦ J₁ t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ'))
    (t : ((ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict cappedDomain)) :
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict cappedDomain)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine) :
    cappedPreglueEndDetLineEquiv ω hHv hJ₁ hv hvB hDu hDv R hQ h t =
      LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := cappedDomain)
          (ρ := cappedCylindricalWeight) ω _ Ks' Kt' w).symm)
        (cappedBandChart.endGluingDetLineEquiv hQ' hA₁ hA₂ hb
          (TensorProduct.congr
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := cappedDomain)
                (ρ := cappedCylindricalWeight) ω _ Ks Kt u)))
            ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerSobolevOperator_def ω 2 _ _ _ v))).trans
              (detLineJetOperatorCompEquiv
                (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB).1
                (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB).2.1
                (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB).2.2
                (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg one _ ζ)
                (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation one _ ζ)
                (CylinderSobolev.H1 V).subtypeL)) t)) :=
  (rfl)

/-! ### The glued orientation read through the kernels -/

/-- **The glued orientation of regular pieces at the input end of the capped surface, read
through the kernels.** Under the hypotheses of
`TauCeti.SymplecticForm.cappedPreglueEndDetLineEquiv`, read the determinant lines of the surjective
operators `D_u`, `D_v` and `D_w` as the determinant lines of their kernels
(`LinearMap.detLineEquivOfSurjective`). Then the gluing isomorphism
`det D_u ⊗ det D_v ≃ det D_w` sends `a ⊗ b` to the exterior product of `a` and `b`
(`TauCeti.detLineProdEquiv`) transported along the gluing isomorphism of the kernels
`ker D_u × ker D_v ≃ ker D_w` at the input end
(`TauCeti.ConformalBandChart.endPreglueKerEquiv`), with no sign. So the glued orientation of
`ker D_w` is that of the glued images of an oriented basis of `ker D_u` followed by an oriented
basis of `ker D_v`. -/
theorem detLineEquivOfSurjective_cappedPreglueEndDetLineEquiv (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator cappedDomain
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          cappedFarEndTransfer R (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : TauCeti.detLine ℝ (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : TauCeti.detLine ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) :
    LinearMap.detLineEquivOfSurjective hQ.surjective
        (cappedPreglueEndDetLineEquiv ω hHv hJ₁ hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm a ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm b)) =
      (ConformalBandChart.endPreglueKerEquiv cappedFarEndTransfer R hQ h).detLineCongr
        (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)) := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω one
    hHv hJ₁ hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff cappedDomain
    cappedCylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hQ' := rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω cappedBandChart R hQ
  have hA₂ :=
    surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω one hHv hJ₁ hv hvB hDv
  -- The operators of the coefficient fields of `D_u`, `D_w`, `D_v` and the rotated `D_v`.
  have hDu' := hDu
  have hQw := hQ
  have hDv' := hDv
  have hDv'' := hA₂
  rw [floerConformalSobolevOperator_def] at hDu' hQw
  rw [floerSobolevOperator_def] at hDv'
  rw [coprod_zero_right, coe_comp] at hDv''
  -- Read the gluing isomorphism on the kernels of the coefficient fields.
  rw [cappedPreglueEndDetLineEquiv_apply ω hHv hJ₁ hv hvB hDu hDv R hQ h hQ'
      (by rw [coprod_zero_right, coe_comp]; exact hDu'.comp Prod.fst_surjective) hA₂
      (bijective_endGluingKerMap_cappedPreglueEnd ω hHv hJ₁ hv hvB R hQ h),
    LinearMap.detLineEquivOfSurjective_detLineCongrOfEq hQw.surjective hQ.surjective,
    TensorProduct.congr_tmul, LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDu hDu',
    LinearEquiv.trans_apply, LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDv hDv',
    detLineJetOperatorCompEquiv_def,
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv' hDv''.of_comp,
    -- The gluing isomorphism of the kernels, read on the kernels of the coefficient fields.
    ConformalBandChart.detLineEquivOfSurjective_endGluingDetLineEquiv _ hQw hQ' hDu' hDv''.of_comp
      _ _ _
      (((LinearEquiv.ofEq _ _ (by rw [floerConformalSobolevOperator_def])).prodCongr
        (LinearEquiv.ofEq _ _ hker.symm)).symm ≪≫ₗ
          (ConformalBandChart.endPreglueKerEquiv cappedFarEndTransfer R hQ h ≪≫ₗ
          LinearEquiv.ofEq _ _ (by rw [floerConformalSobolevOperator_def])))
      (fun k ↦ by
        simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_symm,
          LinearEquiv.prodCongr_apply, LinearEquiv.coe_ofEq_apply, LinearEquiv.ofEq_symm,
          ConformalBandChart.endPreglueKerEquiv_apply, coe_projKerOfRightInverse_apply,
          floerConformalSobolevOperator_def])]
  -- Collect the transports of the factors into a transport of `det (ker D_u × ker D_v)`, then
  -- merge the three successive transports into one, along the composite of the isomorphisms.
  rw [← LinearEquiv.trans_apply b, ← LinearEquiv.detLineCongr_trans, ← TensorProduct.congr_tmul,
    ← TauCeti.detLineCongr_prodCongr_detLineProdEquiv,
    ← LinearEquiv.trans_apply (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)),
    ← LinearEquiv.detLineCongr_trans,
    ← LinearEquiv.trans_apply (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)),
    ← LinearEquiv.detLineCongr_trans]
  -- All the identifications of kernels are the identity on the underlying sections.
  refine congrArg (LinearEquiv.detLineCongr · _) (LinearEquiv.ext fun k ↦ Subtype.ext ?_)
  simp only [LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply, LinearEquiv.prodCongr_symm,
    LinearEquiv.coe_ofEq_apply, LinearEquiv.ofEq_symm, LinearEquiv.ofSubmodules_apply,
    LinearEquiv.refl_apply, ConformalBandChart.endPreglueKerEquiv_apply,
    coe_projKerOfRightInverse_apply]

/-- **A rigid map glued at the input end of the capped surface.** Under the hypotheses of
`TauCeti.SymplecticForm.cappedPreglueEndDetLineEquiv`, suppose that `D_u` has zero kernel, as for a
rigid regular solution on the capped surface. Then the generator `1` of `det D_u` glued to the
exterior product `ξ₁ ∧ ⋯ ∧ ξₙ` of a family in `ker D_v` is, in `det (ker D_w)`, the exterior product
of the glued vectors of the `ξᵢ`: the pregluings of `(0, ξᵢ)` at the input end, projected to
`ker D_w` along the range of `Q`. For a regular Floer cylinder of index one, `ker D_v` is the line
spanned by its infinitesimal translation, and along `w_R = preglueEnd 1 x u v R` its glued vector
spans `ker D_{w_R}` (`exists_forall_eventually_ker_preglueEnd_eq_span_singleton_of_cappedDomain`),
so the glued orientation of that line is the one given by the glued translation. -/
theorem coe_detLineEquivOfSurjective_cappedPreglueEndDetLineEquiv_of_finrank_eq_zero
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator cappedDomain
        cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          cappedFarEndTransfer R (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (hu0 : Module.finrank ℝ (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u).ker = 0)
    (ξ : Fin (Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) →
      (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (cappedPreglueEndDetLineEquiv ω hHv hJ₁ hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm
              ((TauCeti.detLineEquivOfFinrankEqZero hu0).symm 1) ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ ξ))) :
          ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator cappedDomain
            cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
              w).ker) =
      ExteriorAlgebra.ιMulti ℝ _ fun i ↦
        ConformalBandChart.endPreglueKerEquiv cappedFarEndTransfer R hQ h
          (0, ξ i) := by
  have : Subsingleton (ω.floerConformalSobolevOperator cappedDomain
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker :=
    Module.finrank_zero_iff.1 hu0
  -- With a zero first factor, the kernel of `D_v` is the product of the kernels.
  let e := LinearEquiv.ofBijective (LinearMap.inr ℝ
    (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker
    (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).ker)
    ⟨LinearMap.inr_injective, fun k ↦ ⟨k.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  -- `e` is `LinearMap.inr`, so its second component is the identity.
  have he (k) : (e k).2 = k := rfl
  rw [detLineEquivOfSurjective_cappedPreglueEndDetLineEquiv,
    TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul hu0 e he,
    ← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans,
    LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (exteriorPower.ιMulti_apply_coe _ _ ξ)]
  refine congrArg (ExteriorAlgebra.ιMulti ℝ _) (funext fun i ↦ ?_)
  rw [Function.comp_apply, LinearEquiv.trans_apply]
  exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (he _))

/-! ### Independence of the right inverse at the input end -/

/-- **For long necks the glued orientation at the input end of the capped surface does not depend
on the right inverse.** Let `u` be a `C¹` map on the capped surface `ℂ ∖ {1}` solving, far out on
the input end at `1`, the Floer equation of Floer data equal there to the pair-of-pants datum with
the structures `J_1(t)`, and converging there exponentially to a one-periodic orbit `x` of `H_1`.
Let `v` be a Floer cylinder of `H_1` breaking off at `x`, and let `D_u` and `D_v` have bounded
right inverses `Q_u` and `Q_v`, as for regular pieces. Fix a bound `C₁`. For every large gluing
parameter `R` and any two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along
`w_R = preglueEnd 1 x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.cappedPreglueEndDetLineEquiv`) differ by a positive factor, so they carry
an orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'`
are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd_of_cappedDomain`), and
such right inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd_of_cappedDomain`).
-/
theorem eventually_forall_exists_pos_cappedPreglueEndDetLineEquiv_apply_eq_smul
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H one))) {J₁ : ℝ → V → AlmostComplexStructure V}
    (hJ₁ : ContDiff ℝ 1 fun p : ℝ × V ↦ (J₁ p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJ₁p : Periodic J₁ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀) (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart one ζ) = J₁ ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ cappedDomain, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart one ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y 1) ∧
      Kt (positiveEndChart one ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart one ζ)) y Complex.I)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H one t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u cappedDomain)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart one ζ) (u (positiveEndChart one ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart one ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart one) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart one) (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (H one t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
      (volume.restrict cappedDomain))
    {Qu : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
      ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H one p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator cappedDomain cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (J₁ p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H one p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict cappedDomain) →L[ℝ]
          ConformalSobolev.H1 V cappedDomain cappedCylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator cappedDomain
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator cappedDomain
          cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd one x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ a : ℝ, 0 < a ∧ ∀ t,
            cappedPreglueEndDetLineEquiv ω (Hv := fun p ↦ H one p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJ₁ hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ'
                h' t =
              a • cappedPreglueEndDetLineEquiv ω (Hv := fun p ↦ H one p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJ₁ hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ
                h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued_of_cappedDomain ω hH
      hHs hJ₁ hJ₁p hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx hdvx hM
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) (y : V) ↦ H one p.2 y) :=
    hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)
  obtain ⟨hRot, hRot', hFv⟩ :=
    memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω one hHv hJ₁ hv hvB
  obtain ⟨τ, -, hτ⟩ := exists_forall_norm_transferCoeff_cappedBandChart_endCutoff_le (V := V)
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff cappedDomain
    cappedCylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω one
    hHv hJ₁ hv hvB
  have hQu' := hQu
  have hQv' := hQv
  rw [floerConformalSobolevOperator_def] at hQu'
  rw [floerSobolevOperator_def] at hQv'
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu'
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg one _ ζ) hQv')
  -- The independence of the right inverse at the end of the band chart of the input end, for the
  -- coefficient fields of `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    cappedBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
    (Tr := cappedFarEndTransfer) (a := 2) (T := 0) measurable_cappedCylindricalWeight
    (cappedBandChart_chart ▸ contDiff_positiveEndChart one 2)
    (fun _ ↦ exists_forall_le_fst_cappedBandChart_chart_notMem) coe_cappedFarEndTransfer
    (memLp_transferCoeff_cappedBandChart_endCutoff le_rfl) (hτ 1 le_rfl)
    (fun _ hζ ↦ transferCoeff_cappedBandChart_endCutoff_of_add_one_le (by linarith))
    (fun ζ _ ↦ one_le_cappedBandChart_scale_mul_sqrt ζ) hM hN
    (by simpa only [cappedBandChart_chart] using hMG) hNG
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  simp only [cappedBandChart_chart, cappedBandChart_bandCoord, endBandCoord_apply] at hR₀
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', a, ha, hat⟩ := hR₀ R hR _ hM' hMB hcore hend _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω cappedBandChart R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω cappedBandChart R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  have hA₁ := (rightInverse_of_comp hQ₁).surjective
  have hA₂ := (rightInverse_of_comp hQ₂).surjective
  refine ⟨a, ha, fun t ↦ ?_⟩
  -- Both isomorphisms are the band-chart gluing isomorphisms between the same identifications.
  calc _ = _ := cappedPreglueEndDetLineEquiv_apply ω hHv hJ₁ hv hvB _ _ R hQ' h' _ hA₁ hA₂ hb' t
    _ = _ := congrArg _ (hat hA₁ hA₂ _)
    _ = _ := LinearEquiv.map_smul _ _ _
    _ = _ := congrArg (a • ·)
      (cappedPreglueEndDetLineEquiv_apply ω hHv hJ₁ hv hvB _ _ R hQ h _ hA₁ hA₂ hb t).symm

end TauCeti.SymplecticForm
