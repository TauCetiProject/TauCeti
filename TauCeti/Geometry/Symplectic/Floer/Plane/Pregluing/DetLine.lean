/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.Kernel
public import TauCeti.Geometry.Symplectic.Floer.Plane.Sobolev.Gluing.DetLine
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.BandChart.DetLine
import TauCeti.Analysis.Fredholm.DeterminantLine.Surjective
import TauCeti.Analysis.Fredholm.DeterminantLine.SurjectiveGluing
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.Pregluing.Rotation
import TauCeti.LinearAlgebra.Determinant.DirectSum.Bijective
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the pre-glued PSS plane

Let `u` be a map of the positive PSS plane `ℂ`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose end,
read in the end lift `φ(s, t) = exp (2π (s + i t))`, converges exponentially to a one-periodic
orbit `x` of a Hamiltonian `H`, and let `v` be a Floer cylinder breaking off that end at `x`. At the
boundary of a one-dimensional moduli space of PSS planes, such as those whose count is the unit of
the pair-of-pants product, the orientation of the glued planes near the broken configuration
`(u, v)` must be the product of the orientations of the pieces. Orientations of moduli spaces are
orientations of the determinant lines of their linearized operators, so the product is an
isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

for the realizations `D_u : W^{1,2}(ℂ, V) → L²(ℂ, V)` (for the cylindrical weight of the plane),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_{w_R}` along the pre-glued plane
`w_R = TauCeti.Floer.PSSPlane.preglueEnd x u v R`. This file constructs it for regular pieces,
`D_u` and `D_v` onto, and, through finite-dimensional stabilizers, for pieces that are not regular.
It proves that for long necks the orientation it transports does not depend on the right inverse
of `D_{w_R}` or on the stabilizers used to build it, in the namespace `TauCeti.Floer.PSSPlane`.
These are the statements that `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine`
proves at an end of the pair of pants, here at the end of the plane, read through the band chart
of the end lift (`TauCeti.Floer.PSSPlane.endLiftBandChart`).

* **The isomorphism** (`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`). Stabilize `D_u`, `D_v`
  and `D_{w_R}` by the zero maps on `Unit`; for a right inverse `Q` of `D_{w_R}`, `Q × 0` is one of
  the stabilized `D_{w_R}`. If the pregluing of the kernels followed by the projection
  `p ↦ p - Q (D_{w_R} p)` is a bijection `ker D_u × ker D_v ≃ ker D_{w_R}`, as for long necks
  (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), the gluing
  isomorphism at the end (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) applies. In the end
  lift the cylinder piece is `D_v` followed by the invertible multiplication by the rotation
  `TauCeti.Floer.PSSPlane.endRotation` of `J_e(t, v)`, whose determinant line is that of `D_v`
  (`TauCeti.detLineJetOperatorCompEquiv`).
* **Independence of the choices.** For pieces with bounded right inverses, every bound `C₁` and
  every large `R`, the isomorphisms built from two right inverses of `D_{w_R}` of norm at most `C₁`
  differ by a positive factor, so the glued orientation is well defined for long necks. For pieces
  that are not regular, the same holds for the isomorphism built through finite-dimensional
  stabilizers supported away from the glued end
  (`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`), which depends neither on the
  stabilizers nor on the right inverses.
* **Glued coefficient fields.** The isomorphisms are stated for a cylinder `v` of any jointly `C²`
  Hamiltonian `H_{(s, t)}` and for any glued map `w_R` with its own Floer data, and each
  independence statement is proved once for a family `w_R` whose coefficient field is glued from
  those of `D_u` and of `D_v` read in the end lift
  (`TauCeti.Floer.PSSPlane.eventually_forall_endGluingKerMap_bijective_of_glued`,
  `eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued`,
  `eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued`). For a Floer
  cylinder `v` of the end datum `H(t) dt` glued with the data of `u`, the coefficient fields are
  glued by `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`; for a
  continuation cylinder glued with the datum of a continuation neck, see
  `TauCeti.Geometry.Symplectic.Floer.Plane.Continuation.DetLine`.

The glued orientation read through the kernels of the pieces, and its form for a rigid plane glued
to an index-one cylinder, are in `TauCeti.Geometry.Symplectic.Floer.Plane.Pregluing.DetLine.Kernel`.

## Main results

* `preglueEndDetLineEquiv`, `floerCylinderEndGluingDetLineEquiv`, in `TauCeti.Floer.PSSPlane`: the
  gluing isomorphisms of determinant lines, for regular pieces and for any stabilizers.
* `TauCeti.Floer.PSSPlane.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul`,
  `TauCeti.Floer.PSSPlane.eventually_forall_endGluingKerMap_bijective_preglueEnd` and
  `eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_preglueEnd_apply_eq_smul`: for long
  necks the glued orientation is defined and depends neither on the right inverse nor on the
  stabilizers.
* `TauCeti.Floer.PSSPlane.eventually_forall_endGluingKerMap_bijective_of_glued`,
  `eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued` and
  `eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued`: the same for any
  glued coefficient field.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  gluing of Floer cylinders to the ends of the PSS planes.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
-/

public section

open Set Function Filter Topology MeasureTheory
open TauCeti.Complex (realChart)
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.Floer.PSSPlane

open SymplecticForm ContinuousLinearMap
open StripSobolev (stripMeasure)

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If `D_v` is onto, so is the operator of the cylinder piece read in the end lift, stabilized by
the zero map on `Unit`: it is `D_v` followed by an invertible multiplication. -/
theorem surjective_jetOperator_endRotation_comp_floerJetCoeff_coprod_zero
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v)) :
    Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 stripMeasure)) := fun y ↦ by
  simpa only [endRotation_def] using
    surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero ω hHv hJe hv
      (e := fun ζ ↦ (Real.cos (2 * Real.pi * ζ.2), Real.sin (2 * Real.pi * ζ.2))) (by fun_prop)
      (fun _ ↦ Real.cos_sq_add_sin_sq _) hvB hDv y

section Stabilizer

open StripSobolev

attribute [local instance] finiteDimensional_ker_coprod

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]

/-- **The determinant-line isomorphism of gluing a Floer cylinder into an end, for any
stabilizers.** Let `D` and `D'` be the operators on `W^{1,2}(ℂ)` of coefficient fields `M` and
`M'` on the plane, and let `v` be a `C¹` map of the cylinder along which the coefficient field of
the Floer data `(J_e(t), 0, H_{(s, t)})` is bounded, for a jointly `C²` Hamiltonian `H_{(s, t)}`
such as the end datum `H(t) dt` or a continuation homotopy, with linearized operator `D_v` and its
reading `N = G ∘ D_v` in the end lift. Let `D` and `N`, stabilized by
finite-dimensional stabilizers `ι₁` and `ι₂`, be onto, and let the gluing map along a right inverse
`Q` of `D'` stabilized by the glued stabilizer be bijective. The gluing isomorphism at the end
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) after `det D_v ≃ det N`
(`TauCeti.detLineJetOperatorCompEquiv`) on the second factor is the isomorphism
`det D ⊗ det D_v ≃ det D'`. It is the gluing isomorphism at the end of a band chart
`TauCeti.SymplecticForm.rotationFloerCylinderEndGluingDetLineEquiv` for the end lift, whose
rotation `TauCeti.Floer.PSSPlane.endRotation` is by the unit field `(cos (2π t), sin (2π t))`. It
applies to pieces that are not regular; its case of the zero stabilizers on `Unit`, for onto `D_u`
and `D_v`, is `TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`. -/
noncomputable def floerCylinderEndGluingDetLineEquiv (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
      M').comp (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective (endLiftBandChart.endGluingKerMap farEndTransfer M
      (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ)) :
    (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V univ cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
        ConformalSobolev.H1 V univ cylindricalWeight →ₗ[ℝ]
          Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M').comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V univ cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
        ConformalSobolev.H1 V univ cylindricalWeight →ₗ[ℝ]
          Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))).detLine :=
  -- The kernel instance at the rotation by the unit field, `endRotation` unfolded.
  haveI : FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      ((Je ζ.2 (v ζ)).rotation (Real.cos (2 * Real.pi * ζ.2), Real.sin (2 * Real.pi * ζ.2))).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker := ‹_›
  ω.rotationFloerCylinderEndGluingDetLineEquiv (B := endLiftBandChart) (Tr := farEndTransfer)
    (c := fun ζ ↦ (Real.cos (2 * Real.pi * ζ.2), Real.sin (2 * Real.pi * ζ.2))) hHv hJe
    (by fun_prop) (fun _ ↦ Real.cos_sq_add_sin_sq _) hv hvB hQ h₁ h₂ h

/-- `TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv` is the gluing isomorphism at the
end after the isomorphism `det D_v ≃ det N` (`TauCeti.detLineJetOperatorCompEquiv`) on the second
factor. -/
theorem floerCylinderEndGluingDetLineEquiv_apply (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
      M').comp (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ))) M).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective (endLiftBandChart.endGluingKerMap farEndTransfer M
      (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ)) (t) :
    floerCylinderEndGluingDetLineEquiv ω hHv hJe hv hvB hQ h₁ h₂ h t =
      endLiftBandChart.endGluingDetLineEquiv hQ h₁ h₂ h
        (TensorProduct.congr (LinearEquiv.refl ℝ _)
        ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
          (floerSobolevOperator_def ω 2 _ _ _ v))).trans
          (detLineJetOperatorCompEquiv
            (memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB).1
            (memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB).2.1
            (memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB).2.2
            (.of_forall fun _ ↦ endRotation_comp_endRotation_neg _ _)
            (.of_forall fun _ ↦ endRotation_neg_comp_endRotation _ _)
            (CylinderSobolev.H1 V).subtypeL)) t) :=
  -- The kernel instance at the rotation by the unit field, `endRotation` unfolded.
  haveI : FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      ((Je ζ.2 (v ζ)).rotation (Real.cos (2 * Real.pi * ζ.2), Real.sin (2 * Real.pi * ζ.2))).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker := ‹_›
  ω.rotationFloerCylinderEndGluingDetLineEquiv_apply hHv hJe (by fun_prop)
    (fun _ ↦ Real.cos_sq_add_sin_sq _) hv hvB hQ h₁ h₂ h t

/-- **For long necks the gluing map at the end of the plane is bijective, for a glued coefficient
field.** Let `v` be a `C¹` map of the cylinder along which the coefficient field of `D_v` on jets of
the Floer data `(J_e(t), 0, H_{(s, t)})` is bounded, for a jointly `C²` Hamiltonian `H_{(s, t)}`,
and let `N` be its reading in the end lift, `D_v` followed by the rotation of the end lift
(`TauCeti.Floer.PSSPlane.endRotation`). Suppose that the coefficient field `M` of `D_u` on the plane
is essentially bounded, that `M` read in the end lift as `s → ∞` and `N` as `s → -∞` converge to
the same limit, and that for a family of data `(J, K'_s(R), K'_t(R))` and of maps `w_R` the
coefficient field of `D_{w_R}` is glued from `M` and `N` along the neck `R`. Let `ι₁` and `ι₂` be
finite-dimensional stabilizers of `D_u` and of `N`, supported away from the glued end, such that the
stabilized operators have bounded right inverses. Then for every bound `C₁` and every large gluing
parameter `R`, the gluing map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) of the
stabilized kernels along every right inverse `Q` of norm at most `C₁` of `D_{w_R}` stabilized by the
glued stabilizer is a bijection, so that `TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`
is defined along `Q`. -/
theorem eventually_forall_endGluingKerMap_bijective_of_glued
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ)))
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
                (w R))).comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R))),
      ‖Q‖ ≤ C₁ → Function.Bijective
        (endLiftBandChart.endGluingKerMap farEndTransfer
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hQ) := by
  obtain ⟨hRot, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨δ, hδ, R₀, hbij⟩ := exists_forall_ge_forall_endGluingKerMap_bijective hM
    (hRot.clm_comp ∞ hFv) hMG hNG hι₁ hι₂ hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  exact hbij R hR _ hM' hM'B hcore hend

/-- **For long necks the gluing map along the pre-glued plane is bijective.** Let `v` be a Floer
cylinder of the end datum `H(t) dt` breaking off the end of `u`. Under the hypotheses of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`, let
`ι₁` and `ι₂` be finite-dimensional stabilizers of `D_u` and of the reading `N = G ∘ D_v` of `D_v`
in the end lift, supported away from the glued end, such that the stabilized operators have
bounded right inverses. Then for every bound `C₁` and every large gluing parameter `R`, the gluing
map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) of the stabilized kernels along
every right inverse `Q` of norm at most `C₁` of `D_{w_R}` stabilized by the glued stabilizer is a
bijection, so that `TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv` is defined along
`Q`. This is `eventually_forall_endGluingKerMap_bijective_of_glued` for the coefficient fields of
that theorem. -/
theorem eventually_forall_endGluingKerMap_bijective_preglueEnd
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ)))
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueEnd x u v R))).comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R))),
      ‖Q‖ ≤ C₁ → Function.Bijective
        (endLiftBandChart.endGluingKerMap farEndTransfer
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
              (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)) hQ) := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_forall_endGluingKerMap_bijective_of_glued ω (Hv := fun p ↦ H p.2)
    (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv hvB hM hMG hNG
    (Ks' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (w := preglueEnd x u v) hglued hι₁ hι₂ hQ₁ hQ₂ C₁

/-- **For long necks the glued orientation at the end of the plane does not depend on the
choices, for a glued coefficient field.** Under the hypotheses of
`eventually_forall_endGluingKerMap_bijective_of_glued` on the coefficient fields, let `(ι₁, ι₂)` and
`(ι₁', ι₂')` be two choices of finite-dimensional stabilizers of `D_u` and of the reading `N` of
`D_v` in the end lift, supported away from the glued end and making the stabilized operators onto
with bounded right inverses. Then for every bound `C₁` and every large gluing parameter `R`, and any
right inverses `Q` and `Q'` of norm at most `C₁` of `D_{w_R}` stabilized by the glued stabilizers of
the first and of the second choice, the gluing maps along `Q` and `Q'` are bijective, and the
isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` that they induce
(`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`) differ by a positive factor. -/
theorem eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁'] [FiniteDimensional ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₂']
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    {ι₁' : S₁' →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂' : S₂' →L[ℝ] Lp V 2 stripMeasure} {T' : ℝ}
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T' < (endLiftCoord z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁' : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁'}
    (hQ₁' : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    {Q₂' : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₂' : (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
      (Q' : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ)))
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
                (w R))).comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ)))
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R)
                (w R))).comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∃ (h : Function.Bijective
            (endLiftBandChart.endGluingKerMap farEndTransfer
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hQ))
          (h' : Function.Bijective
            (endLiftBandChart.endGluingKerMap farEndTransfer
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)) hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective (((jetOperator 2
            (volume.restrict (univ : Set (ℝ × ℝ)))
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁))
            (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
              (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)).comp
              (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective (((jetOperator 2
            (volume.restrict (univ : Set (ℝ × ℝ)))
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod ι₁'))
            (hA₂' : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
              (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) Hv v ζ)).comp
              (CylinderSobolev.H1 V).subtypeL).coprod ι₂')) t,
            floerCylinderEndGluingDetLineEquiv ω hHv hJe hv hvB hQ' hA₁' hA₂' h' t =
              c • floerCylinderEndGluingDetLineEquiv ω hHv hJe hv hvB hQ hA₁ hA₂ h t := by
  obtain ⟨hRot, -, hFv⟩ := memLp_endRotation_and_floerJetCoeff ω hHv hJe hv hvB
  obtain ⟨B, hglued⟩ := hglued
  obtain ⟨δ, hδ, R₀, hpos⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers hM
      (hRot.clm_comp ∞ hFv) hMG hNG hι₁ hι₂ hι₁' hι₂' hQ₁ hQ₂ hQ₁' hQ₂' B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQC hQ'C
  obtain ⟨h, h', c, hc, hct⟩ := hpos R hR _ hM' hM'B hcore hend Q Q' hQ hQ' hQC hQ'C
  -- Both isomorphisms are the gluing isomorphisms at the end after the same isomorphism
  -- `det D_v ≃ det N` on the second factor.
  refine ⟨h, h', c, hc, fun hA₁ hA₂ hA₁' hA₂' t ↦ ?_⟩
  rw [floerCylinderEndGluingDetLineEquiv_apply, floerCylinderEndGluingDetLineEquiv_apply]
  exact hct hA₁ hA₂ hA₁' hA₂' _

/-- **For long necks the glued orientation along the pre-glued plane does not depend on
the choices.** Under the hypotheses of `eventually_forall_endGluingKerMap_bijective_preglueEnd`,
let `(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers of `D_u` and of
the reading `N` of `D_v` in the end lift, supported away from the glued end and making the
stabilized operators onto with bounded right inverses. Then for every bound `C₁` and every large
gluing parameter `R`, and any right inverses `Q` and `Q'` of norm at most `C₁` of `D_{w_R}`
stabilized by the glued stabilizers of the first and of the second choice, the gluing maps along
`Q` and `Q'` are bijective, and the isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` that they
induce (`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`) differ by a positive factor.
So over `ℝ` they transport an orientation of `det D_u ⊗ det D_v` to the same orientation of
`det D_{w_R}`. This is
`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued` for the
coefficient fields of `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`. -/
theorem eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_preglueEnd_apply_eq_smul
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁'] [FiniteDimensional ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₂']
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T < (endLiftCoord z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    {ι₁' : S₁' →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))}
    {ι₂' : S₂' →L[ℝ] Lp V 2 stripMeasure} {T' : ℝ}
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
      T' < (endLiftCoord z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁' : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight × S₁'}
    (hQ₁' : (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    {Q₂' : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₂' : (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)).comp
      (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight × (S₁ × S₂))
      (Q' : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
        ConformalSobolev.H1 V univ cylindricalWeight × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ)))
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueEnd x u v R))).comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict (univ : Set (ℝ × ℝ)))
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
                (preglueEnd x u v R))).comp
            (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
              (endLiftBandChart.endGluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∃ (h : Function.Bijective
            (endLiftBandChart.endGluingKerMap farEndTransfer
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
              (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)) hQ))
          (h' : Function.Bijective
            (endLiftBandChart.endGluingKerMap farEndTransfer
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)
              (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
                (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)) hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective (((jetOperator 2
            (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)).comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
                ι₁))
            (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective (((jetOperator 2
            (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u)).comp
              (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
                ι₁'))
            (hA₂' : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂')) t,
            floerCylinderEndGluingDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv hvB hQ' hA₁' hA₂' h' t =
              c • floerCylinderEndGluingDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv hvB hQ hA₁ hA₂ h t := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued ω
    (Hv := fun p ↦ H p.2) (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv hvB hM hMG hNG
    (Ks' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (w := preglueEnd x u v) hglued hι₁ hι₂ hQ₁ hQ₂ hι₁' hι₂' hQ₁' hQ₂' C₁

end Stabilizer

/-- If the pregluing of the kernels of `D_u` and `D_v` followed by the projection
`p ↦ p - Q (D_{w_R} p)` is a bijection onto `ker D_{w_R}`, then so is the gluing map of the
stabilized kernels of the operators of the coefficient fields, the one of `D_v` rotated in the end
chart, along the right inverse `Q × 0`. -/
theorem bijective_endGluingKerMap_preglueEnd (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective (endLiftBandChart.endGluingKerMap farEndTransfer
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω endLiftBandChart R hQ)) := by
  -- The rotation of the end lift is the rotation by `(cos (2π t), sin (2π t))`.
  have hN : (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v ζ)) = fun ζ ↦ ((Je ζ.2 (v ζ)).rotation
          (Real.cos (2 * Real.pi * ζ.2), Real.sin (2 * Real.pi * ζ.2))).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v ζ) := by
    simp only [endRotation_def]
  rw [hN]
  exact bijective_endGluingKerMap_rotation_comp_floerJetCoeff ω endLiftBandChart farEndTransfer hHv
    hJe hv (e := fun ζ ↦ (Real.cos (2 * Real.pi * ζ.2), Real.sin (2 * Real.pi * ζ.2)))
    (by fun_prop) (fun _ ↦ Real.cos_sq_add_sin_sq _) hvB R hQ h

/-- **The determinant-line isomorphism along the pre-glued PSS plane.** Let `D_u` be the
linearized operator of a map `u` of the plane for the cylindrical weight, and `D_v` that of a
solution `v` of the Floer equation of a Hamiltonian `H_{(s, t)}` on the cylinder, both onto with
finite-dimensional kernels, as for regular pieces. Let `Q` be a right inverse of the linearized
operator `D_{w_R}` of Floer data `(J, K'_s, K'_t)` along a map `w_R`, such that the pregluing of the
kernels at the gluing parameter `R` followed by the projection `p ↦ p - Q (D_{w_R} p)` is a
bijection `ker D_u × ker D_v → ker D_{w_R}`. Along the pre-glued plane `w_R = preglueEnd x u v R`,
this holds for long necks and right inverses of bounded norm, for a Floer cylinder `v` with the
data of `u` (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`). This is
the ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

of the gluing of a cylinder into the end of the plane
(`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`) for the stabilizations by the zero
maps on `Unit` and the right inverse `Q × 0`, between the identifications of `det D_u` and
`det D_{w_R}` with the determinant lines of the operators of their coefficient fields. -/
noncomputable def preglueEndDetLineEquiv (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V univ cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
          ConformalSobolev.H1 V univ cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w :
          ConformalSobolev.H1 V univ cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
          ConformalSobolev.H1 V univ cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))).detLine :=
  have :=
    finiteDimensional_ker_jetOperator_endRotation_comp_floerJetCoeff ω hHv hJe hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff univ cylindricalWeight ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  -- The stabilized gluing map is a bijection, since the gluing map of the kernels is.
  have hb := bijective_endGluingKerMap_preglueEnd ω hHv hJe hv hvB R hQ h
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := univ)
          (ρ := cylindricalWeight) ω _ Ks Kt u))) (LinearEquiv.refl ℝ _)).trans
    ((floerCylinderEndGluingDetLineEquiv ω hHv hJe hv hvB
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω endLiftBandChart R hQ)
      (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
      (surjective_jetOperator_endRotation_comp_floerJetCoeff_coprod_zero ω hHv hJe hv hvB
        hDv) hb).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := univ)
          (ρ := cylindricalWeight) ω _ Ks' Kt' w)).symm))

/-- `TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv` is the gluing isomorphism of a cylinder
into the end of the plane for any stabilizers
(`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`) at the stabilizations by the zero maps
on `Unit` and the right inverse `Q × 0`, between the identifications of `det D_u` and `det D_{w_R}`
with the determinant lines of the operators of their coefficient fields. So
`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv` is the case of the zero stabilizers on `Unit` of
`TauCeti.Floer.PSSPlane.floerCylinderEndGluingDetLineEquiv`. -/
theorem preglueEndDetLineEquiv_apply (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator univ
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) farEndTransfer R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker]
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w)).comp
        (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
          (endLiftBandChart.endGluedStabilizer
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))))
            (0 : Unit →L[ℝ] Lp V 2 stripMeasure) R)))
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict (univ : Set (ℝ × ℝ)))
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V univ cylindricalWeight).subtypeL).coprod
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))))))
    (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 stripMeasure)))
    (hb : Function.Bijective (endLiftBandChart.endGluingKerMap farEndTransfer
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ'))
    (t : ((ω.floerConformalSobolevOperator univ cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V univ cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))) :
          ConformalSobolev.H1 V univ cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine) :
    preglueEndDetLineEquiv ω hHv hJe hv hvB hDu hDv R hQ h t =
      LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := univ)
          (ρ := cylindricalWeight) ω _ Ks' Kt' w).symm)
        (floerCylinderEndGluingDetLineEquiv ω hHv hJe hv hvB hQ' hA₁ hA₂ hb
          (TensorProduct.congr
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := univ)
                (ρ := cylindricalWeight) ω _ Ks Kt u))) (LinearEquiv.refl ℝ _) t)) :=
  (rfl)

/-- **For long necks the glued orientation of regular pieces does not depend on the right inverse,
for a glued coefficient field.** Under the hypotheses of
`eventually_forall_endGluingKerMap_bijective_of_glued` on the coefficient fields, let `D_u` and
`D_v` have bounded right inverses `Q_u` and `Q_v`, and fix a bound `C₁`. For every large gluing
parameter `R` and any two right inverses `Q` and `Q'` of `D_{w_R}` with `‖Q‖ ≤ C₁` and
`‖Q'‖ ≤ C₁`, the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from
`Q'` (`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`) differ by a positive factor. Here `h` and
`h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take
as hypotheses. This is the case of the zero stabilizers on `Unit` of
`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued`. -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (realChart positive.cylindricalEndLift (s, t))).comp
          (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t))) G atTop (Icc 0 1))
    (hNG : TendstoUniformlyOn (Function.curry fun ζ ↦ (endRotation (Je ζ.2 (v ζ)) ζ.2).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) G atBot (Icc 0 1))
    {Ks' Kt' : ℝ → ℝ × ℝ → V → ℝ} {w : ℝ → ℝ × ℝ → V}
    (hglued : ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))),
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z‖ ≤ B) ∧
      (∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (endLiftCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)
            (realChart positive.cylindricalEndLift ζ)).comp
              (endLiftBandChart.transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endRotation (Je ζ.2 (v (ζ.1 - 2 * R, ζ.2))) ζ.2).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) Hv v (ζ.1 - 2 * R, ζ.2))‖ ≤ δ))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator univ cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) (Ks' R) (Kt' R) (w R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω hHv hJe (J := J) (Ks := Ks) (Kt := Kt) (u := u) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ' h'
                t =
              c • preglueEndDetLineEquiv ω hHv hJe (J := J) (Ks := Ks) (Kt := Kt) (u := u) hv
                hvB (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R
                hQ h t := by
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff univ cylindricalWeight ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endRotation_comp_floerJetCoeff ω hHv hJe hv hvB
  have hQu' := hQu
  rw [floerConformalSobolevOperator_def] at hQu'
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`; the rotation of the
  -- end lift is the rotation by `(cos (2π t), sin (2π t))`.
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu'
  obtain ⟨Q₂, hQ₂⟩ := exists_jetOperator_rotation_comp_floerJetCoeff_coprod_zero_comp_eq_id ω hHv
    hJe hv (e := fun ζ ↦ (Real.cos (2 * Real.pi * ζ.2), Real.sin (2 * Real.pi * ζ.2)))
    (by fun_prop) (fun _ ↦ Real.cos_sq_add_sin_sq _) hvB hQv
  simp only [← endRotation_def] at hQ₂
  have hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict (univ : Set (ℝ × ℝ))), (0 : ℝ) <
      (endLiftCoord z).1 →
        (0 : Unit →L[ℝ] Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ)))) σ z = 0 :=
    fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ
  have hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -(0 : ℝ) →
      (0 : Unit →L[ℝ] Lp V 2 stripMeasure) σ ζ = 0 :=
    fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ
  -- The case of the zero stabilizers on `Unit` of the independence of the choices.
  filter_upwards [eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_apply_eq_smul_of_glued
    ω hHv hJe hv hvB hM hMG hNG hglued hι₁ hι₂ hQ₁ hQ₂ hι₁ hι₂ hQ₁ hQ₂ C₁] with R hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', c, hc, hct⟩ := hR _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω endLiftBandChart R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω endLiftBandChart R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  have hA₁ := (rightInverse_of_comp hQ₁).surjective
  have hA₂ := (rightInverse_of_comp hQ₂).surjective
  refine ⟨c, hc, fun t ↦ ?_⟩
  rw [preglueEndDetLineEquiv_apply (hb := hb') (hA₁ := hA₁) (hA₂ := hA₂),
    preglueEndDetLineEquiv_apply (hb := hb) (hA₁ := hA₁) (hA₂ := hA₂)]
  exact (congrArg _ (hct hA₁ hA₂ hA₁ hA₂ _)).trans (LinearEquiv.map_smul _ _ _)

/-- **For long necks the glued orientation along the pre-glued plane does not depend on the
right inverse.** Under the hypotheses of
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`, where `D_u` and `D_v`
have bounded right inverses `Q_u` and `Q_v`, fix a bound `C₁`. For every large gluing parameter `R`
and any two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along the pre-glued
plane `w_R = preglueEnd x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.Floer.PSSPlane.preglueEndDetLineEquiv`) differ by a positive factor, so they carry an
orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are
the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), and such right
inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`). This is
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued` for the coefficient
fields of `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`. -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul
    (ω : SymplecticForm V) {H : ℝ → V → ℝ} (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H))
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiff ℝ 1 fun q : (ℝ × ℝ) × V ↦ (J q.1 q.2).toLinearMap.toContinuousLinearMap)
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (realChart positive.cylindricalEndLift ζ) = Je ζ.2)
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiff ℝ 1 u)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (realChart positive.cylindricalEndLift ζ) (u (realChart positive.cylindricalEndLift ζ)))
      (ω.perturbedFDeriv
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u
        (realChart positive.cylindricalEndLift ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ realChart positive.cylindricalEndLift) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ realChart positive.cylindricalEndLift) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u) ∞
        (volume.restrict (univ : Set (ℝ × ℝ))))
    {Qu : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
      ConformalSobolev.H1 V univ cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator univ cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            u).comp Qu = ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator univ
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ H p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict (univ : Set (ℝ × ℝ))) →L[ℝ]
          ConformalSobolev.H1 V univ cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator univ
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          univ cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
            (preglueEnd x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe (J := J)
                (Ks := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
                (Kt := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x
                  Complex.I) (u := u) hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ' h' t =
              c • preglueEndDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe (J := J)
                (Ks := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
                (Kt := fun z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x
                  Complex.I) (u := u) hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ h t := by
  obtain ⟨-, hMG, hNG, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH hHs hJe hJ hT₀ hJeq
      hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  exact eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_glued ω
    (Hv := fun p ↦ H p.2) (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJe hv hvB hM hMG hNG
    (Ks' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x 1)
    (Kt' := fun _ z x ↦ positive.perturbation H (Complex.equivRealProdCLM.symm z) x Complex.I)
    (w := preglueEnd x u v) hglued hQu hQv C₁

end TauCeti.Floer.PSSPlane
