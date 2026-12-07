/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.DetLine

/-!
# The determinant line of the linearized operator along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, whose
end `q` converges exponentially to a one-periodic orbit `x`, and let `v` be a Floer cylinder
breaking off that end at `x`. The moduli spaces of pairs of pants are oriented through the
determinant lines of their linearized operators, and near the boundary of a one-dimensional moduli
space the glued solutions lie near the pre-glued pair of pants `w_R = preglueEnd q x u v R`
(`TauCeti.Floer.preglueEnd`). Comparing the orientation of the glued solutions with the product
orientation of the broken configuration `(u, v)` needs an isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

between the determinant lines of the linearized operators `D_u` and `D_{w_R}` on `W^{1,2}_0(S)` of
the cylindrical weight and of `D_v : W^{1,2}(ℝ × S¹) → L²`, whose action on orientations does
not depend on auxiliary choices. This file constructs it from the gluing isomorphism of
determinant lines at an end (`TauCeti.Floer.endGluingDetLineEquiv`), in the namespace
`TauCeti.SymplecticForm`.

* **The cylinder read in the end chart.** Read in the positive end chart of `q`, the operator
  glued into the end is not `D_v` but `N = G ∘ D_v`, where `G = a' + b' J_t(v)` is the rotation of
  the chart (`TauCeti.Floer.endModelRotation`). Multiplication by `G` is an isomorphism of `L²`,
  with inverse the multiplication by `a' - b' J_t(v)`, so `N` has the kernel of `D_v` and an
  isomorphic cokernel, which gives `det D_v ≃ det N`
  (`TauCeti.SymplecticForm.detLineEndModelRotationEquiv`).
* **The gluing isomorphism.** For an operator `D` on the pair of pants, stabilized by `ι₁`, the
  operator `N` stabilized by `ι₂`, and a right inverse `Q` of the operator `D'` stabilized by the
  glued stabilizer with a bijective gluing map, the gluing isomorphism at the end `q` composed
  with `det D_v ≃ det N` is an isomorphism `det D ⊗ det D_v ≃ det D'`
  (`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`).
* **Long necks.** For `D = D_u` and `D' = D_{w_R}`, and every bound `C`, the gluing map along
  every right inverse of norm at most `C` is bijective for every large `R`
  (`eventually_forall_bijective_endGluingKerMap_preglueEnd`, in the namespace
  `TauCeti.SymplecticForm`), so the isomorphism exists. For two choices of stabilizers and
  right inverses of norm at most `C`, the two isomorphisms
  `det D_u ⊗ det D_v ≃ det D_{w_R}` differ by a positive factor for every large `R`
  (`eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_preglueEnd_eq_smul`, in the namespace
  `TauCeti.SymplecticForm`): the orientation of `det D_{w_R}` glued from orientations of `det D_u`
  and `det D_v` depends neither on the stabilizers nor on the right inverses.

The hypotheses on `u`, `v` and the Floer data are those of
`TauCeti.SymplecticForm.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`,
which shows that the coefficient field of `D_{w_R}` is glued from those of `D_u` and of `N`, the
hypothesis of the gluing theorems at an end.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing, stabilization and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of the pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TensorProduct TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The determinant line of a Floer cylinder read in the end chart.** Let `v` be a `C¹` map of
the cylinder whose linearized operator `D_v : W^{1,2}(ℝ × S¹) → L²` for the end datum
`H'_q(t) dt` and the structures `J_q(t)` has bounded coefficients. Read in the positive end chart
of `q`, `D_v` becomes the operator `N` of its coefficient field followed by the rotation
`G = a' + b' J_t(v)` of the chart (`TauCeti.Floer.endModelRotation`). Multiplication by `G` is an
isomorphism of `L²`, so `N = G ∘ D_v` has the kernel of `D_v` and the cokernel of `D_v` mapped by
`G`; this is the induced isomorphism `det D_v ≃ det N` (`LinearMap.detLineCongr`). -/
noncomputable def detLineEndModelRotationEquiv (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv) :
    ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 stripMeasure fun ζ ↦
          (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
            (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL :
            CylinderSobolev.H1 V →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.H1 V →ₗ[ℝ] Lp V 2 stripMeasure).detLine :=
  LinearMap.detLineCongr _ (LinearEquiv.refl ℝ _)
    (ContinuousLinearEquiv.ofContinuousLinearMap
      (Lp.operatorMultiplication 2
        ((memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).1.toLp _))
      (Lp.operatorMultiplication 2
        ((memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).2.1.toLp _))
      (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id _ _
        (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ))
      (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id _ _
        (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ))).toLinearEquiv
    (by
      -- `N` is `D_v` followed by the multiplication by `G`, which is the forward map of the
      -- equivalence; both sides of the square are this composite.
      rw [floerSobolevOperator_def, jetOperator_comp_eq_operatorMultiplication_comp
        (memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).1
        (memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).2.2]
      rfl)

/-- `TauCeti.SymplecticForm.detLineEndModelRotationEquiv` is the transport of determinant lines
along the identity of `W^{1,2}` and the multiplication by the rotation of the end chart. -/
theorem detLineEndModelRotationEquiv_def (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv) :
    ω.detLineEndModelRotationEquiv q hHs hJq hv hvB = LinearMap.detLineCongr _
      (LinearEquiv.refl ℝ _)
      (ContinuousLinearEquiv.ofContinuousLinearMap
        (Lp.operatorMultiplication 2
          ((memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).1.toLp _))
        (Lp.operatorMultiplication 2
          ((memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).2.1.toLp _))
        (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id _ _
          (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ))
        (Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id _ _
          (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ))).toLinearEquiv
      (by
        rw [floerSobolevOperator_def, jetOperator_comp_eq_operatorMultiplication_comp
          (memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).1
          (memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).2.2]
        rfl) :=
  (rfl)

section Gluing

attribute [local instance] finiteDimensional_ker_coprod

variable {S₁ S₂ : Type*} [NormedAddCommGroup S₁] [NormedSpace ℝ S₁] [FiniteDimensional ℝ S₁]
  [NormedAddCommGroup S₂] [NormedSpace ℝ S₂] [FiniteDimensional ℝ S₂]

/-- **The determinant-line isomorphism of gluing a Floer cylinder into an end of the pair of
pants.** Let `D` and `D'` be the operators on `W^{1,2}_0(S)` of the coefficient fields `M` and
`M'` on the pair of pants, and let `v` be a Floer cylinder of the end datum of `q`, with linearized
operator `D_v` and its reading `N = G ∘ D_v` in the end chart
(`TauCeti.SymplecticForm.detLineEndModelRotationEquiv`). Let `D` and `N`, stabilized by `ι₁` and
`ι₂`, be onto, and let the gluing map along a right inverse `Q` of `D'` stabilized by the glued
stabilizer be bijective. The gluing isomorphism at the end `q`
(`TauCeti.Floer.endGluingDetLineEquiv`) after `det D_v ≃ det N` on the second factor is the
isomorphism `det D ⊗ det D_v ≃ det D'`. -/
noncomputable def floerCylinderEndGluingDetLineEquiv (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ)) :
    (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
          Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
        CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M').comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
          Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine :=
  (TensorProduct.congr (LinearEquiv.refl ℝ _)
    (ω.detLineEndModelRotationEquiv q hHs hJq hv hvB)).trans (endGluingDetLineEquiv hQ h₁ h₂ h)

/-- `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` is the gluing isomorphism at the
end after the isomorphism `det D_v ≃ det N` on the second factor. -/
theorem floerCylinderEndGluingDetLineEquiv_apply (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ)) (t) :
    ω.floerCylinderEndGluingDetLineEquiv q hHs hJq hv hvB hQ h₁ h₂ h t =
      endGluingDetLineEquiv hQ h₁ h₂ h (TensorProduct.congr (LinearEquiv.refl ℝ _)
        (ω.detLineEndModelRotationEquiv q hHs hJq hv hvB) t) :=
  (rfl)

/-- On pure tensors, `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` glues the first
factor with the image of the second in `det N`. -/
theorem floerCylinderEndGluingDetLineEquiv_tmul (ω : SymplecticForm V) (q : Puncture)
    {H : Puncture → ℝ → V → ℝ} (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {Bv : ℝ}
    (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {M M' : ℝ × ℝ → V × V × V →L[ℝ] V}
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure}
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    {R : ℝ} {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂)}
    (hQ : Function.RightInverse Q (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      M').comp (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
    (h₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod ι₁))
    (h₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
    (h : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ)) (a b) :
    ω.floerCylinderEndGluingDetLineEquiv q hHs hJq hv hvB hQ h₁ h₂ h (a ⊗ₜ b) =
      endGluingDetLineEquiv hQ h₁ h₂ h (a ⊗ₜ ω.detLineEndModelRotationEquiv q hHs hJq hv hvB b) :=
  (rfl)

/-- **For long necks the gluing map along the pre-glued pair of pants is bijective.** Under the
hypotheses of `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`, let
`ι₁` and `ι₂` be finite-dimensional stabilizers of `D_u` and of the reading `N = G ∘ D_v` of `D_v`
in the end chart, supported away from the glued ends, such that the stabilized operators have
bounded right inverses. Then for every bound `C` and every large gluing parameter `R`, the gluing
map `E₁ × E₂ → E'` (`TauCeti.ConformalBandChart.endGluingKerMap`) of the stabilized kernels along
every right inverse `Q` of norm at most `C` of `D_{w_R}` stabilized by the glued stabilizer is a
bijection, so that `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv` is defined along
`Q`. -/
theorem eventually_forall_bijective_endGluingKerMap_preglueEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R))),
      ‖Q‖ ≤ C₁ → Function.Bijective
        ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ) := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨δ, hδ, R₀, hbij⟩ :=
    exists_forall_ge_forall_endGluingKerMap_bijective q hM hN hMG hNG hι₁ hι₂ hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  exact hbij R hR _ hM' hM'B hcore hend

/-- **For long necks the glued orientation along the pre-glued pair of pants does not depend on
the choices.** Under the hypotheses of `eventually_forall_bijective_endGluingKerMap_preglueEnd`,
let `(ι₁, ι₂)` and `(ι₁', ι₂')` be two choices of finite-dimensional stabilizers of `D_u` and of
the reading `N` of `D_v` in the end chart, supported away from the glued ends and making the
stabilized operators onto with bounded right inverses. Then for every bound `C` and every large
gluing parameter `R`, and any right inverses `Q` and `Q'` of norm at most `C` of `D_{w_R}`
stabilized by the glued stabilizers of the first and of the second choice, the gluing maps along
`Q` and `Q'` are bijective, and the isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` that they
induce (`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`) differ by a positive factor.
So over `ℝ` they transport an orientation of `det D_u ⊗ det D_v` to the same orientation of
`det D_{w_R}`. -/
theorem eventually_exists_pos_floerCylinderEndGluingDetLineEquiv_preglueEnd_eq_smul
    {S₁' S₂' : Type*} [NormedAddCommGroup S₁'] [NormedSpace ℝ S₁'] [FiniteDimensional ℝ S₁']
    [NormedAddCommGroup S₂'] [NormedSpace ℝ S₂'] [FiniteDimensional ℝ S₂']
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJqp : Periodic Jq 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart q ζ) = Jq ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart q ζ) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y 1) ∧
      Kt (positiveEndChart q ζ) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart q ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart q ζ) (u (positiveEndChart q ζ)))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart q ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(u ∘ positiveEndChart q) (s, t) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ positiveEndChart q) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {ι₁ : S₁ →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂ : S₂ →L[ℝ] Lp V 2 stripMeasure} {T : ℝ}
    (hι₁ : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T < (positiveEndCoord q z).1 → ι₁ σ z = 0)
    (hι₂ : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T → ι₂ σ ζ = 0)
    {Q₁ : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁}
    (hQ₁ : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁).comp Q₁ = ContinuousLinearMap.id ℝ _)
    {Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂}
    (hQ₂ : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂).comp Q₂ = ContinuousLinearMap.id ℝ _)
    {ι₁' : S₁' →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)}
    {ι₂' : S₂' →L[ℝ] Lp V 2 stripMeasure} {T' : ℝ}
    (hι₁' : ∀ σ, ∀ᵐ z ∂(volume.restrict thricePuncturedSphereReal),
      T' < (positiveEndCoord q z).1 → ι₁' σ z = 0)
    (hι₂' : ∀ σ, ∀ᵐ ζ ∂stripMeasure, ζ.1 < -T' → ι₂' σ ζ = 0)
    {Q₁' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × S₁'}
    (hQ₁' : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
        ι₁').comp Q₁' = ContinuousLinearMap.id ℝ _)
    {Q₂' : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × S₂'}
    (hQ₂' : (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod
        ι₂').comp Q₂' = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
      (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop, ∀ (Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁ × S₂))
      (Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (S₁' × S₂'))
      (hQ : Function.RightInverse Q (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁ ι₂ R)))
      (hQ' : Function.RightInverse Q' (((jetOperator 2
          (volume.restrict thricePuncturedSphereReal)
            (ω.floerConformalJetCoeff cylindricalWeight
              (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
                (preglueEnd q x u v R))).comp
            (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
              ((positiveEndBandChart q).endGluedStabilizer ι₁' ι₂' R))),
      ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∃ (h : Function.Bijective
            ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ))
          (h' : Function.Bijective
            ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
              (ω.floerConformalJetCoeff cylindricalWeight
                (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
              (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
                (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
                  (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ'))
          (c : ℝ), 0 < c ∧
          ∀ (hA₁ : Function.Surjective (((jetOperator 2
            (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
                ι₁))
            (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂))
            (hA₁' : Function.Surjective (((jetOperator 2
            (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
              (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
                ι₁'))
            (hA₂' : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
          (CylinderSobolev.H1 V).subtypeL).coprod ι₂')) t,
            ω.floerCylinderEndGluingDetLineEquiv q hHs hJq hv hvB hQ' hA₁' hA₂' h' t =
              c • ω.floerCylinderEndGluingDetLineEquiv q hHs hJq hv hvB hQ hA₁ hA₂ h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨δ, hδ, R₀, hpos⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_stabilizers q hM hN hMG
      hNG hι₁ hι₂ hι₁' hι₂' hQ₁ hQ₂ hQ₁' hQ₂' B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQC hQ'C
  obtain ⟨h, h', c, hc, hct⟩ := hpos R hR _ hM' hM'B hcore hend Q Q' hQ hQ' hQC hQ'C
  -- Both isomorphisms are the gluing isomorphisms at the end after the same isomorphism
  -- `det D_v ≃ det N` on the second factor.
  refine ⟨h, h', c, hc, fun hA₁ hA₂ hA₁' hA₂' t ↦ ?_⟩
  rw [floerCylinderEndGluingDetLineEquiv_apply, floerCylinderEndGluingDetLineEquiv_apply]
  exact hct hA₁ hA₂ hA₁' hA₂' _

end Gluing

end TauCeti.SymplecticForm
