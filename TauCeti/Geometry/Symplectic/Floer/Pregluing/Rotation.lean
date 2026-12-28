/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Kernel
public import TauCeti.Geometry.Symplectic.Floer.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The cylinder piece read through a rotation by unit vectors

When a Floer cylinder `v` is glued into an end of a domain, its linearized operator `D_v` is read
in the chart of that end. The chart rotates the target: read in it, the operator of the cylinder
piece is the coefficient field of `D_v` followed by the rotation `e₁ + e₂ J_t(v)` of `J_t(v)` by a
continuous field `e = (e₁, e₂)` of unit vectors on the cylinder
(`TauCeti.AlmostComplexStructure.rotation`). This is the case at the ends of the pair of pants
(the rotation `TauCeti.Floer.endModelRotation` of the end model), of the PSS planes
(`TauCeti.Floer.PSSPlane.endRotation`) and at the input ends of a sphere with moving input ends.
The rotation is invertible, with inverse the rotation of `-J_t(v)` by `e`, so the rotated operator
shares the properties of `D_v` that the gluing of determinant lines needs. In the namespace
`TauCeti.SymplecticForm`:

* `ker_jetOperator_rotation_comp_floerJetCoeff`: the rotated operator has the kernel of `D_v`, so it
  has a finite-dimensional kernel when `D_v` has
  (`finiteDimensional_ker_jetOperator_rotation_comp_floerJetCoeff`).
* `surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero`: stabilized by the zero map on
  `Unit`, it is onto when `D_v` is, and it has a right inverse when `D_v` has
  (`exists_jetOperator_rotation_comp_floerJetCoeff_coprod_zero_comp_eq_id`).
* `bijective_endGluingKerMap_rotation_comp_floerJetCoeff`: at the end of a band chart, the gluing
  map of the stabilized kernels, with the rotated cylinder piece, is a bijection when the pregluing
  of the kernels of the pieces followed by the projection onto the kernel of the glued operator is.

The target is a symplectic vector space.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
-/

public section

open Set Function MeasureTheory
open scoped ENNReal

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-- **The cylinder piece read through a rotation has the kernel of `D_v`.** Let `e` be a continuous
field of unit vectors on the cylinder. The operator of the coefficient field of `D_v` followed by
the rotation of `J_t(v)` by `e` (`TauCeti.AlmostComplexStructure.rotation`) has the kernel of
`D_v`, since the rotation is injective. Here `D_v` is the linearized operator on `W^{1,p}` of the
Floer data `(J_t, 0, H_{(s, t)})` along `v`, for a jointly `C²` Hamiltonian `H_{(s, t)}`. -/
theorem ker_jetOperator_rotation_comp_floerJetCoeff (ω : SymplecticForm V) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {e : ℝ × ℝ → ℝ × ℝ} (hec : Continuous e)
    (he : ∀ ζ, (e ζ).1 ^ 2 + (e ζ).2 ^ 2 = 1)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ((jetOperator p stripMeasure fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (e ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.W1p V p).subtypeL).ker =
      (ω.floerSobolevOperator p (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker := by
  obtain ⟨hRot, -, hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hec he hvB
  rw [floerSobolevOperator_def]
  exact ker_jetOperator_comp_comp hRot hFv
    (.of_forall fun ζ ↦ Function.LeftInverse.injective
      (DFunLike.congr_fun ((Jq ζ.2 (v ζ)).rotation_neg_comp_rotation (he ζ)))) _

/-- **The cylinder piece read through a rotation has a finite-dimensional kernel when `D_v` has.**
For a continuous field `e` of unit vectors on the cylinder, the operator of the coefficient field
of `D_v` followed by the rotation of `J_t(v)` by `e` has the kernel of `D_v`
(`TauCeti.SymplecticForm.ker_jetOperator_rotation_comp_floerJetCoeff`). -/
theorem finiteDimensional_ker_jetOperator_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {e : ℝ × ℝ → ℝ × ℝ} (hec : Continuous e)
    (he : ∀ ζ, (e ζ).1 ^ 2 + (e ζ).2 ^ 2 = 1)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker] :
    FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (e ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker := by
  rw [ker_jetOperator_rotation_comp_floerJetCoeff ω 2 hHv hJq hv hec he hvB]
  infer_instance

/-- **The cylinder piece read through a rotation is onto when `D_v` is.** For a continuous field
`e` of unit vectors on the cylinder, if `D_v` is onto, so is the operator of its coefficient field
followed by the rotation of `J_t(v)` by `e`, stabilized by the zero map on `Unit`: it is `D_v`
followed by an invertible multiplication, whose inverse is the rotation of `-J_t(v)` by `e`. -/
theorem surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {e : ℝ × ℝ → ℝ × ℝ} (hec : Continuous e)
    (he : ∀ ζ, (e ζ).1 ^ 2 + (e ζ).2 ^ 2 = 1)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v)) :
    Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      ((Jq ζ.2 (v ζ)).rotation (e ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 stripMeasure)) := fun y ↦ by
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hec he hvB
  -- Multiplication by the inverse rotation followed by the rotation is the identity.
  have hinv := Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id (p := 2)
    hRot' hRot (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_comp_rotation_neg (he ζ))
  obtain ⟨ξ, hξ⟩ := hDv (Lp.operatorMultiplication 2 (hRot'.toLp _) y)
  rw [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hξ
  refine ⟨(ξ, ()), ?_⟩
  simpa [jetOperator_comp_eq_operatorMultiplication_comp hRot hFv, hξ] using
    DFunLike.congr_fun hinv y

/-- **The cylinder piece read through a rotation has a right inverse when `D_v` has.** For a
continuous field `e` of unit vectors on the cylinder, a right inverse `Q_v` of `D_v` gives a right
inverse of the operator of its coefficient field followed by the rotation of `J_t(v)` by `e`,
stabilized by the zero map on `Unit`: `Q_v × 0` preceded by multiplication by the inverse rotation,
of `-J_t(v)` by `e`. -/
theorem exists_jetOperator_rotation_comp_floerJetCoeff_coprod_zero_comp_eq_id
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {e : ℝ × ℝ → ℝ × ℝ} (hec : Continuous e)
    (he : ∀ ζ, (e ζ).1 ^ 2 + (e ζ).2 ^ 2 = 1)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    ∃ Q : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × Unit,
      (((jetOperator 2 stripMeasure fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (e ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 stripMeasure)).comp Q =
        ContinuousLinearMap.id ℝ _ := by
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hec he hvB
  rw [floerSobolevOperator_def] at hQv
  exact ⟨_, (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_comp_rotation_neg (he ζ)) hQv)⟩

/-- **Gluing the kernels at the end of a band chart, with the cylinder piece read through a
rotation.** Let `B` be a band chart of `U`, `Tr` a transfer of cylinder sections to `U`, and `e` a
continuous field of unit vectors on the cylinder. If the pregluing of the kernels of `D_u` and
`D_v` at the end of `B` followed by the projection `p ↦ p - Q (D_w p)` is a bijection onto
`ker D_w`, then so is the gluing map of the stabilized kernels of the operators of the coefficient
fields, the one of `D_v` followed by the rotation of `J_t(v)` by `e`, along the right inverse
`Q × 0`: the rotation does not change the kernel of `D_v`
(`TauCeti.SymplecticForm.ker_jetOperator_rotation_comp_floerJetCoeff`). -/
theorem bijective_endGluingKerMap_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    (B : ConformalBandChart U) (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {e : ℝ × ℝ → ℝ × ℝ} (hec : Continuous e)
    (he : ∀ ζ, (e ζ).1 ^ 2 + (e ζ).2 ^ 2 = 1)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective (B.endGluingKerMap Tr
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (e ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)) := by
  have hker := ker_jetOperator_rotation_comp_floerJetCoeff ω 2 hHv hJq hv hec he hvB
  generalize rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ = hQ'
  revert hQ' hQ h
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact fun hQ h hQ' ↦
    (ConformalBandChart.bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue
      B R hQ hQ').2 h

end TauCeti.SymplecticForm
