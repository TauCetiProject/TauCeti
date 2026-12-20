/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.Prod
public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.DetLine
public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.InputEnd
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart.Gluing
import TauCeti.Algebra.Ring.Periodic
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Gluing.DetLine
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along a sphere with moving input ends pre-glued at an input end

A sphere with moving input ends is the plane minus the centers `c j` of its input ends, with
nonzero scales `a j`, and an output end at `∞`; the associativity family of the pair-of-pants
product lives on such spheres. The input end `i` is the end `0` of the pair of pants moved by
`A(w) = c i + a i w`, read in the chart `ψ_i = A ∘ φ'_0`
(`TauCeti.Floer.movingEndChart c a (some i)`). At the boundary of a one-dimensional moduli space a
member `u` breaks off a Floer cylinder `v` at the input end `i`, and the orientation of the glued
solutions near the broken configuration `(u, v)` must be the product of the orientations of the
pieces. Orientations of moduli spaces are orientations of the determinant lines of their
linearized operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0 → L²` on the sphere minus the centers (for the weight
`TauCeti.Floer.movingEndsWeight c`), `D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_w` along a map `w`
glued from `u` and `v` at the input end, such as the pre-glued map
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` (`TauCeti.Floer.preglueAffineEnd`).

Read in the chart `ψ_i`, the operator of the cylinder piece is `D_v` followed by the rotation of
`J_i(t, v)` by the unit tangent `|a i|⁻¹ a i τ₀` of the input end
(`TauCeti.Floer.movingEndsInputUnitTangent`), not by the rotation of the end model of a puncture of
the pair of pants (`TauCeti.Floer.endModelRotation`) through which
`TauCeti.SymplecticForm.preglueEndDetLineEquiv` reads it. This file constructs the isomorphism for
this reading, for regular pieces, and proves that for long necks the orientation it transports is
well defined, in the namespace `TauCeti.SymplecticForm`.

* **The cylinder piece read in the chart.** For a continuous field `e` of unit vectors, the
  operator of `D_v` followed by the rotation of `J_t(v)` by `e` has the kernel of `D_v`
  (`ker_jetOperator_rotation_comp_floerJetCoeff`), and is onto, stabilized by the zero map on
  `Unit`, when `D_v` is (`surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero`): the
  rotation is invertible, with inverse the rotation of `-J_t(v)` by `e`.
* **The isomorphism** (`movingEndsInputGluingDetLineEquiv`). Stabilize `D_u`, the cylinder piece
  and `D_w` by the zero maps on `Unit`; for a right inverse `Q` of `D_w`, `Q × 0` is one of the
  stabilized `D_w` (`TauCeti.SymplecticForm.rightInverse_prod_zero_coprod_endGluedStabilizer_zero`).
  If the pregluing of the kernels at the input end `i` along the far-end transfer
  `TauCeti.Floer.movingEndFarTransfer`, followed by the projection `p ↦ p - Q (D_w p)`, is a
  bijection `ker D_u × ker D_v ≃ ker D_w`, as it is along `w_R` for long necks
  (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`),
  the gluing isomorphism at the end of the band chart of the input end
  (`TauCeti.ConformalBandChart.endGluingDetLineEquiv` for `TauCeti.Floer.movingEndBandChart` at
  `some i`) applies, after the identification of `det D_v` with the determinant line of the
  rotated cylinder piece (`TauCeti.detLineJetOperatorCompEquiv`).
* **Independence of the right inverse**
  (`eventually_forall_exists_pos_movingEndsInputGluingDetLineEquiv_apply_eq_smul`). For regular
  pieces, every bound `C₁` and every large `R`, the isomorphisms along `w_R` built from two right
  inverses of `D_{w_R}` of norm at most `C₁` differ by a positive factor, so they carry an
  orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. This is the
  independence at an end of a sphere with moving input ends
  (`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds`)
  at the input end `i`, applied to the coefficient fields of `D_u`, of the rotated cylinder piece
  and of `D_{w_R}`, which satisfy its hypotheses by
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`.

These are the counterparts at an input end of the statements at the output end in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Pregluing.DetLine`. The target is a
symplectic vector space.

## Main definitions

* `TauCeti.SymplecticForm.movingEndsInputGluingDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_w` of regular pieces at an input end of a sphere with moving input
  ends.

## Main results

In the namespace `TauCeti.SymplecticForm`:

* `ker_jetOperator_rotation_comp_floerJetCoeff`,
  `surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero`: the cylinder piece read through
  a rotation by unit vectors has the kernel of `D_v`, and is onto when `D_v` is.
* `eventually_forall_exists_pos_movingEndsInputGluingDetLineEquiv_apply_eq_smul`: for long necks
  the glued orientation at an input end does not depend on the right inverse.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on spheres with moving punctures in the associativity of the pair-of-pants
  product, and on gluing Floer cylinders to their ends.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ι : Type*} [Fintype ι]

/-! ### The cylinder piece read through a rotation -/

/-- **The cylinder piece read through a rotation has the kernel of `D_v`.** Let `e` be a continuous
field of unit vectors on the cylinder, such as the unit tangent of an input end of a sphere with
moving input ends. The operator of the coefficient field of `D_v` followed by the rotation of
`J_t(v)` by `e` (`TauCeti.AlmostComplexStructure.rotation`) has the kernel of `D_v`, since the
rotation is injective. Here `D_v` is the linearized operator of the Floer data
`(J_t, 0, H_{(s, t)})` along `v`, for a jointly `C²` Hamiltonian `H_{(s, t)}`. -/
theorem ker_jetOperator_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {e : ℝ × ℝ → ℝ × ℝ} (hec : Continuous e)
    (he : ∀ ζ, (e ζ).1 ^ 2 + (e ζ).2 ^ 2 = 1)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ((jetOperator 2 stripMeasure fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (e ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker =
      (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker := by
  obtain ⟨hRot, -, hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hec he hvB
  rw [floerSobolevOperator_def]
  exact ker_jetOperator_comp_comp hRot hFv
    (.of_forall fun ζ ↦ Function.LeftInverse.injective
      (DFunLike.congr_fun ((Jq ζ.2 (v ζ)).rotation_neg_comp_rotation (he ζ)))) _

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
  rw [ker_jetOperator_rotation_comp_floerJetCoeff ω hHv hJq hv hec he hvB]
  infer_instance

/-- Right inverses `Q_u` of `D_u` and `Q_v` of `D_v` give right inverses of the operators of their
coefficient fields stabilized by the zero maps on `Unit`, the one of `D_v` read through the
rotation of `J_t(v)` by a continuous field `e` of unit vectors. -/
private theorem exists_comp_eq_id_coprod_zero_of_rotation (ω : SymplecticForm V)
    {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v) {e : ℝ × ℝ → ℝ × ℝ} (hec : Continuous e)
    (he : ∀ ζ, (e ζ).1 ^ 2 + (e ζ).2 ^ 2 = 1)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {Qu : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQu : (ω.floerConformalSobolevOperator U ρ
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    (∃ Q₁ : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ × Unit,
      (((jetOperator 2 (volume.restrict U) (ω.floerConformalJetCoeff ρ
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
        (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))).comp Q₁ =
        ContinuousLinearMap.id ℝ _) ∧
    ∃ Q₂ : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.H1 V × Unit,
      (((jetOperator 2 stripMeasure fun ζ ↦ ((Jq ζ.2 (v ζ)).rotation (e ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 stripMeasure)).comp Q₂ =
        ContinuousLinearMap.id ℝ _ := by
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJq hv hec he hvB
  rw [floerConformalSobolevOperator_def] at hQu
  rw [floerSobolevOperator_def] at hQv
  exact ⟨⟨_, (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu⟩, _,
    (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
      (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
        (.of_forall fun ζ ↦ (Jq ζ.2 (v ζ)).rotation_comp_rotation_neg (he ζ)) hQv)⟩

/-! ### The gluing isomorphism at an input end -/

/-- If the pregluing of the kernels of `D_u` and `D_v` at the input end `i` followed by the
projection `p ↦ p - Q (D_w p)` is a bijection onto `ker D_w`, then so is the gluing map of the
stabilized kernels of the operators of the coefficient fields, the one of `D_v` rotated by the unit
tangent of the input end, along the right inverse `Q × 0`. -/
private theorem bijective_endGluingKerMap_of_movingEnds (ω : SymplecticForm V) {c a : ι → ℂ}
    (ha : ∀ j, a j ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (i : ι)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict (movingEndsDomain c)) →L[ℝ]
      ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c)}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator (movingEndsDomain c)
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator (movingEndsDomain c)
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator (movingEndsDomain c) (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (movingEndFarTransfer ha hsep hout (some i)) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective ((movingEndBandChart c a (some i) fun j _ ↦ ha j).endGluingKerMap
      (movingEndFarTransfer ha hsep hout (some i))
      (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ)) := by
  have hker := ker_jetOperator_rotation_comp_floerJetCoeff ω hHv hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) (fst_movingEndsInputUnitTangent_sq_add_snd_sq
      (ha i)) hvB
  generalize rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
    (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ = hQ'
  revert hQ' hQ h
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact fun hQ h hQ' ↦
    (ConformalBandChart.bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue
      _ R hQ hQ').2 h

/-- **The determinant-line isomorphism of gluing a Floer cylinder into an input end of a sphere
with moving input ends.** Let the scales `a j` be nonzero and the discs `|w - c j| < |a j| / 2`
pairwise disjoint and contained in the disc `|w| ≤ 2 exp (2π)`. Let `D_u` be the linearized
operator on the sphere minus the centers, for the weight `movingEndsWeight c`, of a map `u`, and
`D_v` that of a solution `v` of the Floer equation of `(J_i(t), 0, H_{(s, t)})` on the cylinder,
both onto with finite-dimensional kernels, as for regular pieces. Let `Q` be a right inverse of the
linearized operator `D_w` of Floer data `(J, K'_s, K'_t)` along a map `w`, such that the pregluing
of the kernels at the gluing parameter `R` at the input end `i`, along the far-end transfer
`TauCeti.Floer.movingEndFarTransfer`, followed by the projection `p ↦ p - Q (D_w p)` is a bijection
`ker D_u × ker D_v → ker D_w`. Along `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` this holds for
long necks and right inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`).
This is the ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

of the gluing at the end of the band chart of the input end `i`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv` for `TauCeti.Floer.movingEndBandChart` at
`some i`), for the stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, between
the identifications of `det D_u` and `det D_w` with the determinant lines of the operators of their
coefficient fields, and of `det D_v` with the determinant line of `D_v` followed by the rotation of
`J_i(t, v)` by the unit tangent of the input end (`TauCeti.detLineJetOperatorCompEquiv`). -/
noncomputable def movingEndsInputGluingDetLineEquiv (ω : SymplecticForm V) {c a : ι → ℂ}
    (ha : ∀ j, a j ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (i : ι)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator (movingEndsDomain c)
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator (movingEndsDomain c)
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (movingEndsDomain c)) →L[ℝ]
      ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c)}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator (movingEndsDomain c)
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator (movingEndsDomain c)
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator (movingEndsDomain c) (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (movingEndFarTransfer ha hsep hout (some i)) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator (movingEndsDomain c) (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c) →L[ℝ]
            Lp V 2 (volume.restrict (movingEndsDomain c))) :
          ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c) →ₗ[ℝ]
            Lp V 2 (volume.restrict (movingEndsDomain c))).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator (movingEndsDomain c) (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w :
          ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c) →L[ℝ]
            Lp V 2 (volume.restrict (movingEndsDomain c))) :
          ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c) →ₗ[ℝ]
            Lp V 2 (volume.restrict (movingEndsDomain c))).detLine :=
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  have hRot := ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB
  have := finiteDimensional_ker_jetOperator_rotation_comp_floerJetCoeff ω hHv hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff (movingEndsDomain c)
    (movingEndsWeight c) ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := movingEndsDomain c) (ρ := movingEndsWeight c) ω _
          Ks Kt u)))
      ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerSobolevOperator_def ω 2 _ _ _ v))).trans
        (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
          (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ))
          (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_neg_comp_rotation (hτ ζ))
          (CylinderSobolev.H1 V).subtypeL))).trans
    (((movingEndBandChart c a (some i) fun j _ ↦ ha j).endGluingDetLineEquiv
      (Tr := movingEndFarTransfer ha hsep hout (some i))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ)
      (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
      (surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero ω hHv hJi hv
        (continuous_movingEndsInputUnitTangent (a i)) hτ hvB hDv)
      (bijective_endGluingKerMap_of_movingEnds ω ha hsep hout i hHv hJi hv hvB R hQ h)).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := movingEndsDomain c) (ρ := movingEndsWeight c) ω _
          Ks' Kt' w)).symm))

/-- `TauCeti.SymplecticForm.movingEndsInputGluingDetLineEquiv` is the gluing isomorphism at the end
of the band chart of the input end `i` (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), for
the stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, between the
identifications of `det D_u` and `det D_w` with the determinant lines of the operators of their
coefficient fields and of `det D_v` with the determinant line of the rotated cylinder piece
(`TauCeti.detLineJetOperatorCompEquiv`). -/
theorem movingEndsInputGluingDetLineEquiv_apply (ω : SymplecticForm V) {c a : ι → ℂ}
    (ha : ∀ j, a j ≠ 0) (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (i : ι)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator (movingEndsDomain c)
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator (movingEndsDomain c)
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict (movingEndsDomain c)) →L[ℝ]
      ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c)}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator (movingEndsDomain c)
      (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator (movingEndsDomain c)
        (movingEndsWeight c) (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator (movingEndsDomain c) (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (movingEndFarTransfer ha hsep hout (some i)) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict (movingEndsDomain c))
      (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c)).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict (movingEndsDomain c))
      (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c)).subtypeL).coprod
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict (movingEndsDomain c)))))
    (hA₂ : Function.Surjective (((jetOperator 2 stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 stripMeasure)))
    (hb : Function.Bijective ((movingEndBandChart c a (some i) fun j _ ↦ ha j).endGluingKerMap
      (movingEndFarTransfer ha hsep hout (some i))
      (ω.floerConformalJetCoeff (movingEndsWeight c)
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ)))
    (t) :
    movingEndsInputGluingDetLineEquiv ω ha hsep hout i hHv hJi hv hvB hDu hDv R hQ h t =
      LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := movingEndsDomain c) (ρ := movingEndsWeight c) ω _
          Ks' Kt' w).symm)
        ((movingEndBandChart c a (some i) fun j _ ↦ ha j).endGluingDetLineEquiv
          (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
            (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ) hA₁ hA₂ hb
          (TensorProduct.congr
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := movingEndsDomain c)
                (ρ := movingEndsWeight c) ω _ Ks Kt u)))
            ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerSobolevOperator_def ω 2 _ _ _ v))).trans
              (detLineJetOperatorCompEquiv
                (ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
                  (continuous_movingEndsInputUnitTangent (a i))
                  (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)) hvB).1
                (ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
                  (continuous_movingEndsInputUnitTangent (a i))
                  (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)) hvB).2.1
                (ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
                  (continuous_movingEndsInputUnitTangent (a i))
                  (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)) hvB).2.2
                (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg
                  (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i) ζ))
                (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_neg_comp_rotation
                  (fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i) ζ))
                (CylinderSobolev.H1 V).subtypeL)) t)) :=
  (rfl)

/-! ### Independence of the right inverse along the pre-glued sphere -/

/-- **For long necks the glued orientation of regular pieces along a sphere with moving input ends
pre-glued at an input end does not depend on the right inverse.** Let the scales `a j` be nonzero
and the discs `|w - c j| < |a j| / 2` pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`. Let `(J, K)`, `u`, `x` and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`: data
on the sphere minus the centers which beyond the height `T₀ > 0` of the input end `i` read as the
end datum `H(t) dt` with the structures `J_i(t)`, a map `u` solving the Floer equation there and
converging exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off
there. Let `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v` and finite-dimensional
kernels, as for regular pieces, and fix a bound `C₁`. For every large gluing parameter `R` and any
two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing
isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.movingEndsInputGluingDetLineEquiv`) differ by a positive factor, so they
carry an orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and
`h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take
as hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`),
and such right inverses exist for a suitable `C₁` and every large `R` (in this namespace,
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_`
`movingEnds`). -/
theorem eventually_forall_exists_pos_movingEndsInputGluingDetLineEquiv_apply_eq_smul
    (ω : SymplecticForm V) {c a : ι → ℂ} (ha : ∀ j, a j ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ j, ‖c j‖ + ‖a j‖ / 2 ≤ 2 * Real.exp (2 * Real.pi)) (i : ι)
    {K : ℂ → V → ℂ →L[ℝ] ℝ} {H : ℝ → V → ℝ} {T₀ : ℝ} (hT₀ : 0 < T₀)
    (hKH : ∀ w y, T₀ ≤ zero.endSign * (zero.endCoord w).re →
      (K (c i + a i * w) y).comp (ContinuousLinearMap.mul ℝ ℂ (a i)) =
        H (zero.endCoord w).im y • zero.endAngularForm w)
    (hH : Periodic H 1) (hHs : ContDiff ℝ 2 (uncurry H)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ movingEndsDomain c, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hKs : ∀ z ∈ movingEndsDomain c, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1) (z, y))
    (hKt : ∀ z ∈ movingEndsDomain c, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) (z, y))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u (movingEndsDomain c))
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (movingEndChart c a (some i) ζ) (u (movingEndChart c a (some i) ζ)))
      (ω.perturbedFDeriv (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
        (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
        (movingEndChart c a (some i) ζ) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (movingEndChart c a (some i) (s, t)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (u ∘ movingEndChart c a (some i)) (s, t) -
        (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤ C * Real.exp (-(κ * s)))
    (hvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight (ω.hamiltonianVectorField (H t) (x t))‖ ≤
        C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u) ∞
        (volume.restrict (movingEndsDomain c)))
    {Qu : Lp V 2 (volume.restrict (movingEndsDomain c)) →L[ℝ]
      ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator (movingEndsDomain c) (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator (movingEndsDomain c) (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict (movingEndsDomain c)) →L[ℝ]
          ConformalSobolev.H1 V (movingEndsDomain c) (movingEndsWeight c))
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator (movingEndsDomain c)
          (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator (movingEndsDomain c)
          (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c' : ℝ, 0 < c' ∧ ∀ t,
            movingEndsInputGluingDetLineEquiv ω ha hsep hout i
                (hHs.uncurry_comp_snd (S := ℝ)) hJi hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ'
                h' t =
              c' • movingEndsInputGluingDetLineEquiv ω ha hsep hout i
                (hHs.uncurry_comp_snd (S := ℝ)) hJi hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ
                h t := by
  -- The structures `J_i(t)` have period one, as the chart of the input end does.
  have hJip : Periodic Ji 1 := periodic_of_forall_comp_eq
    (fun t ↦ movingEndChart_add_one _ _ _ T₀ t) fun t ↦ hJeq (T₀, t) le_rfl
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) ↦ H p.2) := hHs.uncurry_comp_snd
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  obtain ⟨hNm, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds ω ha
      hsep i hT₀ hKH hH hHs hJi hJip hJ hJeq hKs hKt hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx
      hdvx hM
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff (movingEndsDomain c)
    (movingEndsWeight c) ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
  have := finiteDimensional_ker_jetOperator_rotation_comp_floerJetCoeff ω hHv hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`, the one of the
  -- cylinder piece after the inverse rotation.
  obtain ⟨⟨_, hQ₁⟩, _, hQ₂⟩ := exists_comp_eq_id_coprod_zero_of_rotation ω hHv hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB hQu hQv
  -- The independence of the right inverse at the input end `i`, for the coefficient fields of
  -- `D_u`, of the rotated cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds ha hsep hout
      (some i) hM hNm hMG hNG (T := 0) (fun σ ↦ ae_zero_apply_eq_zero σ)
      (fun σ ↦ ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', c', hc', hct⟩ := hR₀ R hR _ hM' hMB hcore hend _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
      (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
      (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω
    (rightInverse_of_comp hQu).surjective
  have hA₂ := surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero ω hHv hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB (rightInverse_of_comp hQv).surjective
  refine ⟨c', hc', fun t ↦ ?_⟩
  rw [movingEndsInputGluingDetLineEquiv_apply (hA₁ := hA₁) (hA₂ := hA₂) (hb := hb'),
    movingEndsInputGluingDetLineEquiv_apply (hA₁ := hA₁) (hA₂ := hA₂) (hb := hb)]
  exact (congrArg _ (hct hA₁ hA₂ _)).trans (LinearEquiv.map_smul _ _ _)

end TauCeti.SymplecticForm
