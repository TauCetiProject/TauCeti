/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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
nonzero complex scales `a j`, and an output end at `∞`; the associativity family of the
pair-of-pants product lives on such spheres. The input end `i` is the end `0` of the pair of pants
moved by `A(w) = c i + a i w`, read in the chart `ψ_i = A ∘ φ'_0`
(`TauCeti.Floer.movingEndChart c a (some i)`). At the boundary of a one-dimensional moduli space a
member `u` breaks off a Floer cylinder `v` at the input end `i`, and the orientation of the glued
solutions near the broken configuration `(u, v)` must be the product of the orientations of the
pieces. Orientations of moduli spaces are orientations of the determinant lines of their linearized
operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0 → L²` on the sphere minus the centers (for the weight
`TauCeti.Floer.movingEndsWeight c`), `D_v : W^{1,2}(ℝ × S¹, V) → L²` of the end datum `H(t) dt`
along `v`, and `D_w` along a map `w` glued from `u` and `v` at the input end, such as the pre-glued
map `w_R = preglueAffineEnd (c i) (a i) 0 x u v R` (`TauCeti.Floer.preglueAffineEnd`).

Read in the chart `ψ_i`, the operator of the cylinder piece is `D_v` followed by the rotation of
`J_i(t)` along `v` by the unit tangent `|a i|⁻¹ a i τ₀` of the input end
(`TauCeti.Floer.movingEndsInputUnitTangent`), where `τ₀` is the unit tangent of `φ'_0`. For a scale
`a i` that is not a positive real number this is not the rotation of the end chart of a puncture of
the pair of pants (`TauCeti.Floer.endModelRotation`), along which the isomorphism of a pair of pants
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) is built, so the isomorphism at an input end is
constructed here, in the namespace `TauCeti.SymplecticForm`:

* **The isomorphism** (`TauCeti.SymplecticForm.movingEndsInputDetLineEquiv`). For regular pieces,
  `D_u` and `D_v` onto, and a right inverse `Q` of `D_w` such that the pregluing of the kernels
  followed by the projection `p ↦ p - Q (D_w p)` is a bijection `ker D_u × ker D_v ≃ ker D_w`, as
  it is along `w_R` for long necks
  (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`),
  it is the gluing isomorphism of determinant lines at the end of a band chart
  (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) for the zero stabilizers on `Unit` and the
  right inverse `Q × 0`, after the identification `det D_v ≃ det N` of `D_v` with its reading `N`
  in the chart, the transport of determinant lines along the invertible multiplication by the
  rotation (`TauCeti.detLineJetOperatorCompEquiv`).
* **Independence of the right inverse**
  (`eventually_forall_exists_pos_movingEndsInputDetLineEquiv_apply_eq_smul_of_movingEnds`). For
  every bound `C₁` and every large gluing parameter `R`, the isomorphisms along `w_R` built from
  any two right inverses of `D_{w_R}` of norm at most `C₁` differ by a positive factor. Right
  inverses of norm bounded independently of `R` exist
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_`
  `movingEnds`), so for long necks the glued orientation is well defined. This is the independence
  at an end of a sphere with moving input ends
  (`TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds`)
  at the input end `i`, applied to the coefficient fields of `D_u`, of `D_v` read in the chart and
  of `D_{w_R}`, which satisfy its hypotheses by
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`.

These are the counterparts at an input end of the statement at the output end,
`eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_movingEnds`. The target is a
symplectic vector space.

## Main definitions

* `TauCeti.SymplecticForm.movingEndsInputDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_w` for regular pieces at an input end of a sphere with moving input
  ends.

## Main results

* `eventually_forall_exists_pos_movingEndsInputDetLineEquiv_apply_eq_smul_of_movingEnds`, in the
  namespace `TauCeti.SymplecticForm`: for long necks the glued orientation along a sphere with
  moving input ends pre-glued at an input end does not depend on the right inverse.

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
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

-- Stabilized kernels `(D₁.coprod D₂).ker` are finite-dimensional when `D₁.ker` and `Λ` are.
attribute [local instance] finiteDimensional_ker_coprod

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ}

/-! ### The isomorphism -/

/-- Read in the chart of an input end of scale `a ≠ 0`, the operator of the cylinder piece is
`D_v` followed by the invertible rotation of `J_t(v)` by the unit tangent of the input end, so it
has the kernel of `D_v`. -/
private theorem ker_jetOperator_rotation_comp_floerJetCoeff (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {a : ℂ} (ha : a ≠ 0) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv) :
    ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker =
      (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker := by
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq ha
  obtain ⟨hRot, -, hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
    (continuous_movingEndsInputUnitTangent a) hτ hvB
  rw [floerSobolevOperator_def]
  exact ker_jetOperator_comp_comp hRot hFv
    (.of_forall fun ζ ↦ Function.LeftInverse.injective
      (DFunLike.congr_fun ((Ji ζ.2 (v ζ)).rotation_neg_comp_rotation (hτ ζ)))) _

/-- If `D_v` is onto, so is the operator of the cylinder piece read in the chart of an input end
of scale `a ≠ 0`, stabilized by the zero map on `Unit`: it is `D_v` followed by an invertible
multiplication. -/
private theorem surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {a : ℂ} (ha : a ≠ 0) {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v)) :
    Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)) := fun y ↦ by
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq ha
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
    (continuous_movingEndsInputUnitTangent a) hτ hvB
  -- Multiplication by the inverse rotation followed by the rotation is the identity.
  have hinv := Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id (p := 2)
    hRot' hRot (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ))
  obtain ⟨ξ, hξ⟩ := hDv (Lp.operatorMultiplication 2 (hRot'.toLp _) y)
  rw [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hξ
  refine ⟨(ξ, ()), ?_⟩
  simpa [jetOperator_comp_eq_operatorMultiplication_comp hRot hFv, hξ] using
    DFunLike.congr_fun hinv y

/-- If the pregluing of the kernels of `D_u` and `D_v` followed by the projection
`p ↦ p - Q (D_w p)` is a bijection onto `ker D_w`, then so is the gluing map of the stabilized
kernels of the operators of the coefficient fields, the one of `D_v` read in the chart of an input
end of scale `a ≠ 0`, along the right inverse `Q × 0`. -/
private theorem bijective_endGluingKerMap_of_movingEndsInput (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {a : ℂ} (ha : a ≠ 0) (B : ConformalBandChart U)
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U
        ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective (B.endGluingKerMap Tr
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)) := by
  have hker := ker_jetOperator_rotation_comp_floerJetCoeff ω hHv hJi ha hv hvB
  generalize rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ = hQ'
  revert hQ' hQ h
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact fun hQ h hQ' ↦
    (ConformalBandChart.bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue
      B R hQ hQ').2 h

/-- **The determinant-line isomorphism of gluing a Floer cylinder into an input end of a sphere
with moving input ends.** Let `D_u` be the linearized operator on a domain `U` with weight `ρ` of a
map `u`, such as a member of the associativity family on the sphere minus the centers for the
weight `TauCeti.Floer.movingEndsWeight c`, and `D_v` that of a solution `v` of the Floer equation
of a Hamiltonian `H_{(s, t)}` on the cylinder with the structures `J_i(t)`, both onto with
finite-dimensional kernels, as for regular pieces. Let `Q` be a right inverse of the linearized
operator `D_w` of Floer data `(J, K'_s, K'_t)` along a map `w`, such that the pregluing of the
kernels at the gluing parameter `R` along the transfer `Tr` followed by the projection
`p ↦ p - Q (D_w p)` is a bijection `ker D_u × ker D_v → ker D_w`. Here `D_v` is read in the band
chart `B` of an input end of scale `a ≠ 0` through the rotation of `J_i(t)` along `v` by the unit
tangent of the input end (`TauCeti.Floer.movingEndsInputUnitTangent`). For the input end `i` of a
sphere with moving input ends, `a = a i`, `B = movingEndBandChart c a (some i)` and
`Tr = movingEndFarTransfer ha hsep hout (some i)`, and along
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` the hypothesis holds for long necks and right
inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`).
This is the ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

of the gluing of a cylinder into the end of `B` (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`)
for the stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, after the
identification `det D_v ≃ det N` of `D_v` with its reading `N` in the chart
(`TauCeti.detLineJetOperatorCompEquiv`) on the second factor, between the identifications of
`det D_u` and `det D_w` with the determinant lines of the operators of their coefficient fields. -/
noncomputable def movingEndsInputDetLineEquiv (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {a : ℂ} (ha : a ≠ 0) (B : ConformalBandChart U)
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U
        ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
          ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w :
          ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
          ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine :=
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq ha
  have hRot := ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
    (continuous_movingEndsInputUnitTangent a) hτ hvB
  have : FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker :=
    (ker_jetOperator_rotation_comp_floerJetCoeff ω hHv hJi ha hv hvB).symm ▸ inferInstance
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff U
    ρ ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks Kt u)))
      ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerSobolevOperator_def ω 2 _ _ _ v))).trans
        (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
          (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ))
          (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_neg_comp_rotation (hτ ζ))
          (CylinderSobolev.H1 V).subtypeL))).trans
    ((B.endGluingDetLineEquiv (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)
      (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
      (surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero ω hHv hJi ha hv hvB hDv)
      (bijective_endGluingKerMap_of_movingEndsInput ω hHv hJi ha B Tr hv hvB R hQ h)).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := U) (ρ := ρ) ω _ Ks' Kt' w)).symm))

/-- `TauCeti.SymplecticForm.movingEndsInputDetLineEquiv` is the gluing isomorphism at the end of
`B` (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) for the zero stabilizers on `Unit` and the
right inverse `Q × 0`, after the identification `det D_v ≃ det N` along the rotation of the input
end (`TauCeti.detLineJetOperatorCompEquiv`) on the second factor, between the identifications of
`det D_u` and `det D_w` with the determinant lines of the operators of their coefficient fields. -/
theorem movingEndsInputDetLineEquiv_apply (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {a : ℂ} (ha : a ≠ 0) (B : ConformalBandChart U)
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator U
        ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (hG : MemLp (fun ζ ↦ (Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)) ∞
      StripSobolev.stripMeasure)
    (hG' : MemLp (fun ζ ↦ (-Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)) ∞
      StripSobolev.stripMeasure)
    (hN : MemLp (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v) ∞ StripSobolev.stripMeasure)
    (hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        ((-Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)) = ContinuousLinearMap.id ℝ V)
    (hG'G : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      ((-Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)) = ContinuousLinearMap.id ℝ V)
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 (volume.restrict U))))
    (hA₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)))
    (hb : Function.Bijective (B.endGluingKerMap Tr
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)))
    (t : ((ω.floerConformalSobolevOperator U ρ
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V U ρ →L[ℝ] Lp V 2 (volume.restrict U)) :
          ConformalSobolev.H1 V U ρ →ₗ[ℝ] Lp V 2 (volume.restrict U)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine) :
    movingEndsInputDetLineEquiv ω hHv hJi ha B Tr hv hvB hDu hDv R hQ h t =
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
            t)) :=
  (rfl)

/-- **Independence of the right inverse, from the stabilized gluing isomorphisms.** Under the
hypotheses of `TauCeti.SymplecticForm.movingEndsInputDetLineEquiv` for two right inverses `Q` and
`Q'` of `D_w`, suppose that the gluing isomorphisms at the end of the band chart `B`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), for the stabilizations by the zero maps on
`Unit` and the right inverses `Q' × 0` and `Q × 0`, differ by a positive factor. Then so do the
isomorphisms `det D_u ⊗ det D_v ≃ det D_w` built from `Q'` and from `Q`. This reduces the
independence of the glued orientation of regular pieces at an input end to its stabilized form. -/
theorem exists_pos_movingEndsInputDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Ji : ℝ → V → AlmostComplexStructure V}
    (hJi : ContDiff ℝ 1 fun p : ℝ × V ↦ (Ji p.1 p.2).toLinearMap.toContinuousLinearMap)
    {a : ℂ} (ha : a ≠ 0) (B : ConformalBandChart U)
    (Tr : CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V U ρ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q Q' : Lp V 2 (volume.restrict U) →L[ℝ] ConformalSobolev.H1 V U ρ}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator U
      ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict U)
      (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        u)).comp (ConformalSobolev.H1 V U ρ).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker]
    (hR : ∃ (hb : Function.Bijective (B.endGluingKerMap Tr
        (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          u)
        (fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ))
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)))
      (hb' : Function.Bijective (B.endGluingKerMap Tr
        (ω.floerConformalJetCoeff ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          u)
        (fun ζ ↦ ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
          (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ))
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ')))
      (c : ℝ), 0 < c ∧ ∀ hA₁ hA₂ t,
        B.endGluingDetLineEquiv (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ')
            hA₁ hA₂ hb' t =
          c • B.endGluingDetLineEquiv
            (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ) hA₁ hA₂ hb t)
    (h h') :
    ∃ c : ℝ, 0 < c ∧ ∀ t,
      movingEndsInputDetLineEquiv ω hHv hJi ha B Tr hv hvB hDu hDv R hQ' h' t =
        c • movingEndsInputDetLineEquiv ω hHv hJi ha B Tr hv hvB hDu hDv R hQ h t := by
  obtain ⟨hb, hb', c, hc, hct⟩ := hR
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq ha
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
    (continuous_movingEndsInputUnitTangent a) hτ hvB
  have hGG' : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        ((-Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)) = ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ)
  have hG'G : ∀ᵐ ζ ∂StripSobolev.stripMeasure,
      ((-Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)).comp
        ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent a ζ)) = ContinuousLinearMap.id ℝ V :=
    .of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_neg_comp_rotation (hτ ζ)
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu
  have hA₂ := surjective_jetOperator_rotation_comp_floerJetCoeff_coprod_zero ω hHv hJi ha hv hvB hDv
  refine ⟨c, hc, fun t ↦ ?_⟩
  -- Both isomorphisms are the gluing isomorphisms at the end between the same identifications of
  -- the determinant lines.
  refine (movingEndsInputDetLineEquiv_apply ω hHv hJi ha B Tr hv hvB hDu hDv R hQ' h' hRot hRot'
    hFv hGG' hG'G hA₁ hA₂ hb' t).trans (Eq.trans ?_ (congrArg (c • ·)
      (movingEndsInputDetLineEquiv_apply ω hHv hJi ha B Tr hv hvB hDu hDv R hQ h hRot hRot' hFv
        hGG' hG'G hA₁ hA₂ hb t).symm))
  exact (congrArg _ (hct hA₁ hA₂ _)).trans (LinearEquiv.map_smul _ _ _)

/-! ### Independence of the right inverse along the pre-glued map -/

variable {ι : Type*} [Fintype ι]

/-- **For long necks the glued orientation of regular pieces along a sphere with moving input
ends pre-glued at an input end does not depend on the right inverse.** Let the scales `a j` be
nonzero and the discs `|w - c j| < |a j| / 2` pairwise disjoint and contained in the disc
`|w| ≤ 2 exp (2π)`. Let `(J, K)`, `u`, `x` and `v` be as in
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds`: data on
the sphere minus the centers which beyond the height `T₀ > 0` of the input end `i` read as the end
datum `H(t) dt` with the structures `J_i(t)`, a map `u` solving the Floer equation there and
converging exponentially to the orbit `x`, and a Floer cylinder `v` of the end datum breaking off
there. Let `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v` and finite-dimensional
kernels, as for regular pieces, and fix a bound `C₁`. For every large gluing parameter `R` and any
two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along
`w_R = preglueAffineEnd (c i) (a i) 0 x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing
isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.movingEndsInputDetLineEquiv` for the band chart and the far-end transfer
of the input end `i`) differ by a positive factor, so they carry an orientation of
`det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are the
bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd_of_movingEnds`),
and such right inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd_of_`
`movingEnds`). -/
theorem eventually_forall_exists_pos_movingEndsInputDetLineEquiv_apply_eq_smul_of_movingEnds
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
    (hJ : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (movingEndChart c a (some i) ζ) = Ji ζ.2)
    (hKs : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1) (z, y))
    (hKt : ∀ z ∈ {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}, ∀ y,
      ContDiffAt ℝ 2 (uncurry fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) (z, y))
    {x : ℝ → V} (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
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
        (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}))
    {Qu : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}) →L[ℝ]
      ConformalSobolev.H1 V {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j}
        (movingEndsWeight c)}
    (hQu : (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ H p.2) v).comp Qv = ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator
      {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
      (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun p ↦ H p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j})
          →L[ℝ] ConformalSobolev.H1 V
            {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c))
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c)
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
          (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I)
          (preglueAffineEnd (c i) (a i) zero x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c' : ℝ, 0 < c' ∧ ∀ t,
            movingEndsInputDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi (ha i)
                (movingEndBandChart c a (some i) fun j _ ↦ ha j)
                (movingEndFarTransfer ha hsep hout (some i)) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ'
                h' t =
              c' • movingEndsInputDetLineEquiv ω (Hv := fun p ↦ H p.2)
                (hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)) hJi (ha i)
                (movingEndBandChart c a (some i) fun j _ ↦ ha j)
                (movingEndFarTransfer ha hsep hout (some i)) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ
                h t := by
  -- The structures `J_i(t)` have period one, as the chart of the input end does.
  have hJip : Periodic Ji 1 := periodic_of_forall_comp_eq
    (fun t ↦ movingEndChart_add_one _ _ _ T₀ t) fun t ↦ hJeq (T₀, t) le_rfl
  obtain ⟨hNm, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued_of_movingEnds ω ha
      hsep i hT₀ hKH hH hHs hJi hJip hJ hJeq hKs hKt hx hxp hu hF hv hvp hvF hvB hκ hux hdux hvx
      hdvx hM
  have hHv : ContDiff ℝ 2 (uncurry fun (p : ℝ × ℝ) ↦ H p.2) :=
    hHs.comp (contDiff_fst.snd.prodMk contDiff_snd)
  have hτ := fst_movingEndsInputUnitTangent_sq_add_snd_sq (ha i)
  obtain ⟨hRot, hRot', hFv⟩ := ω.memLp_rotation_and_floerJetCoeff hHv hJi hv
    (continuous_movingEndsInputUnitTangent (a i)) hτ hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff
    {z : ℝ × ℝ | ∀ j, Complex.equivRealProdCLM.symm z ≠ c j} (movingEndsWeight c) ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y 1)
    (fun z y ↦ K (Complex.equivRealProdCLM.symm z) y Complex.I) u
  have : FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      ((Ji ζ.2 (v ζ)).rotation (movingEndsInputUnitTangent (a i) ζ)).comp
        (ω.floerJetCoeff (fun p y ↦ (Ji p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ H p.2) v ζ)).comp (CylinderSobolev.H1 V).subtypeL).ker :=
    (ker_jetOperator_rotation_comp_floerJetCoeff ω hHv hJi (ha i) hv hvB).symm ▸ inferInstance
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`, the one of `D_v` read
  -- in the chart of the input end.
  rw [floerConformalSobolevOperator_def] at hQu
  rw [floerSobolevOperator_def] at hQv
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ (Ji ζ.2 (v ζ)).rotation_comp_rotation_neg (hτ ζ)) hQv)
  -- The independence of the right inverse at the input end `i`, for the coefficient fields of
  -- `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ :=
    exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul_of_movingEnds ha hsep hout
      (some i) hM hNm hMG hNG (T := 0) (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
      (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  exact exists_pos_movingEndsInputDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv ω hHv hJi
    (ha i) _ _ hv hvB _ _ R hQ hQ' (hR₀ R hR _ hM' hMB hcore hend _ _
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ)
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        (movingEndBandChart c a (some i) fun j _ ↦ ha j) R hQ')
      (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])) h h'

end TauCeti.SymplecticForm
