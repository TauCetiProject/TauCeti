/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Linearization
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine
import TauCeti.Analysis.Fredholm.DeterminantLine.Surjective
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.Geometry.Symplectic.Floer.Translation.Sobolev
import TauCeti.LinearAlgebra.Determinant.DirectSum.Bijective
import TauCeti.LinearAlgebra.Determinant.Surjective
import TauCeti.MeasureTheory.Function.Holder
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the pair of pants pre-glued at a recentred output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c`. At the boundary of a one-dimensional moduli space of
this family, a member `u` breaks off a Floer cylinder `v` at the recentred output end, and the
orientation of the glued solutions near the broken configuration `(u, v)` must be the product of
the orientations of the pieces. Orientations of moduli spaces are orientations of the determinant
lines of their linearized operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` (for the cylindrical weight),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_w` along a map `w` glued from `u` and `v` at the recentred
output end, such as the pre-glued map `w_R = preglueAffineEnd c 1 ∞ x u v R`
(`TauCeti.Floer.preglueAffineEnd`). This file constructs it for regular pieces, `D_u` and `D_v`
onto, in the namespace `TauCeti.SymplecticForm`, as the counterpart for the recentred output end of
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`, which treats an end of the pair of pants with fixed
data.

* **The isomorphism** (`TauCeti.SymplecticForm.preglueAffineEndDetLineEquiv`). Stabilize `D_u`,
  `D_v` and `D_w` by the zero maps on `Unit`. For a right inverse `Q` of `D_w`, the map `Q × 0` is a
  right inverse of the stabilized `D_w`
  (`TauCeti.SymplecticForm.rightInverse_prod_zero_coprod_endGluedStabilizer_zero`). If the
  pregluing of the kernels at the gluing parameter `R`, along the far-end transfer of the recentred
  output end (`TauCeti.Floer.recenteredFarEndTransfer`), followed by the projection
  `p ↦ p - Q (D_w p)` is a bijection `ker D_u × ker D_v ≃ ker D_w`, as it is along `w_R` for long
  necks (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`), then the
  stabilized gluing map is a bijection too, and the isomorphism is the gluing isomorphism of
  determinant lines (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) at the end of the band
  chart of the output end moved by `(c, 0)`, between the identifications of `det D_u` and `det D_w`
  with the determinant lines of the operators of their coefficient fields. Read in the end chart,
  the operator of the cylinder piece is `D_v` followed by multiplication by the rotation
  `a' + b' J_t(v)` of the output end chart, an invertible field of maps; its determinant line is
  identified with that of `D_v` by `TauCeti.detLineJetOperatorCompEquiv`.
* **The glued orientation read through the kernels**
  (`TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueAffineEndDetLineEquiv`). Read through
  the identifications of the determinant lines of the surjective operators `D_u`, `D_v` and `D_w`
  with those of their kernels (`LinearMap.detLineEquivOfSurjective`), the isomorphism sends `a ⊗ b`
  to the exterior product of `a ∈ det (ker D_u)` and `b ∈ det (ker D_v)` transported along the
  gluing isomorphism of the kernels (`TauCeti.ConformalBandChart.endPreglueKerEquiv`), with no
  sign.
* **A rigid member**
  (`coe_detLineEquivOfSurjective_preglueAffineEndDetLineEquiv_of_finrank_eq_zero`, in the namespace
  `TauCeti.SymplecticForm`). If `D_u` has zero kernel, the generator `1` of `det D_u` glued to the
  exterior product of a family `ξ₁, …, ξₙ` in `ker D_v` is the exterior product of the glued vectors
  of the `ξᵢ`. For an index-one cylinder, `ker D_v` is spanned by the infinitesimal translation
  `∂s v`, whose glued vector spans `ker D_{w_R}`
  (`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueAffineEnd_eq_span_singleton`).
* **Independence of the right inverse**
  (`eventually_forall_exists_pos_preglueAffineEndDetLineEquiv_apply_eq_smul`, in the namespace
  `TauCeti.SymplecticForm`). Along `w_R`, with the data of a member of the input-exchange family and
  a Floer cylinder `v` of `H_∞`, for every bound `C₁` and every large `R`, the isomorphisms built
  from two right inverses of `D_{w_R}` of norm at most `C₁` differ by a positive factor. Right
  inverses of norm bounded independently of `R` exist
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`), so the
  glued orientation is well defined for long necks. This is the band-chart statement
  `TauCeti.ConformalBandChart.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` for
  the recentred output end, applied to the coefficient fields of `D_u`, of `D_v` read in the end
  chart and of `D_{w_R}`, which satisfy its hypotheses by
  `exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued`.

## Main definitions

* `TauCeti.SymplecticForm.preglueAffineEndDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_w` at the recentred output end, for regular pieces.

## Main results

* `TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueAffineEndDetLineEquiv`: read through the
  kernels, the gluing isomorphism is the exterior product transported along the gluing of kernels.
* `coe_detLineEquivOfSurjective_preglueAffineEndDetLineEquiv_of_finrank_eq_zero`, in
  `TauCeti.SymplecticForm`: for a rigid member, the glued orientation is given by the glued kernel
  vectors of the cylinder.
* `TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueAffineEndDetLineEquiv_apply_eq_smul`:
  for long necks, the glued orientation along the pre-glued member of the input-exchange family does
  not depend on the right inverse.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the family
  behind the commutativity of the product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal TensorProduct

namespace TauCeti.SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If the pregluing of the kernels of `D_u` and `D_v` at the recentred output end followed by the
projection `p ↦ p - Q (D_w p)` is a bijection onto `ker D_w`, then so is the gluing map of the
stabilized kernels of the operators of the coefficient fields, the one of `D_v` rotated in the end
chart, along the right inverse `Q × 0`. -/
private theorem bijective_endGluingKerMap_preglueAffineEnd (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (hHv : ContDiff ℝ 2 (uncurry Hv)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (recenteredFarEndTransfer hc₀ hc₁) R (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective (((positiveEndBandChart inf).translate (c, 0)).endGluingKerMap
      (recenteredFarEndTransfer hc₀ hc₁)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
        ((positiveEndBandChart inf).translate (c, 0)) R hQ)) := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω inf hHv hJe hv hvB
  generalize rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
    ((positiveEndBandChart inf).translate (c, 0)) R hQ = hQ'
  revert hQ' hQ h
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact fun hQ h hQ' ↦
    (ConformalBandChart.bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue
      ((positiveEndBandChart inf).translate (c, 0)) R hQ hQ').2 h

/-- **The determinant-line isomorphism along the pair of pants pre-glued at a recentred output
end.** Let `D_u` be the linearized operator of a map `u` on the pair of pants for the cylindrical
weight, and `D_v` that of a solution `v` of the Floer equation of a Hamiltonian `H_{(s, t)}` on the
cylinder with the structures `J_t`, both onto with finite-dimensional kernels, as for regular
pieces. For `0 ≤ c ≤ 1`, let `Q` be a right inverse of the linearized operator `D_w` of Floer data
`(J, K'_s, K'_t)` along a map `w`, such that the pregluing of the kernels at the gluing parameter
`R` at the output end recentred at `c` (along `TauCeti.Floer.recenteredFarEndTransfer`), followed by
the projection `p ↦ p - Q (D_w p)`, is a bijection `ker D_u × ker D_v → ker D_w`. Along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R`, for a member `u` of the input-exchange family and a Floer
cylinder `v`, this holds for long necks and right inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`). This is the
ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

of the gluing of determinant lines at the end of the band chart of the output end moved by `(c, 0)`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), for the stabilizations by the zero maps on
`Unit` and the right inverse `Q × 0`, after `det D_v ≃ det N`
(`TauCeti.detLineJetOperatorCompEquiv`) for the reading `N` of `D_v` in the end chart, between the
identifications of `det D_u` and `det D_w` with the determinant lines of the operators of their
coefficient fields. -/
noncomputable def preglueAffineEndDetLineEquiv (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (recenteredFarEndTransfer hc₀ hc₁) R (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine :=
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω inf hHv hJe
      hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hRot := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω inf hHv hJe hv hvB
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks Kt u)))
      ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerSobolevOperator_def ω 2 _ _ _ v))).trans
        (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
          (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ)
          (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation inf _ ζ)
          (CylinderSobolev.H1 V).subtypeL))).trans
    ((((positiveEndBandChart inf).translate (c, 0)).endGluingDetLineEquiv
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
          ((positiveEndBandChart inf).translate (c, 0)) R hQ)
        (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
        (surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω inf hHv hJe hv
          hvB hDv)
        (bijective_endGluingKerMap_preglueAffineEnd ω hHv hc₀ hc₁ hJe hv hvB R hQ h)).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks' Kt' w)).symm))

/-- `TauCeti.SymplecticForm.preglueAffineEndDetLineEquiv` is the gluing isomorphism of determinant
lines at the end of the band chart of the output end moved by `(c, 0)`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), for the stabilizations by the zero maps on
`Unit` and the right inverse `Q × 0`, after `det D_v ≃ det N` on the second factor, between the
identifications of `det D_u` and `det D_w` with the determinant lines of the operators of their
coefficient fields. -/
theorem preglueAffineEndDetLineEquiv_apply (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (recenteredFarEndTransfer hc₀ hc₁) R (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker]
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w)).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          (((positiveEndBandChart inf).translate (c, 0)).endGluedStabilizer
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))
            (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) R)))
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))))
    (hA₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)))
    (hb : Function.Bijective (((positiveEndBandChart inf).translate (c, 0)).endGluingKerMap
      (recenteredFarEndTransfer hc₀ hc₁)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ'))
    (t : ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine) :
    preglueAffineEndDetLineEquiv ω hHv hc₀ hc₁ hJe hv hvB hDu hDv R hQ h t =
      LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks' Kt' w).symm)
        (((positiveEndBandChart inf).translate (c, 0)).endGluingDetLineEquiv hQ' hA₁ hA₂ hb
          (TensorProduct.congr
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
                (ρ := cylindricalWeight) ω _ Ks Kt u)))
            ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerSobolevOperator_def ω 2 _ _ _ v))).trans
              (detLineJetOperatorCompEquiv
                (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω inf hHv hJe hv hvB).1
                (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω inf hHv hJe hv hvB).2.1
                (memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω inf hHv hJe hv hvB).2.2
                (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ)
                (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation inf _ ζ)
                (CylinderSobolev.H1 V).subtypeL)) t)) :=
  (rfl)

/-! ### The glued orientation read through the kernels -/

/-- **The glued orientation of regular pieces at a recentred output end, read through the
kernels.** Under the hypotheses of `TauCeti.SymplecticForm.preglueAffineEndDetLineEquiv`, read the
determinant lines of the surjective operators `D_u`, `D_v` and `D_w` as the determinant lines of
their kernels (`LinearMap.detLineEquivOfSurjective`). Then the gluing isomorphism
`det D_u ⊗ det D_v ≃ det D_w` sends `a ⊗ b` to the exterior product of `a` and `b`
(`TauCeti.detLineProdEquiv`) transported along the gluing isomorphism of the kernels
`ker D_u × ker D_v ≃ ker D_w` at the recentred output end
(`TauCeti.ConformalBandChart.endPreglueKerEquiv`), with no sign. So the glued orientation of
`ker D_w` is that of the glued images of an oriented basis of `ker D_u` followed by an oriented
basis of `ker D_v`. -/
theorem detLineEquivOfSurjective_preglueAffineEndDetLineEquiv (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (recenteredFarEndTransfer hc₀ hc₁) R (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : TauCeti.detLine ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : TauCeti.detLine ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) :
    LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueAffineEndDetLineEquiv ω hHv hc₀ hc₁ hJe hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm a ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm b)) =
      (ConformalBandChart.endPreglueKerEquiv (recenteredFarEndTransfer hc₀ hc₁) R hQ h).detLineCongr
        (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)) := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω inf hHv hJe hv hvB
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω inf hHv hJe
      hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hQ' := rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
    ((positiveEndBandChart inf).translate (c, 0)) R hQ
  have hA₂ :=
    surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω inf hHv hJe hv hvB hDv
  -- The operators of the coefficient fields of `D_u`, `D_w`, `D_v` and the rotated `D_v`.
  have hDu' := hDu
  have hQw := hQ
  have hDv' := hDv
  have hDv'' := hA₂
  rw [floerConformalSobolevOperator_def] at hDu' hQw
  rw [floerSobolevOperator_def] at hDv'
  rw [coprod_zero_right, coe_comp] at hDv''
  -- Read the gluing isomorphism on the kernels of the coefficient fields.
  rw [preglueAffineEndDetLineEquiv_apply ω hHv hc₀ hc₁ hJe hv hvB hDu hDv R hQ h hQ'
      (by rw [coprod_zero_right, coe_comp]; exact hDu'.comp Prod.fst_surjective) hA₂
      (bijective_endGluingKerMap_preglueAffineEnd ω hHv hc₀ hc₁ hJe hv hvB R hQ h),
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
          (ConformalBandChart.endPreglueKerEquiv (recenteredFarEndTransfer hc₀ hc₁) R hQ h ≪≫ₗ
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

/-- **A rigid member glued at a recentred output end.** Under the hypotheses of
`TauCeti.SymplecticForm.preglueAffineEndDetLineEquiv`, suppose that `D_u` has zero kernel, as for a
rigid member of the input-exchange family. Then the generator `1` of `det D_u` glued to the
exterior product `ξ₁ ∧ ⋯ ∧ ξₙ` of a family in `ker D_v` is, in `det (ker D_w)`, the exterior product
of the glued vectors of the `ξᵢ`: the pregluings of `(0, ξᵢ)` at the recentred output end, projected
to `ker D_w` along the range of `Q`. For a regular Floer cylinder of index one, `ker D_v` is the
line spanned by its infinitesimal translation, and along `w_R = preglueAffineEnd c 1 ∞ x u v R` its
glued vector spans `ker D_{w_R}`
(`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueAffineEnd_eq_span_singleton`),
so the glued orientation of that line is the one given by the glued translation. -/
theorem coe_detLineEquivOfSurjective_preglueAffineEndDetLineEquiv_of_finrank_eq_zero
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit)
          (recenteredFarEndTransfer hc₀ hc₁) R (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (hu0 : Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = 0)
    (ξ : Fin (Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) →
      (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueAffineEndDetLineEquiv ω hHv hc₀ hc₁ hJe hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm
              ((TauCeti.detLineEquivOfFinrankEqZero hu0).symm 1) ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ ξ))) :
          ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
              w).ker) =
      ExteriorAlgebra.ιMulti ℝ _ fun i ↦
        ConformalBandChart.endPreglueKerEquiv (recenteredFarEndTransfer hc₀ hc₁) R hQ h
          (0, ξ i) := by
  have : Subsingleton (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker :=
    Module.finrank_zero_iff.1 hu0
  -- With a zero first factor, the kernel of `D_v` is the product of the kernels.
  let e := LinearEquiv.ofBijective (LinearMap.inr ℝ
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker
    (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).ker)
    ⟨LinearMap.inr_injective, fun k ↦ ⟨k.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  -- `e` is `LinearMap.inr`, so its second component is the identity.
  have he (k) : (e k).2 = k := rfl
  rw [detLineEquivOfSurjective_preglueAffineEndDetLineEquiv,
    TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul hu0 e he,
    ← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans,
    LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (exteriorPower.ιMulti_apply_coe _ _ ξ)]
  refine congrArg (ExteriorAlgebra.ιMulti ℝ _) (funext fun i ↦ ?_)
  rw [Function.comp_apply, LinearEquiv.trans_apply]
  exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (he _))

/-! ### Independence of the right inverse along the input-exchange family -/

/-- **For long necks the glued orientation at the recentred output end does not depend on the
right inverse.** Let `u` be a member of the input-exchange family with recentring `c ∈ [0, 1]`: a
`C¹` map on the pair of pants solving, far out on the output end recentred at `c`, the Floer
equation of the pair-of-pants datum with the structures `J_t`, and converging there exponentially
to a one-periodic orbit `x` of `H_∞`. Let `v` be a Floer cylinder of `H_∞` breaking off at `x`, and
let `D_u` and `D_v` have bounded right inverses `Q_u` and `Q_v`, as for regular pieces. Fix a bound
`C₁`. For every large gluing parameter `R` and any two right inverses `Q` and `Q'` of the
linearized operator `D_{w_R}` along `w_R = preglueAffineEnd c 1 ∞ x u v R` with `‖Q‖ ≤ C₁` and
`‖Q'‖ ≤ C₁`, the gluing isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from
`Q'` (`TauCeti.SymplecticForm.preglueAffineEndDetLineEquiv`) differ by a positive factor, so they
carry an orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and
`h'` are the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take
as hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`), and such right
inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`). -/
theorem eventually_forall_exists_pos_preglueAffineEndDetLineEquiv_apply_eq_smul
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueAffineEnd c 1 inf x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ a : ℝ, 0 < a ∧ ∀ t,
            preglueAffineEndDetLineEquiv ω (contDiff_uncurry_positiveEndHamiltonian_snd hHs) hc₀
                hc₁ hJe hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ' h' t =
              a • preglueAffineEndDetLineEquiv ω (contDiff_uncurry_positiveEndHamiltonian_snd hHs)
                hc₀ hc₁ hJe hv hvB (rightInverse_of_comp hQu).surjective
                (rightInverse_of_comp hQv).surjective R hQ h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  -- The bound on the transfer along the recentred output end.
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω inf hHs hJe hv hvB
  have hQu' := hQu
  have hQv' := hQv
  rw [floerConformalSobolevOperator_def] at hQu'
  rw [floerSobolevOperator_def] at hQv'
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu'
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ) hQv')
  -- The independence of the right inverse at the end of the band chart of the recentred output
  -- end, for the coefficient fields of `D_u`, of the cylinder piece and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ := ((positiveEndBandChart inf).translate
    (c, 0)).exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul
    (Tr := recenteredFarEndTransfer hc₀ hc₁) (a := 3) (T := 0) measurable_cylindricalWeight
    ((positiveEndBandChart inf).contDiff_translate_chart
      (contDiff_positiveEndBandChart_chart inf) _)
    (fun _ _ hK ↦ exists_forall_le_fst_positiveEndBandChart_translate_chart_notMem c hK)
    (coe_recenteredFarEndTransfer hc₀ hc₁) (memLp_transferCoeff_translate_endCutoff hc₀ hc₁) hτ
    (fun _ hζ ↦ transferCoeff_translate_endCutoff_of_three_le hζ)
    (fun ζ hζ ↦ (by linarith [Real.two_le_pi] : (1 : ℝ) ≤ Real.pi).trans
      (pi_le_positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight
        ((abs_of_nonneg hc₀).trans_le hc₁) (by linarith))) hM hN hMG hNG
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ)
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', a, ha, hat⟩ := hR₀ R hR _ hM' hMB hcore hend _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
      ((positiveEndBandChart inf).translate (c, 0)) R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω
      ((positiveEndBandChart inf).translate (c, 0)) R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  have hA₁ := (rightInverse_of_comp hQ₁).surjective
  have hA₂ := (rightInverse_of_comp hQ₂).surjective
  refine ⟨a, ha, fun t ↦ ?_⟩
  rw [preglueAffineEndDetLineEquiv_apply (hb := hb') (hA₁ := hA₁) (hA₂ := hA₂),
    preglueAffineEndDetLineEquiv_apply (hb := hb) (hA₁ := hA₁) (hA₂ := hA₂)]
  exact (congrArg _ (hat hA₁ hA₂ _)).trans (LinearEquiv.map_smul _ _ _)

end TauCeti.SymplecticForm
