/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.DetLine
import TauCeti.Analysis.Fredholm.DeterminantLine.Surjective
import TauCeti.Analysis.Normed.Operator.Prod
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q` converges exponentially to a
one-periodic orbit `x`, and let `v` be a Floer cylinder breaking off that end at `x`. At the
boundary of a one-dimensional moduli space of pairs of pants, the orientation of the glued
solutions near the broken configuration `(u, v)` must be the product of the orientations of the
pieces. Orientations of moduli spaces are orientations of the determinant lines of their linearized
operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

for the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` (for the cylindrical weight),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_{w_R}` along the pre-glued pair of pants
`w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`). This file constructs it for regular
pieces, `D_u` and `D_v` onto, and proves that for long necks the orientation it transports does not
depend on the right inverse of `D_{w_R}` used to build it, in the namespace
`TauCeti.SymplecticForm`.

* **The isomorphism** (`TauCeti.SymplecticForm.preglueEndDetLineEquiv`). Stabilize `D_u`, `D_v` and
  `D_{w_R}` by the zero maps on `Unit`. For a right inverse `Q` of `D_{w_R}`, the map `Q × 0` is a
  right inverse of the stabilized `D_{w_R}`. If the pregluing of the kernels followed by the
  projection `p ↦ p - Q (D_{w_R} p)` is a bijection `ker D_u × ker D_v ≃ ker D_{w_R}`, as it is for
  long necks (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), then the
  stabilized gluing map is a bijection too, and the gluing isomorphism of determinant lines at the
  end `q` (`TauCeti.Floer.endGluingDetLineEquiv`) applies. Read in the end chart, the operator of
  the cylinder piece is `D_v` followed by multiplication by the rotation `a' + b' J_t(v)` of the
  end chart, an invertible field of maps; its determinant line is identified with that of `D_v` by
  `TauCeti.detLineJetOperatorCompEquiv`, the transport of determinant lines along the commuting
  square of the identity and this multiplication.
* **Independence of the right inverse**
  (`TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul`). If
  `D_u` and `D_v` have bounded right inverses, then for every bound `C₁` and every large `R`, the
  isomorphisms built from any two right inverses of `D_{w_R}` of norm at most `C₁` differ by a
  positive factor, so they carry an orientation of `det D_u ⊗ det D_v` to the same orientation of
  `det D_{w_R}`. Right inverses of norm bounded independently of `R` exist
  (`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`), so the glued
  orientation is well defined for long necks. This is the linear gluing statement
  `TauCeti.Floer.exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul` applied to the
  coefficient fields of `D_u`, of the rotated `D_v` and of `D_{w_R}`, which satisfy its hypotheses
  by `exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`.
* **The glued orientation on kernels.** Since `D_u`, `D_v` and `D_{w_R}` are onto, their
  determinant lines are those of their kernels (`LinearMap.detLineEquivOfSurjective`). The
  isomorphism sends `a₁ ∧ ⋯ ∧ aₙ` tensored with `b₁ ∧ ⋯ ∧ bₘ`, for kernel bases of `D_u` and
  `D_v`, to `c₁ ∧ ⋯ ∧ cₙ₊ₘ`, where `c` is the glued basis: the pregluings of `(aᵢ, 0)` and then of
  `(0, bᵢ)`, projected to `ker D_{w_R}` along the range of `Q`, with no sign
  (`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul`,
  from the computation of gluing of surjective operators on kernel bases,
  `coe_detLineEquivOfSurjective_detLineGluingEquiv_detLineEquivOfSurjective_symm_tmul` in the
  namespace `ContinuousLinearMap`). For a rigid `u` (`D_u` bijective) and a cylinder `v` whose
  kernel is one-dimensional, the isomorphism sends the canonical orientation of `det D_u` tensored
  with any `ξ ∈ ker D_v` to the glued vector of `ξ`, an orientation of the line `ker D_{w_R}` when
  `ξ ≠ 0` (`TauCeti.SymplecticForm.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_eq_ι`). The
  intended application is the boundary of a one-dimensional moduli space, with `v` of index one
  and `ξ` the infinitesimal translation `∂s v`.

The comparison of this orientation with the orientation of the one-dimensional moduli space
induced by the gluing parameter, which needs the moduli space itself, and orientations of pieces
that are not regular, are not treated here.

## Main definitions

* `TauCeti.SymplecticForm.preglueEndDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_{w_R}` along the pre-glued pair of pants.

## Main results

* `TauCeti.SymplecticForm.eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul`: for
  long necks the gluing isomorphisms of any two right inverses of bounded norm differ by a positive
  factor.
* `coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul`, in
  `TauCeti.SymplecticForm`: the gluing isomorphism sends the orientations of the kernels of the
  pieces to the orientation of the glued kernel basis.
* `TauCeti.SymplecticForm.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_eq_ι`: for a rigid
  pair of pants and a cylinder with one-dimensional kernel, the gluing isomorphism sends the
  canonical orientation of `det D_u` tensored with `ξ ∈ ker D_v` to the glued vector of `ξ`.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Sections 3.3
  and A.2 (linear gluing and determinant line bundles).
* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38 (gluing of determinant lines along necks).
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
open scoped ENNReal NNReal TensorProduct

namespace TauCeti

namespace SymplecticForm

open Floer ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- If `D_v` is onto, so is the operator of the cylinder piece read in the end chart, stabilized by
the zero map on `Unit`: it is `D_v` followed by an invertible multiplication. -/
private theorem surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (q : Puncture)
    (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v)) :
    Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)) := fun y ↦ by
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  -- Multiplication by the inverse rotation followed by the rotation is the identity.
  have hinv := Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id (p := 2)
    hRot' hRot (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
  obtain ⟨ξ, hξ⟩ := hDv (Lp.operatorMultiplication 2 (hRot'.toLp _) y)
  rw [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hξ
  refine ⟨(ξ, ()), ?_⟩
  simpa [jetOperator_comp_eq_operatorMultiplication_comp hRot hFv, hξ] using
    DFunLike.congr_fun hinv y

/-- A right inverse `P` of the linearized operator `D_w` of a map `w` of the pair of pants gives the
right inverse `P × 0` of `D_w` stabilized by the glued stabilizer of the zero maps on `Unit`. -/
private theorem rightInverse_prod_zero_coprod_endGluedStabilizer_zero (ω : SymplecticForm V)
    (q : Puncture) (R : ℝ) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {w : ℝ × ℝ → V} {P : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hP : Function.RightInverse P (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w)) :
    Function.RightInverse (P.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w)).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))
            (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) R)) := fun y ↦ by
  have hy := hP y
  rw [floerConformalSobolevOperator_def] at hy
  simpa using hy

/-- If `D_u` is onto, so is the operator of its coefficient field stabilized by the zero map on
`Unit`. -/
private theorem surjective_jetOperator_floerConformalJetCoeff_coprod_zero (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)) :
    Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))) := fun y ↦ by
  obtain ⟨ξ, hξ⟩ := hDu y
  rw [floerConformalSobolevOperator_def] at hξ
  exact ⟨(ξ, ()), by simpa using hξ⟩

/-- If `D_v` is onto, so is the operator of its coefficient field. -/
private theorem surjective_jetOperator_floerJetCoeff (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (q : Puncture) {Jq : ℝ → V → AlmostComplexStructure V}
    {v : ℝ × ℝ → V} (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v)) :
    Function.Surjective ((jetOperator 2 StripSobolev.stripMeasure
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v)).comp (CylinderSobolev.H1 V).subtypeL) := by
  rw [← floerSobolevOperator_def]
  exact hDv

/-- If the pregluing of the kernels of `D_u` and `D_v` followed by the projection
`p ↦ p - Q (D_{w_R} p)` is a bijection onto `ker D_{w_R}`, then so is the gluing map of the
stabilized kernels of the operators of the coefficient fields, the one of `D_v` rotated in the end
chart, along the right inverse `Q × 0`. -/
private theorem bijective_endGluingKerMap_preglueEnd (ω : SymplecticForm V)
    {H : Puncture → ℝ → V → ℝ} (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q)))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ)) := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  generalize rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ = hQ'
  revert hQ' hQ h
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact fun hQ h hQ' ↦
    (bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue q R hQ hQ').2 h

/-- The gluing map of the stabilized kernels along the right inverse `Q × 0` reads, on the first
component, the pregluing followed by the projection `p ↦ p - Q (D_{w_R} p)`. -/
private theorem coe_endGluingKerMap_fst_eq_projKerOfRightInverse (ω : SymplecticForm V)
    (q : Puncture) {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (R : ℝ) {M N : ℝ × ℝ → V × V × V →L[ℝ] V} {w : ℝ × ℝ → V}
    {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w))
    (k : (((jetOperator 2 (volume.restrict thricePuncturedSphereReal) M).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))).ker ×
      (((jetOperator 2 StripSobolev.stripMeasure N).comp (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)).ker) :
    ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q) M N
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ) k :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (Unit × Unit)).1 =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (farEndTransfer q) R
          ((k.1 : _ × Unit), (k.2 : _ × Unit))).1 := by
  rw [ConformalBandChart.coe_endGluingKerMap_apply,
    ContinuousLinearMap.coe_projKerOfRightInverse_apply]
  simp [floerConformalSobolevOperator_def]

/-- **The determinant-line isomorphism along the pre-glued pair of pants.** Let `D_u` be the
linearized operator of a pair of pants `u` for the cylindrical weight, and `D_v` that of a Floer
cylinder `v` of the end datum of the end `q`, both onto with finite-dimensional kernels, as for
regular pieces. Let `Q` be a right inverse of the linearized operator `D_{w_R}` along the pre-glued
pair of pants `w_R = preglueEnd q x u v R`, such that the pregluing of the kernels followed by the
projection `p ↦ p - Q (D_{w_R} p)` is a bijection `ker D_u × ker D_v → ker D_{w_R}`, as it is for
long necks and right inverses of bounded norm
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`). This is the ordered
isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

of the gluing of determinant lines at the end `q` (`TauCeti.Floer.endGluingDetLineEquiv`), for the
stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, after identifying the
determinant line of `D_v` with that of its rotation in the end chart
(`TauCeti.detLineJetOperatorCompEquiv`). -/
noncomputable def preglueEndDetLineEquiv (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine ≃ₗ[ℝ]
      ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine :=
  have hRot := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  -- The stabilized gluing map is a bijection, since the gluing map of the kernels is.
  have hb := bijective_endGluingKerMap_preglueEnd ω q hHs hJq x hv hvB R hQ h
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks Kt u)))
      ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerSobolevOperator_def ω 2 _ _ _ v))).trans
        (detLineJetOperatorCompEquiv hRot.1 hRot.2.1 hRot.2.2
          (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
          (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ)
          (CylinderSobolev.H1 V).subtypeL))).trans
    ((endGluingDetLineEquiv (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ)
      (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
      (surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω q hHs hJq hv hvB
        hDv) hb).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks Kt (preglueEnd q x u v R))).symm))

/-- `TauCeti.SymplecticForm.preglueEndDetLineEquiv` is the gluing isomorphism of determinant lines
at the end `q` (`TauCeti.Floer.endGluingDetLineEquiv`) for the stabilizations by the zero maps on
`Unit` and the right inverse `Q × 0`, between the identifications of `det D_u`, `det D_v` and
`det D_{w_R}` with the determinant lines of the operators of their coefficient fields, the one of
`D_v` followed by the rotation of the end chart (`TauCeti.detLineJetOperatorCompEquiv`). -/
theorem preglueEndDetLineEquiv_apply (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker]
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R))).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          ((positiveEndBandChart q).endGluedStabilizer
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))
            (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure) R)))
    (hA₁ : Function.Surjective (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
            (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))))
    (hA₂ : Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)))
    (hb : Function.Bijective ((positiveEndBandChart q).endGluingKerMap (farEndTransfer q)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H q p.2) v ζ)) hQ'))
    (t : ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine) :
    preglueEndDetLineEquiv ω q hHs hJq x hv hvB hDu hDv R hQ h t =
      LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks Kt (preglueEnd q x u v R)).symm)
        (endGluingDetLineEquiv hQ' hA₁ hA₂ hb
          (TensorProduct.congr
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
                (ρ := cylindricalWeight) ω _ Ks Kt u)))
            ((LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerSobolevOperator_def ω 2 _ _ _ v))).trans
              (detLineJetOperatorCompEquiv
                (memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).1
                (memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).2.1
                (memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB).2.2
                (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
                (.of_forall fun ζ ↦ endModelRotation_neg_comp_endModelRotation q _ ζ)
                (CylinderSobolev.H1 V).subtypeL)) t)) :=
  (rfl)

/-- **For long necks the glued orientation along the pre-glued pair of pants does not depend on the
right inverse.** Under the hypotheses of
`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`, where `D_u` and `D_v`
have bounded right inverses `Q_u` and `Q_v`, fix a bound `C₁`. For every large gluing parameter `R`
and any two right inverses `Q` and `Q'` of the linearized operator `D_{w_R}` along the pre-glued
pair of pants `w_R = preglueEnd q x u v R` with `‖Q‖ ≤ C₁` and `‖Q'‖ ≤ C₁`, the gluing isomorphisms
`det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q` and from `Q'`
(`TauCeti.SymplecticForm.preglueEndDetLineEquiv`) differ by a positive factor, so they carry an
orientation of `det D_u ⊗ det D_v` to the same orientation of `det D_{w_R}`. Here `h` and `h'` are
the bijectivity of the kernel gluing maps along `Q` and `Q'`, which the isomorphisms take as
hypotheses; it holds for every large `R` and every such right inverse
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), and such right
inverses exist for a suitable `C₁` and every large `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`). -/
theorem eventually_forall_exists_pos_preglueEndDetLineEquiv_apply_eq_smul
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
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (C₁ : ℝ) :
    ∀ᶠ R in atTop,
      ∀ (Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
        (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)))
        (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator
          thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R))),
        ‖Q‖ ≤ C₁ → ‖Q'‖ ≤ C₁ →
        ∀ h h',
          ∃ c : ℝ, 0 < c ∧ ∀ t,
            preglueEndDetLineEquiv ω q hHs hJq (J := J) (Ks := Ks) (Kt := Kt) x (u := u) hv hvB
                (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R hQ' h'
                t =
              c • preglueEndDetLineEquiv ω q hHs hJq (J := J) (Ks := Ks) (Kt := Kt) x (u := u) hv
                hvB (rightInverse_of_comp hQu).surjective (rightInverse_of_comp hQv).surjective R
                hQ h t := by
  obtain ⟨hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH q hHs hJq hJqp hJ
      hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJq hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  have hQu' := hQu
  have hQv' := hQv
  rw [floerConformalSobolevOperator_def] at hQu'
  rw [floerSobolevOperator_def] at hQv'
  -- The right inverses of the pieces stabilized by the zero maps on `Unit`.
  have hQ₁ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu'
  have hQ₂ := (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ) hQv')
  -- The orientation statement of linear gluing at the end `q`, for the stabilizations by the zero
  -- maps on `Unit` and the coefficient fields of `D_u`, of the rotated `D_v` and of `D_{w_R}`.
  obtain ⟨δ, hδ, R₀, hR₀⟩ := exists_forall_ge_exists_pos_endGluingDetLineEquiv_apply_eq_smul q hM hN
    hMG hNG (T := 0) (ι₁ := (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal)))
    (ι₂ := (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure))
    (fun _ ↦ (Lp.coeFn_zero V 2 _).mono fun z hz _ ↦ by rw [zero_apply]; exact hz)
    (fun σ ↦ StripSobolev.ae_zero_apply_eq_zero σ) hQ₁ hQ₂ B C₁
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hM'B, hcore, hend⟩ hR
  intro Q Q' hQ hQ' hQn hQ'n h h'
  obtain ⟨hb, hb', c, hc, hct⟩ := hR₀ R hR _ hM' hM'B hcore hend _ _
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ)
    (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ')
    (by rwa [opNorm_prod_zero]) (by rwa [opNorm_prod_zero])
  refine ⟨c, hc, fun t ↦ ?_⟩
  -- Both isomorphisms are read through the gluing isomorphism at the end `q`.
  rw [preglueEndDetLineEquiv_apply (hb := hb') (hA₁ := fun y ↦ ⟨_, DFunLike.congr_fun hQ₁ y⟩)
      (hA₂ := fun y ↦ ⟨_, DFunLike.congr_fun hQ₂ y⟩),
    preglueEndDetLineEquiv_apply (hb := hb) (hA₁ := fun y ↦ ⟨_, DFunLike.congr_fun hQ₁ y⟩)
      (hA₂ := fun y ↦ ⟨_, DFunLike.congr_fun hQ₂ y⟩)]
  exact (congrArg _ (hct _ _ _)).trans (LinearEquiv.map_smul _ _ _)


/-- **The glued orientation of regular pieces is the orientation of the glued kernel basis.**
Under the hypotheses of `TauCeti.SymplecticForm.preglueEndDetLineEquiv`, the operators `D_u`, `D_v`
and `D_{w_R}` are onto, so their determinant lines are those of their kernels
(`LinearMap.detLineEquivOfSurjective`), oriented by ordered bases. Let `a` and `b` be families of
`dim ker D_u` and `dim ker D_v` kernel elements, and let `c` be their gluing: `c i` is the pregluing
of `(a i, 0)`, for the first `dim ker D_u` indices, and of `(0, b i)` for the others, projected to
`ker D_{w_R}` along the range of `Q`. Then the gluing isomorphism sends `a₁ ∧ ⋯ ∧ aₙ` tensored with
`b₁ ∧ ⋯ ∧ bₘ` to `c₁ ∧ ⋯ ∧ cₙ₊ₘ`, with no sign. -/
theorem coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : Fin (Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker) →
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : Fin (Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker) →
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker)
    (c : Fin (Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker +
        Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H q p.2) v).ker) →
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)).ker)
    (hc : ∀ i, c i = (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          ((((Fin.append (fun k ↦ (a k, 0)) (fun k ↦ (0, b k)) i).1 : _), ()),
            (((Fin.append (fun k ↦ (a k, 0)) (fun k ↦ (0, b k)) i).2 : _), ()))).1) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω q hHs hJq x hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm (exteriorPower.ιMulti ℝ _ a) ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ b))) :
        ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)).ker) =
      ExteriorAlgebra.ιMulti ℝ _ c := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff ω q hHs hJq hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff ω J Ks Kt u
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu
  have hA₂ :=
    surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω q hHs hJq hv hvB hDv
  have hU : Module.finrank ℝ Unit = 0 := Module.finrank_zero_of_subsingleton
  have hDv' := surjective_jetOperator_floerJetCoeff ω q hDv
  -- Read each determinant line on the kernel of the operator of its coefficient field.
  rw [preglueEndDetLineEquiv_apply ω q hHs hJq x hv hvB hDu hDv R hQ h
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ) hA₁ hA₂
      (bijective_endGluingKerMap_preglueEnd ω q hHs hJq x hv hvB R hQ h),
    TensorProduct.congr_tmul, LinearEquiv.trans_apply, detLineJetOperatorCompEquiv_def]
  simp only [LinearMap.detLineCongrOfEq_eq_detLineCongr]
  rw [LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDu
      (surjective_of_surjective_coprod_of_finrank_eq_zero hA₁ hU),
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv hDv',
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv'
      (surjective_of_surjective_coprod_of_finrank_eq_zero hA₂ hU), endGluingDetLineEquiv_def,
    LinearMap.detLineEquivOfSurjective_detLineCongr
      (surjective_of_surjective_coprod_of_finrank_eq_zero
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ).surjective
        Module.finrank_zero_of_subsingleton) hQ.surjective,
    LinearEquiv.coe_detLineCongr,
    -- The gluing isomorphism of the operators of the coefficient fields sends the transported
    -- kernel bases to the glued basis.
    coe_detLineEquivOfSurjective_detLineGluingEquiv_detLineEquivOfSurjective_symm_tmul hA₁ hA₂
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω q R hQ).surjective _ hU hU
      (by rw [floerConformalSobolevOperator_def]) (by rw [hker])
      (fun k ↦ ⟨(a k : _), by simpa [floerConformalSobolevOperator_def] using (a k).property⟩)
      (fun k ↦ ⟨(b k : _), by rw [hker]; exact (b k).property⟩) ?hx₁ ?hx₂
      (fun i ↦ ⟨(c i : _), by simpa [floerConformalSobolevOperator_def] using (c i).property⟩) ?hu,
    ExteriorAlgebra.map_apply_ιMulti]
  -- The glued family, read in the stabilized kernel: on the first component it is the projected
  -- pregluing of the statement, and the stabilizer component lies in `Unit × Unit`. After the
  -- cases, the two sides differ only by `(0, ()) = 0` in `H¹ × Unit`, the zero of a product.
  case hu =>
    intro i
    refine Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _))
    rw [LinearEquiv.ofBijective_apply, ContinuousLinearMap.coe_coe,
      coe_endGluingKerMap_fst_eq_projKerOfRightInverse, ContinuousLinearMap.kerCoprodHom_apply,
      hc i]
    induction i using Fin.addCases <;>
      simp only [Fin.append_left, Fin.append_right, Function.comp_apply, LinearMap.inl_apply,
        LinearMap.inr_apply, ContinuousLinearMap.kerCoprodHom_apply] <;> rfl
  -- The transports between kernels are the identity on the underlying vectors.
  all_goals
    try simp only [LinearEquiv.coe_detLineCongr, exteriorPower.ιMulti_apply_coe,
      ExteriorAlgebra.map_apply_ιMulti]
    exact congrArg _ (funext fun _ ↦ Subtype.ext (by
      simp only [LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.ofSubmodules_apply,
        LinearEquiv.refl_apply]))

/-- **The gluing isomorphism along a rigid pair of pants and a cylinder with a line of kernel.**
Let `u` be a pair of pants with `D_u` bijective and `v` a cylinder at its end `q` with `D_v` onto
and `ker D_v` one-dimensional, and let `ξ ∈ ker D_v` be arbitrary. Then the gluing isomorphism sends
the canonical orientation of `det D_u` (`LinearMap.detLineEquivOfBijective`) tensored with `ξ`, read
in `det D_v` through `LinearMap.detLineEquivOfSurjective`, to the glued vector
`p - Q (D_{w_R} p)` in the line `ker D_{w_R}`, where `p` is the pregluing of `(0, ξ)`. When
`ξ ≠ 0` both sides are orientations. This is
`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul`
for the empty family in `ker D_u` and the family `ξ` in `ker D_v`.

The intended application, not proved here, is the boundary of a one-dimensional moduli space of
pairs of pants: for `u` rigid, `v` of index one and `ξ` the translation vector `∂s v`, it compares
the glued orientation with the glued infinitesimal translation. -/
theorem coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_eq_ι
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ}
    (q : Puncture) (hHs : ContDiff ℝ 2 (uncurry (H q))) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ} (x : ℝ → V)
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker]
    (hDu : Function.Bijective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
        (preglueEnd q x u v R)))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (hv₁ : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H q p.2) v).ker = 1)
    (ξ : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H q p.2) v).ker) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω q hHs hJq x hv hvB hDu.2 hDv R hQ h
          ((LinearMap.detLineEquivOfBijective hDu).symm 1 ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ fun _ ↦ ξ))) :
        ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueEnd q x u v R)).ker) =
      ExteriorAlgebra.ι ℝ ((ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          ((0, ()), ((ξ : _), ()))).1) := by
  have h₀ := LinearMap.finrank_ker_eq_zero_of_injective hDu.1
  -- The canonical orientation of `det D_u` is the empty exterior product of `ker D_u = 0`.
  have hu₀ : (LinearMap.detLineEquivOfBijective hDu).symm 1 =
      (LinearMap.detLineEquivOfSurjective hDu.2).symm (exteriorPower.ιMulti ℝ _ 0) := by
    exact (LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hDu).trans
      (LinearMap.detLineEquivOfSurjective_symm_apply hDu.2 _ _ 0
        (TauCeti.detLineEquivOfFinrankEqZero_ιMulti _ 0)).symm
  rw [hu₀,
    coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul ω q hHs
      hJq x hv hvB hDu.2 hDv R hQ h _ _
      (fun _ ↦ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueEnd q x u v R)).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) (farEndTransfer q) R
          ((0, ()), ((ξ : _), ()))).1) ?_]
  · -- The glued family is one vector, indexed by `Fin (0 + 1)`.
    have hι : ∀ {n : ℕ} (_ : n = 1) (η : (ω.floerConformalSobolevOperator
        thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt (preglueEnd q x u v R)).ker),
        ExteriorAlgebra.ιMulti ℝ n (fun _ ↦ η) = ExteriorAlgebra.ι ℝ η := by
      rintro n rfl η
      simp
    exact hι ((congrArg₂ (· + ·) h₀ hv₁).trans (zero_add 1)) _
  · intro i
    induction i using Fin.addCases with
    | left k => exact (Fin.cast h₀ k).elim0
    | right k => simp

end SymplecticForm

end TauCeti
