/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine.Stabilized
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
public import TauCeti.Analysis.Sobolev.JetOperator.DetLine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Gluing.DetLine
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart.Gluing
import TauCeti.Analysis.Fredholm.DeterminantLine.Surjective
import TauCeti.Analysis.Fredholm.DeterminantLine.SurjectiveGluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing
import TauCeti.Analysis.Sobolev.Conformal.BandChart.Gluing.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Kernel
import TauCeti.LinearAlgebra.Determinant.DirectSum.Bijective
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Coprod

/-!
# The determinant line along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}` whose end `q` converges exponentially to a
one-periodic orbit `x`, and let `v` be a cylinder breaking off that end at `x`: a Floer cylinder of
the end datum of `q`, or more generally a solution of the Floer equation of a Hamiltonian
`H_{(s, t)}` depending on both coordinates of the cylinder, such as a continuation cylinder. At the
boundary of a one-dimensional moduli space of pairs of pants, the orientation of the glued
solutions near the broken configuration `(u, v)` must be the product of the orientations of the
pieces. Orientations of moduli spaces are orientations of the determinant lines of their linearized
operators, so the product is an isomorphism

`det D_u ⊗ det D_v ≃ det D_w`

for the realizations `D_u : W^{1,2}_0(S, V) → L²(S, V)` (for the cylindrical weight),
`D_v : W^{1,2}(ℝ × S¹, V) → L²` and `D_w` along a map `w` glued from `u` and `v`, with Floer data
`(J, K'_s, K'_t)` that may differ from the data `(J, K_s, K_t)` of `u`. The main instance is the
pre-glued pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`), with the data of
`u` when `v` is a Floer cylinder, and with the data whose continuation neck on `q` is placed at
`2R` when `v` is a continuation cylinder. This file constructs the isomorphism for regular pieces,
`D_u` and `D_v` onto, in the namespace `TauCeti.SymplecticForm`, from the construction through
finite-dimensional stabilizers, for pieces that are not regular, in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine.Stabilized`. Each construction
takes the gluing of the kernels along the chosen right inverse as a hypothesis. That this
hypothesis holds for long necks, and that the orientation the isomorphism transports then depends
neither on the right inverse nor on the stabilizers, is proved in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine.Independence`. The constructions
and their kernel descriptions take the band chart `B` and the transfer `Tr` of the gluing as
arguments: `positiveEndBandChart q` and `farEndTransfer q` for the end `q`, and the band chart of
the output end moved by `(c, 0)` with `TauCeti.Floer.recenteredFarEndTransfer` for the output end
recentred at `c` of the input-exchange family.

* **The isomorphism** (`TauCeti.SymplecticForm.preglueEndDetLineEquiv`). Stabilize `D_u`, `D_v` and
  `D_w` by the zero maps on `Unit`. For a right inverse `Q` of `D_w`, the map `Q × 0` is a right
  inverse of the stabilized `D_w`
  (`TauCeti.SymplecticForm.rightInverse_prod_zero_coprod_endGluedStabilizer_zero`). If the
  pregluing of the kernels at the gluing parameter `R` followed by the projection
  `p ↦ p - Q (D_w p)` is a bijection `ker D_u × ker D_v ≃ ker D_w`, as it is along the pre-glued
  pair of pants for long necks
  (`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`), then the
  stabilized gluing map is a bijection too, and the gluing isomorphism of determinant lines at the
  end of the band chart `B`, along the transfer `Tr`
  (`TauCeti.ConformalBandChart.endGluingDetLineEquiv`) applies: the isomorphism is the
  stabilized one (`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`) for these zero
  stabilizers, between the identifications of `det D_u` and `det D_w` with the determinant lines
  of the operators of their coefficient fields. Read in the end chart, the operator of the cylinder
  piece is `D_v` followed by multiplication by the rotation `a' + b' J_t(v)` of the
  end chart, an invertible field of maps; its determinant line is identified with that of `D_v` by
  `TauCeti.detLineJetOperatorCompEquiv`, the transport of determinant lines along the commuting
  square of the identity and this multiplication.
* **Pieces that are not regular** (`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`,
  in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.DetLine.Stabilized`). For
  finite-dimensional stabilizers `ι₁` of `D_u` and `ι₂` of the rotated `D_v`, supported away
  from the glued ends and making the stabilized operators onto, and a right inverse `Q` of an
  operator `D'` stabilized by the glued stabilizer with a bijective gluing map, the gluing
  isomorphism at the end of a band chart `B` along a transfer `Tr` after `det D_v ≃ det N` on the
  second factor is an isomorphism `det D_u ⊗ det D_v ≃ det D'`.
* **The glued orientation on kernels.** Since `D_u`, `D_v` and `D_w` are onto, their
  determinant lines are those of their kernels (`LinearMap.detLineEquivOfSurjective`). The
  isomorphism sends `a₁ ∧ ⋯ ∧ aₙ` tensored with `b₁ ∧ ⋯ ∧ bₘ`, for kernel bases of `D_u` and
  `D_v`, to `c₁ ∧ ⋯ ∧ cₙ₊ₘ`, where `c` is the glued basis: the pregluings of `(aᵢ, 0)` and then of
  `(0, bᵢ)`, projected to `ker D_w` along the range of `Q`, with no sign
  (`coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul`,
  from the computation of gluing of surjective operators on kernel bases,
  `coe_detLineEquivOfSurjective_detLineGluingEquiv_detLineEquivOfSurjective_symm_tmul` in the
  namespace `ContinuousLinearMap`). For a rigid `u` (`D_u` bijective) and a cylinder `v` whose
  kernel is one-dimensional, the isomorphism sends the canonical orientation of `det D_u` tensored
  with any `ξ ∈ ker D_v` to the glued vector of `ξ`, an orientation of the line `ker D_w` when
  `ξ ≠ 0` (`TauCeti.SymplecticForm.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_eq_ι`). The
  intended application is the boundary of a one-dimensional moduli space, with `v` of index one
  and `ξ` the infinitesimal translation `∂s v`.
* **The glued orientation read through the kernels**
  (`TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueEndDetLineEquiv`). The determinant line
  of an operator that is onto is the determinant line of its kernel
  (`LinearMap.detLineEquivOfSurjective`). Read in this way, the isomorphism of regular pieces sends
  `a ⊗ b` to the exterior product of `a ∈ det (ker D_u)` and `b ∈ det (ker D_v)` transported along
  the gluing isomorphism of the kernels `ker D_u × ker D_v ≃ ker D_w`
  (`TauCeti.ConformalBandChart.endPreglueKerEquiv`), which sends `(k₁, k₂)` to the projection
  `p - Q (D_w p)` of their pregluing `p`. No sign appears. This is the linear gluing statement
  `TauCeti.ConformalBandChart.detLineEquivOfSurjective_endGluingDetLineEquiv`, transported along the
  identifications of `D_u`, `D_v` and `D_w` with the operators of their coefficient fields.
* **A rigid pair of pants**
  (`TauCeti.SymplecticForm.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero`).
  If `D_u` has zero kernel, the generator `1` of `det D_u` glued to the exterior product of a family
  `ξ₁, …, ξₙ` in `ker D_v` is the exterior product of the glued vectors of the `ξᵢ`. For a regular
  Floer cylinder of index one, `ker D_v` is the line spanned by its infinitesimal translation
  `ξ = ∂s v`, and along the pre-glued pair of pants `w_R` the glued vector of `ξ` is its glued
  translation, which spans `ker D_{w_R}`
  (`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton`). So
  when a rigid pair of pants is glued to an index-one cylinder, the glued orientation of the line
  `ker D_{w_R}` is the one given by the glued translation.

The comparison of the glued translation with the derivative of the glued solutions in the neck
length, which identifies this orientation with the boundary orientation of the moduli space, is
not treated here.

## Main definitions

* `TauCeti.SymplecticForm.preglueEndDetLineEquiv`: the gluing isomorphism
  `det D_u ⊗ det D_v ≃ det D_w` for regular pieces.

## Main results

* `coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul`, in
  `TauCeti.SymplecticForm`: the gluing isomorphism sends the orientations of the kernels of the
  pieces to the orientation of the glued kernel basis.
* `TauCeti.SymplecticForm.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_eq_ι`: for a rigid
  pair of pants and a cylinder with one-dimensional kernel, the gluing isomorphism sends the
  canonical orientation of `det D_u` tensored with `ξ ∈ ker D_v` to the glued vector of `ξ`.
* `TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueEndDetLineEquiv`: read through the
  kernels, the gluing isomorphism is the exterior product transported along the gluing of kernels.
* `TauCeti.SymplecticForm.coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero`:
  for a rigid pair of pants, the glued orientation is given by the glued kernel vectors of the
  cylinder.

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
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ} (q : Puncture)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v)) :
    Function.Surjective (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)) := fun y ↦ by
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq
    hv hvB
  -- Multiplication by the inverse rotation followed by the rotation is the identity.
  have hinv := Lp.operatorMultiplication_comp_operatorMultiplication_eq_id_of_comp_eq_id (p := 2)
    hRot' hRot (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ)
  obtain ⟨ξ, hξ⟩ := hDv (Lp.operatorMultiplication 2 (hRot'.toLp _) y)
  rw [floerSobolevOperator_def, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] at hξ
  refine ⟨(ξ, ()), ?_⟩
  simpa [jetOperator_comp_eq_operatorMultiplication_comp hRot hFv, hξ] using
    DFunLike.congr_fun hinv y

/-- If `D_v` is onto, so is the operator of its coefficient field. -/
private theorem surjective_jetOperator_floerJetCoeff (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} {Jq : ℝ → V → AlmostComplexStructure V}
    {v : ℝ × ℝ → V} (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v)) :
    Function.Surjective ((jetOperator 2 StripSobolev.stripMeasure
      (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        Hv v)).comp (CylinderSobolev.H1 V).subtypeL) := by
  rw [← floerSobolevOperator_def]
  exact hDv

/-- If the pregluing of the kernels of `D_u` and `D_v` followed by the projection
`p ↦ p - Q (D_{w_R} p)` is a bijection onto `ker D_{w_R}`, then so is the gluing map of the
stabilized kernels of the operators of the coefficient fields, the one of `D_v` rotated in the end
chart, along the right inverse `Q × 0`. -/
private theorem bijective_endGluingKerMap_preglueEnd (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    Function.Bijective (B.endGluingKerMap Tr
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ))
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)) := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  generalize
    rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ = hQ'
  revert hQ' hQ h
  rw [floerConformalSobolevOperator_def, floerConformalSobolevOperator_def, ← hker]
  exact fun hQ h hQ' ↦
    (ConformalBandChart.bijective_endGluingKerMap_iff_bijective_projKerOfRightInverse_endPreglue
      B R hQ hQ').2 h

/-- The gluing map of the stabilized kernels along the right inverse `Q × 0` reads, on the first
component, the pregluing followed by the projection `p ↦ p - Q (D_{w_R} p)`. -/
private theorem coe_endGluingKerMap_fst_eq_projKerOfRightInverse (ω : SymplecticForm V)
    (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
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
    (B.endGluingKerMap Tr M N
        (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ) k :
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × (Unit × Unit)).1 =
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue Tr R
          ((k.1 : _ × Unit), (k.2 : _ × Unit))).1 := by
  rw [ConformalBandChart.coe_endGluingKerMap_apply,
    ContinuousLinearMap.coe_projKerOfRightInverse_apply]
  simp [floerConformalSobolevOperator_def]

/-- **The determinant-line isomorphism along the pre-glued pair of pants.** Let `D_u` be the
linearized operator of a pair of pants `u` for the cylindrical weight, and `D_v` that of a solution
`v` of the Floer equation of a Hamiltonian `H_{(s, t)}` on the cylinder, both onto with
finite-dimensional kernels, as for regular pieces. Let `Q` be a right inverse of the linearized
operator `D_{w_R}` of Floer data `(J, K'_s, K'_t)` along a map `w_R`, such that the pregluing of the
kernels at the gluing parameter `R`, in the band chart `B` and along the transfer `Tr`, followed by
the projection `p ↦ p - Q (D_{w_R} p)` is a bijection `ker D_u × ker D_v → ker D_{w_R}`. Here `D_v`
is read in `B` through the rotation of the end chart of the puncture `q`. For the end `q` itself,
`B = positiveEndBandChart q` and `Tr = farEndTransfer q`: along the pre-glued pair of pants
`w_R = preglueEnd q x u v R`, the hypothesis holds for long necks and right inverses of bounded
norm, for a Floer cylinder `v` with the data of `u`
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueEnd`) and for a continuation
cylinder `v` with the data of the continuation neck at `2R`
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_continuationNecks_preglueEnd`). For
the output end recentred at `c` of the input-exchange family, `q = ∞`,
`B = (positiveEndBandChart ∞).translate (c, 0)` and `Tr = recenteredFarEndTransfer hc₀ hc₁`, and the
hypothesis holds along `preglueAffineEnd c 1 ∞ x u v R`
(`eventually_forall_projKerOfRightInverse_endPreglue_bijective_preglueAffineEnd`).
This is the ordered isomorphism

`det D_u ⊗ det D_v ≃ det D_{w_R}`

of the gluing of a cylinder into the end of `B`
(`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`) for the stabilizations by the zero
maps on `Unit` and the right inverse `Q × 0`, between the identifications of `det D_u` and
`det D_{w_R}` with the determinant lines of the operators of their coefficient fields. Its value
does not depend on `B`, only on `Tr` (`TauCeti.SymplecticForm.preglueEndDetLineEquiv_bandChart_eq`).
-/
noncomputable def preglueEndDetLineEquiv (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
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
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q hHv hJq
      hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  -- The stabilized gluing map is a bijection, since the gluing map of the kernels is.
  have hb := bijective_endGluingKerMap_preglueEnd ω q B Tr hHv hJq hv hvB R hQ h
  (TensorProduct.congr
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks Kt u))) (LinearEquiv.refl ℝ _)).trans
    ((ω.floerCylinderEndGluingDetLineEquiv q hHv hJq hv hvB
      (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)
      (surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu)
      (surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω q hHv hJq hv hvB
        hDv) hb).trans
      (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks' Kt' w)).symm))

/-- `TauCeti.SymplecticForm.preglueEndDetLineEquiv` is the gluing isomorphism of a Floer cylinder
into the end `q` for any stabilizers (`TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`)
at the stabilizations by the zero maps on `Unit` and the right inverse `Q × 0`, between the
identifications of `det D_u` and `det D_{w_R}` with the determinant lines of the operators of their
coefficient fields. So `TauCeti.SymplecticForm.preglueEndDetLineEquiv` is the case of the zero
stabilizers on `Unit` of `TauCeti.SymplecticForm.floerCylinderEndGluingDetLineEquiv`. -/
theorem preglueEndDetLineEquiv_apply (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker]
    (hQ' : Function.RightInverse (Q.prod (0 : _ →L[ℝ] Unit × Unit))
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w)).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          (B.endGluedStabilizer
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
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).coprod
        (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)))
    (hb : Function.Bijective (B.endGluingKerMap Tr
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
      (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)) hQ'))
    (t : ((ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →L[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)) :
          ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight →ₗ[ℝ]
            Lp V 2 (volume.restrict thricePuncturedSphereReal)).detLine ⊗[ℝ]
      ((ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v :
          CylinderSobolev.W1p V 2 →L[ℝ] Lp V 2 StripSobolev.stripMeasure) :
          CylinderSobolev.W1p V 2 →ₗ[ℝ] Lp V 2 StripSobolev.stripMeasure).detLine) :
    preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ h t =
      LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
        (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
          (ρ := cylindricalWeight) ω _ Ks' Kt' w).symm)
        (ω.floerCylinderEndGluingDetLineEquiv q hHv hJq hv hvB hQ' hA₁ hA₂ hb
          (TensorProduct.congr
            (LinearMap.detLineCongrOfEq (congrArg ContinuousLinearMap.toLinearMap
              (floerConformalSobolevOperator_def (U := thricePuncturedSphereReal)
                (ρ := cylindricalWeight) ω _ Ks Kt u))) (LinearEquiv.refl ℝ _) t)) :=
  (rfl)

/-- Right inverses `Q_u` of `D_u` and `Q_v` of `D_v` give right inverses of the operators of their
coefficient fields stabilized by the zero maps on `Unit`, the one of `D_v` read in the end chart
of `q` through the rotation of `TauCeti.Floer.endModelRotation`. These are the stabilized pieces of
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`. -/
theorem exists_comp_eq_id_coprod_zero_of_comp_eq_id (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ} (q : Puncture) (hHv : ContDiff ℝ 2 (uncurry Hv))
    {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u v : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).comp Qv = ContinuousLinearMap.id ℝ _) :
    (∃ Q₁ : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight × Unit,
      (((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
        (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 (volume.restrict thricePuncturedSphereReal))).comp Q₁ =
        ContinuousLinearMap.id ℝ _) ∧
    ∃ Q₂ : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.H1 V × Unit,
      (((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
        (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
            (fun _ _ ↦ 0) Hv v ζ)).comp (CylinderSobolev.H1 V).subtypeL).coprod
          (0 : Unit →L[ℝ] Lp V 2 StripSobolev.stripMeasure)).comp Q₂ =
        ContinuousLinearMap.id ℝ _ := by
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff_of_contDiff ω q hHv hJq
    hv hvB
  rw [floerConformalSobolevOperator_def] at hQu
  rw [floerSobolevOperator_def] at hQv
  exact ⟨⟨_, (coprod_zero_comp_prod_zero (M₂ := Unit) _ Qu).trans hQu⟩, _,
    (coprod_zero_comp_prod_zero (M₂ := Unit) _ _).trans
      (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
        (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg q _ ζ) hQv)⟩

/-- **Independence of the right inverse, from the stabilized gluing isomorphisms.** Under the
hypotheses of `TauCeti.SymplecticForm.preglueEndDetLineEquiv` for two right inverses `Q` and `Q'`
of `D_{w_R}`, suppose that the gluing isomorphisms at the end of the band chart `B`
(`TauCeti.ConformalBandChart.endGluingDetLineEquiv`), for the stabilizations by the zero maps on
`Unit` and the right inverses `Q' × 0` and `Q × 0`, differ by a positive factor. Then so do the
isomorphisms `det D_u ⊗ det D_v ≃ det D_{w_R}` built from `Q'` and from `Q`. This reduces the
independence of the glued orientation of regular pieces to its stabilized form for any band chart
and transfer. -/
theorem exists_pos_preglueEndDetLineEquiv_apply_eq_smul_of_endGluingDetLineEquiv
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    [FiniteDimensional ℝ ((jetOperator 2 (volume.restrict thricePuncturedSphereReal)
      (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)).comp
          (ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight).subtypeL).ker]
    [FiniteDimensional ℝ ((jetOperator 2 StripSobolev.stripMeasure fun ζ ↦
      (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          Hv v ζ)).comp
            (CylinderSobolev.H1 V).subtypeL).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q Q' : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (hQ' : Function.RightInverse Q' (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (hR : ∃ (hb : Function.Bijective (B.endGluingKerMap Tr
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
        (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ)))
      (hb' : Function.Bijective (B.endGluingKerMap Tr
        (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u)
        (fun ζ ↦ (endModelRotation q (fun t ↦ Jq t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            Hv v ζ)) (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ')))
      (a : ℝ), 0 < a ∧ ∀ hA₁ hA₂ t,
        B.endGluingDetLineEquiv (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ')
            hA₁ hA₂ hb' t =
          a • B.endGluingDetLineEquiv
            (rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ) hA₁ hA₂ hb t)
    (h h') :
    ∃ a : ℝ, 0 < a ∧ ∀ t,
      preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ' h' t =
        a • preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ h t := by
  obtain ⟨hb, hb', a, ha, hat⟩ := hR
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu
  have hA₂ :=
    surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω q hHv hJq hv hvB hDv
  refine ⟨a, ha, fun t ↦ ?_⟩
  rw [preglueEndDetLineEquiv_apply (hb := hb') (hA₁ := hA₁) (hA₂ := hA₂),
    preglueEndDetLineEquiv_apply (hb := hb) (hA₁ := hA₁) (hA₂ := hA₂),
    floerCylinderEndGluingDetLineEquiv_apply, floerCylinderEndGluingDetLineEquiv_apply]
  exact (congrArg _ (hat hA₁ hA₂ _)).trans (LinearEquiv.map_smul _ _ _)

/-! ### The glued orientation read through the kernels -/

/-- **The glued orientation of regular pieces, read through the kernels.** Under the hypotheses of
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`, read the determinant lines of the surjective
operators `D_u`, `D_v` and `D_{w_R}` as the determinant lines of their kernels
(`LinearMap.detLineEquivOfSurjective`). Then the gluing isomorphism
`det D_u ⊗ det D_v ≃ det D_{w_R}` sends `a ⊗ b` to the exterior product of `a` and `b`
(`TauCeti.detLineProdEquiv`) transported along the gluing isomorphism of the kernels
`ker D_u × ker D_v ≃ ker D_{w_R}` (`TauCeti.ConformalBandChart.endPreglueKerEquiv`), with no sign.
So the glued orientation of `ker D_{w_R}` is that of the glued images of an oriented basis of
`ker D_u` followed by an oriented basis of `ker D_v`. -/
theorem detLineEquivOfSurjective_preglueEndDetLineEquiv (ω : SymplecticForm V)
    {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : TauCeti.detLine ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : TauCeti.detLine ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) :
    LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm a ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm b)) =
      (ConformalBandChart.endPreglueKerEquiv Tr R hQ h).detLineCongr
        (TauCeti.detLineProdEquiv ℝ _ _ (a ⊗ₜ b)) := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  have :=
    finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q hHv hJq
      hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hQ' := rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ
  have hA₂ :=
    surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω q hHv hJq hv hvB hDv
  -- The operators of the coefficient fields of `D_u`, `D_{w_R}`, `D_v` and the rotated `D_v`.
  have hDu' := hDu
  have hQw := hQ
  have hDv' := hDv
  have hDv'' := hA₂
  rw [floerConformalSobolevOperator_def] at hDu' hQw
  rw [floerSobolevOperator_def] at hDv'
  rw [coprod_zero_right, coe_comp] at hDv''
  -- Read the gluing isomorphism on the kernels of the coefficient fields.
  rw [preglueEndDetLineEquiv_apply ω q B Tr hHv hJq hv hvB hDu hDv R hQ h hQ'
      (by rw [coprod_zero_right, coe_comp]; exact hDu'.comp Prod.fst_surjective) hA₂
      (bijective_endGluingKerMap_preglueEnd ω q B Tr hHv hJq hv hvB R hQ h),
    floerCylinderEndGluingDetLineEquiv_apply,
    LinearMap.detLineEquivOfSurjective_detLineCongrOfEq hQw.surjective hQ.surjective,
    TensorProduct.congr_tmul, TensorProduct.congr_tmul, LinearEquiv.refl_apply,
    LinearEquiv.refl_apply, LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDu hDu',
    LinearEquiv.trans_apply, LinearMap.detLineCongrOfEq_detLineEquivOfSurjective_symm hDv hDv',
    detLineJetOperatorCompEquiv_def,
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv' hDv''.of_comp,
    -- The gluing isomorphism of the kernels, read on the kernels of the coefficient fields.
    ConformalBandChart.detLineEquivOfSurjective_endGluingDetLineEquiv _ hQw hQ' hDu' hDv''.of_comp
      _ _ _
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

/-- **The isomorphism of regular pieces does not depend on the band chart.** The band chart `B`
enters `TauCeti.SymplecticForm.preglueEndDetLineEquiv` only through the stabilized gluing
isomorphism, and the isomorphism depends only on the transfer `Tr`: read through the kernels, it is
the exterior product transported along the gluing of the kernels along `Tr`
(`TauCeti.SymplecticForm.detLineEquivOfSurjective_preglueEndDetLineEquiv`), and pure tensors span
the tensor product of the determinant lines. So, for instance, the isomorphisms for
`positiveEndBandChart ∞` and for its translate by `(c, 0)` agree at the same transfer. -/
theorem preglueEndDetLineEquiv_bandChart_eq (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B B' : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1) :
    preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ h =
      preglueEndDetLineEquiv ω q B' Tr hHv hJq hv hvB hDu hDv R hQ h := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun x y ↦ ?_)
  obtain ⟨a, rfl⟩ := (LinearMap.detLineEquivOfSurjective hDu).symm.surjective x
  obtain ⟨b, rfl⟩ := (LinearMap.detLineEquivOfSurjective hDv).symm.surjective y
  apply (LinearMap.detLineEquivOfSurjective hQ.surjective).injective
  exact (detLineEquivOfSurjective_preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ h a
    b).trans (detLineEquivOfSurjective_preglueEndDetLineEquiv ω q B' Tr hHv hJq hv hvB hDu hDv R hQ
      h a b).symm

/-- **Gluing a rigid pair of pants to a cylinder.** Under the hypotheses of
`TauCeti.SymplecticForm.preglueEndDetLineEquiv`, suppose that `D_u` has zero kernel, as for a rigid
regular pair of pants, so that `det D_u` has the canonical generator `1`. Then for every family
`ξ₁, …, ξₙ` in the kernel of `D_v`, `n = dim ker D_v`, the gluing isomorphism sends
`1 ⊗ (ξ₁ ∧ ⋯ ∧ ξₙ)`, read through the kernels, to the exterior product of the glued vectors
`endPreglueKerEquiv Tr R hQ h (0, ξᵢ)`, the projections `p - Q (D_{w_R} p)` of
the pregluings `p` of `(0, ξᵢ)`, as elements of the exterior algebra of `ker D_{w_R}`. For a
Floer cylinder `v` of index one, `n = 1` and `ker D_v` is the line spanned by its translation
`ξ = ∂s v` (`exists_ker_floerSobolevOperator_eq_span_singleton_of_finrank_eq_one`), and
`ker D_{w_R}` is spanned by the glued translation
(`exists_forall_eventually_ker_floerConformalSobolevOperator_preglueEnd_eq_span_singleton`): the
glued orientation of `ker D_{w_R}` is the one given by the glued translation of `v`. -/
theorem coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_of_finrank_eq_zero
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (hu0 : Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker = 0)
    (ξ : Fin (Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) →
      (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) Hv v).ker) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm
              ((TauCeti.detLineEquivOfFinrankEqZero hu0).symm 1) ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ ξ))) :
          ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
              w).ker) =
      ExteriorAlgebra.ιMulti ℝ _ fun i ↦
        ConformalBandChart.endPreglueKerEquiv Tr R hQ h (0, ξ i) := by
  have : Subsingleton (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker :=
    Module.finrank_zero_iff.1 hu0
  -- With a zero first factor, the kernel of `D_v` is the product of the kernels.
  let e := LinearEquiv.ofBijective (LinearMap.inr ℝ
    (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker
    (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).ker)
    ⟨LinearMap.inr_injective, fun k ↦ ⟨k.2, Prod.ext (Subsingleton.elim _ _) rfl⟩⟩
  -- `e` is `LinearMap.inr`, so its second component is the identity.
  have he (k) : (e k).2 = k := rfl
  rw [detLineEquivOfSurjective_preglueEndDetLineEquiv,
    TauCeti.detLineProdEquiv_detLineEquivOfFinrankEqZero_symm_one_tmul hu0 e he,
    ← LinearEquiv.trans_apply, ← LinearEquiv.detLineCongr_trans,
    LinearEquiv.coe_detLineCongr_of_coe_eq_ιMulti _ (exteriorPower.ιMulti_apply_coe _ _ ξ)]
  refine congrArg (ExteriorAlgebra.ιMulti ℝ _) (funext fun i ↦ ?_)
  rw [Function.comp_apply, LinearEquiv.trans_apply]
  exact congrArg _ (Prod.ext (Subsingleton.elim _ _) (he _))

/-- **The glued orientation of regular pieces is the orientation of the glued kernel basis.**
Under the hypotheses of `TauCeti.SymplecticForm.preglueEndDetLineEquiv`, the operators `D_u`, `D_v`
and `D_{w_R}` are onto, so their determinant lines are those of their kernels
(`LinearMap.detLineEquivOfSurjective`), oriented by ordered bases. Let `a` and `b` be families of
`dim ker D_u` and `dim ker D_v` kernel elements, and let `c` be their gluing: `c i` is the pregluing
of `(a i, 0)`, for the first `dim ker D_u` indices, and of `(0, b i)` for the others, projected to
`ker D_{w_R}` along the range of `Q`. Then the gluing isomorphism sends `a₁ ∧ ⋯ ∧ aₙ` tensored with
`b₁ ∧ ⋯ ∧ bₘ` to `c₁ ∧ ⋯ ∧ cₙ₊ₘ`, with no sign. -/
theorem coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Surjective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (a : Fin (Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker) →
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker)
    (b : Fin (Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) →
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker)
    (c : Fin (Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker +
        Module.finrank ℝ (ω.floerSobolevOperator 2
          (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker) →
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).ker)
    (hc : ∀ i, c i = (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          ((((Fin.append (fun k ↦ (a k, 0)) (fun k ↦ (0, b k)) i).1 : _), ()),
            (((Fin.append (fun k ↦ (a k, 0)) (fun k ↦ (0, b k)) i).2 : _), ()))).1) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu hDv R hQ h
          ((LinearMap.detLineEquivOfSurjective hDu).symm (exteriorPower.ιMulti ℝ _ a) ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ b))) :
        ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).ker) =
      ExteriorAlgebra.ιMulti ℝ _ c := by
  have hker := ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q hHv hJq hv hvB
  have := finiteDimensional_ker_jetOperator_endModelRotation_comp_floerJetCoeff_of_contDiff ω q hHv
    hJq hv hvB
  have := finiteDimensional_ker_jetOperator_floerConformalJetCoeff thricePuncturedSphereReal
    cylindricalWeight ω (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
  have hA₁ := surjective_jetOperator_floerConformalJetCoeff_coprod_zero ω hDu
  have hA₂ :=
    surjective_jetOperator_endModelRotation_comp_floerJetCoeff_coprod_zero ω q hHv hJq hv hvB hDv
  have hU : Module.finrank ℝ Unit = 0 := Module.finrank_zero_of_subsingleton
  have hDv' := surjective_jetOperator_floerJetCoeff ω hDv
  have hQ' := rightInverse_prod_zero_coprod_endGluedStabilizer_zero ω B R hQ
  -- Read each determinant line on the kernel of the operator of its coefficient field.
  rw [preglueEndDetLineEquiv_apply ω q B Tr hHv hJq hv hvB hDu hDv R hQ h hQ' hA₁ hA₂
      (bijective_endGluingKerMap_preglueEnd ω q B Tr hHv hJq hv hvB R hQ h),
    TensorProduct.congr_tmul, floerCylinderEndGluingDetLineEquiv_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, LinearEquiv.refl_apply, LinearEquiv.trans_apply,
    detLineJetOperatorCompEquiv_def]
  simp only [LinearMap.detLineCongrOfEq_eq_detLineCongr]
  rw [LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDu
      (surjective_of_surjective_coprod_of_finrank_eq_zero hA₁ hU),
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv hDv',
    LinearMap.detLineCongr_detLineEquivOfSurjective_symm hDv'
      (surjective_of_surjective_coprod_of_finrank_eq_zero hA₂ hU),
    ConformalBandChart.endGluingDetLineEquiv_def,
    LinearMap.detLineEquivOfSurjective_detLineCongr
      (surjective_of_surjective_coprod_of_finrank_eq_zero hQ'.surjective
        Module.finrank_zero_of_subsingleton) hQ.surjective,
    LinearEquiv.coe_detLineCongr,
    -- The gluing isomorphism of the operators of the coefficient fields sends the transported
    -- kernel bases to the glued basis.
    coe_detLineEquivOfSurjective_detLineGluingEquiv_detLineEquivOfSurjective_symm_tmul hA₁ hA₂
      hQ'.surjective _ hU hU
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
    (ω : SymplecticForm V) {Hv : ℝ × ℝ → V → ℝ}
    (q : Puncture) (B : ConformalBandChart thricePuncturedSphereReal)
    (Tr : CylinderSobolev.H1 V →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight)
    (hHv : ContDiff ℝ 2 (uncurry Hv)) {Jq : ℝ → V → AlmostComplexStructure V}
    (hJq : ContDiff ℝ 1 fun p : ℝ × V ↦ (Jq p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    {u v w : ℝ × ℝ → V} (hv : ContDiff ℝ 1 v)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v ζ‖ ≤ Bv)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker]
    (hDu : Function.Bijective (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u))
    (hDv : Function.Surjective (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v))
    (R : ℝ) {Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQ : Function.RightInverse Q (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w))
    (h : Function.Bijective fun k : (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker ×
        (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
          (fun _ _ ↦ 0) Hv v).ker ↦
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          (((k.1 : _), ()), ((k.2 : _), ()))).1)
    (hv₁ : Module.finrank ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) Hv v).ker = 1)
    (ξ : (ω.floerSobolevOperator 2 (fun p y ↦ (Jq p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) Hv v).ker) :
    (LinearMap.detLineEquivOfSurjective hQ.surjective
        (preglueEndDetLineEquiv ω q B Tr hHv hJq hv hvB hDu.2 hDv R hQ h
          ((LinearMap.detLineEquivOfBijective hDu).symm 1 ⊗ₜ
            (LinearMap.detLineEquivOfSurjective hDv).symm (exteriorPower.ιMulti ℝ _ fun _ ↦ ξ))) :
        ExteriorAlgebra ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt' w).ker) =
      ExteriorAlgebra.ι ℝ ((ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
          w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          ((0, ()), ((ξ : _), ()))).1) := by
  have h₀ := LinearMap.finrank_ker_eq_zero_of_injective hDu.1
  -- The canonical orientation of `det D_u` is the empty exterior product of `ker D_u = 0`.
  have hu₀ : (LinearMap.detLineEquivOfBijective hDu).symm 1 =
      (LinearMap.detLineEquivOfSurjective hDu.2).symm (exteriorPower.ιMulti ℝ _ 0) := by
    exact (LinearMap.detLineEquivOfBijective_symm_one_eq_ιMulti_tmul hDu).trans
      (LinearMap.detLineEquivOfSurjective_symm_apply hDu.2 _ _ 0
        (TauCeti.detLineEquivOfFinrankEqZero_ιMulti _ 0)).symm
  rw [hu₀,
    coe_detLineEquivOfSurjective_preglueEndDetLineEquiv_detLineEquivOfSurjective_symm_tmul ω q B Tr
      hHv hJq hv hvB hDu.2 hDv R hQ h _ _
      (fun _ ↦ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
        cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks' Kt'
          w).projKerOfRightInverse Q hQ
        (ConformalBandChart.endPreglue (S₁ := Unit) (S₂ := Unit) Tr R
          ((0, ()), ((ξ : _), ()))).1) ?_]
  · -- The glued family is one vector, indexed by `Fin (0 + 1)`.
    exact .trans (TauCeti.ExteriorAlgebra.ιMulti_comp_cast
      ((congrArg₂ (· + ·) h₀ hv₁).trans (zero_add 1)) fun _ ↦ _) (by simp)
  · intro i
    induction i using Fin.addCases with
    | left k => exact (Fin.cast h₀ k).elim0
    | right k => simp

end SymplecticForm

end TauCeti
