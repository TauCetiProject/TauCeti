/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
public import TauCeti.Topology.Instances.AddCircle.UnitInterval
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
public import TauCeti.Topology.MetricSpace.TranslationLength

import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Translation
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.LocalIsometry
import TauCeti.Topology.MetricSpace.Orbit.StabilizerBall.Quotient

/-!
# Projected hyperbolic axes in Fuchsian quotients

A hyperbolic element of a discrete torsion-free subgroup of `PSL(2, ℝ)` translates its oriented
unit-speed axis by its positive translation length. The axis projects to a loop of that length
in the orbit-metric quotient. Its periodic real parametrization is locally isometric at every
parameter, including the endpoints of a period.

Length is the extended variation of a loop traversed once on the unit interval. Lifting a free
homotopy transports the deck relation at the ends of the axis segment to the ends of the
competing lift. Subdividing this lift into intervals in isometry neighborhoods bounds its
endpoint distance by the length of the competing loop. This applies to proper powers as well.

## Main declarations

* `projectedAxis` is the closed unit-speed local geodesic.
* `exists_isometry_projectedAxis_restrict_ball` gives the local isometry at every real parameter.
* `eVariationOn_projectedAxis_comp_ofUnitInterval` computes the length of one traversal.
* `ofReal_translationLength_le_eVariationOn_of_homotopic_projectedAxis` gives a lower bound on the
  length of every freely homotopic loop.

## References

The analogous covering and length arguments in lean-low-dimensional-topology are distributed
under Apache 2.0.

* Covering descent of the geodesic.
  [OriginalClosedGeodesicExistence.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalClosedGeodesicExistence.lean)
* Comparison of the closed geodesic length with translation length.
  [OriginalClosedGeodesicLength.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalClosedGeodesicLength.lean#L267)
-/

public section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
open Metric MulAction Set Topology UpperHalfPlane
open scoped ENNReal MatrixGroups unitInterval

namespace TauCeti.UpperHalfPlane

variable {Γ : Subgroup PSL(2, ℝ)} {g : Γ} {p : PSL(2, ℝ)} {L : ℝ}

private theorem projectedAxis_periodic (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) :
    Function.Periodic (fun t : ℝ ↦ (⟦geodesicLine p t⟧ : orbitRel.Quotient Γ ℍ)) L := by
  intro t
  simp only [geodesicLine_add_eq_smul_of_eq_conj_dilation h]
  exact orbitRel.Quotient.quotient_smul_eq (g := g)

/-- The projection of a framed axis to the orbit quotient, descending to `AddCircle L`
for the dilation shift `L`. -/
noncomputable def projectedAxis (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) :
    C(AddCircle L, orbitRel.Quotient Γ ℍ) :=
  ⟨(projectedAxis_periodic h).lift,
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      (continuous_quotient_mk'.comp (isometry_geodesicLine p).continuous)⟩

/-- The projected axis at a real parameter is the orbit class of the axis at that parameter. -/
@[simp]
theorem projectedAxis_apply (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) (t : ℝ) :
    projectedAxis h (t : AddCircle L) = ⟦geodesicLine p t⟧ :=
  (projectedAxis_periodic h).lift_coe t

@[simps]
private noncomputable def axisTraversal (p : PSL(2, ℝ)) (L : ℝ) : C(I, ℍ) :=
  ⟨fun t ↦ geodesicLine p ((t : ℝ) * L),
    (isometry_geodesicLine p).continuous.comp (continuous_subtypeVal.mul continuous_const)⟩

variable [DiscreteTopology Γ] [IsMulTorsionFree Γ]

private theorem exists_isometry_ball_quotientMk (x : ℍ) :
    ∃ r > 0, Isometry ((ball x r).domRestrict (Quotient.mk (orbitRel Γ ℍ))) := by
  let : IsCancelSMul Γ ℍ := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  have hcov : IsCoveringMap (Quotient.mk (orbitRel Γ ℍ)) := hq.isCoveringMap
  have hset :
      (Quotient.mk (orbitRel Γ ℍ)) ⁻¹' {(⟦x⟧ : orbitRel.Quotient Γ ℍ)} = orbit Γ x :=
    Set.ext fun _ ↦ hq.apply_eq_iff_mem_orbit
  have horbit : IsDiscrete (orbit Γ x) := hset ▸ isDiscrete_iff_discreteTopology.mpr
    (hcov (⟦x⟧ : orbitRel.Quotient Γ ℍ)).discreteTopology_fiber
  exact exists_isometry_domRestrict_ball_quotientMk_of_isDiscrete Γ x horbit
    (IsCancelSMul.stabilizer_eq_bot x)

/-- In the real parametrization of the circle, the projected axis is isometric on a
neighborhood of every parameter, including the endpoints of the period. -/
theorem exists_isometry_projectedAxis_restrict_ball
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) (t : ℝ) :
    ∃ r > 0, Isometry (fun s : ball t r ↦ projectedAxis h ((s : ℝ) : AddCircle L)) := by
  obtain ⟨r, hr, hq⟩ := exists_isometry_ball_quotientMk (Γ := Γ) (geodesicLine p t)
  refine ⟨r, hr, Isometry.of_dist_eq fun u v ↦ ?_⟩
  have hmaps := (isometry_geodesicLine p).mapsTo_ball t r
  simpa only [projectedAxis_apply, domRestrict_apply, Subtype.dist_eq] using
    (hq.dist_eq ⟨_, hmaps u.property⟩ ⟨_, hmaps v.property⟩).trans
      ((isometry_geodesicLine p).dist_eq (u : ℝ) (v : ℝ))

/-- The length of the projected axis over one traversal equals the translation length of its
deck element. At zero shift the unit-interval traversal is constant. -/
theorem eVariationOn_projectedAxis_comp_ofUnitInterval
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) :
    eVariationOn (projectedAxis h ∘ AddCircle.ofUnitInterval L) univ =
      ENNReal.ofReal (translationLength ℍ (g : PSL(2, ℝ))) := by
  let q := Quotient.mk (orbitRel Γ ℍ)
  have htraversal : projectedAxis h ∘ AddCircle.ofUnitInterval L = q ∘ axisTraversal p L := by
    funext t
    simp only [Function.comp_apply, AddCircle.ofUnitInterval_apply, projectedAxis_apply,
      axisTraversal_apply, q]
  have hlength : translationLength ℍ (g : PSL(2, ℝ)) = |L| := by
    rw [h, translationLength_conj, translationLength_dilation]
  rw [htraversal, hlength]
  refine le_antisymm ?_ ?_
  · have hlip : LipschitzWith ‖L‖₊ (q ∘ axisTraversal p L) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      simp only [Function.comp_apply, axisTraversal_apply, Subtype.dist_eq]
      refine (orbitRel.Quotient.dist_mk_mk_le (G := Γ) _ _).trans_eq ?_
      rw [(isometry_geodesicLine p).dist_eq, dist_mul_right₀, coe_nnNorm, mul_comm]
    simpa only [← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs] using
      hlip.lipschitzOnWith.eVariationOn_unitInterval_le (s := univ)
  · calc
      ENNReal.ofReal |L| = edist (axisTraversal p L 0) (axisTraversal p L 1) := by
        rw [axisTraversal_apply, axisTraversal_apply, Icc.coe_zero, Icc.coe_one, zero_mul, one_mul,
          edist_comm, edist_dist, dist_geodesicLine, sub_zero]
      _ ≤ _ := eVariationOn.edist_endpoints_le_comp_of_isometry_ball
        (axisTraversal p L).continuous (exists_isometry_ball_quotientMk (Γ := Γ))

private theorem exists_lift_of_projectedAxis_homotopic
    {h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹}
    {γ : C(AddCircle L, orbitRel.Quotient Γ ℍ)}
    (hγ : (projectedAxis h).Homotopic γ) :
    ∃ f : C(I, ℍ), (Quotient.mk (orbitRel Γ ℍ) ∘ f) = γ ∘ AddCircle.ofUnitInterval L ∧
      f 1 = g • f 0 := by
  obtain ⟨H⟩ := hγ
  let K := H.compContinuousMap (AddCircle.ofUnitInterval L)
  have hzero (t : I) : K (0, t) = ⟦axisTraversal p L t⟧ := by
    rw [K.apply_zero, ContinuousMap.comp_apply, AddCircle.ofUnitInterval_apply, projectedAxis_apply,
      axisTraversal_apply]
  let : IsCancelSMul Γ ℍ := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  have hcov := hq.isCoveringMap
  let lift := hcov.liftHomotopy K.toContinuousMap (axisTraversal p L) hzero
  have hlifts : Quotient.mk (orbitRel Γ ℍ) ∘ lift = K := by
    rw [← K.coe_toContinuousMap]
    exact hcov.liftHomotopy_lifts _ _ _
  have hproj (s t : I) : ⟦lift (s, t)⟧ = K (s, t) := by
    simpa only [Function.comp_apply] using congr_fun hlifts (s, t)
  have hbase (t : I) : lift (0, t) = axisTraversal p L t := hcov.liftHomotopy_zero _ _ _ t
  -- The two sides project to the same path and the initial points are related by `g`.
  have hside : (fun s : I ↦ lift (s, 1)) = fun s : I ↦ g • lift (s, 0) := by
    refine hcov.eq_of_comp_eq (lift.continuous.comp (Continuous.prodMk_left 1))
      ((continuous_const_smul g).comp (lift.continuous.comp (Continuous.prodMk_left 0)))
      (funext fun s ↦ ?_) 0 ?_
    · simp only [Function.comp_apply, hq.map_smul, hproj, K,
        ContinuousMap.Homotopy.compContinuousMap_apply, AddCircle.ofUnitInterval_one,
        AddCircle.ofUnitInterval_zero]
    · simpa only [hbase, axisTraversal_apply, Icc.coe_one, Icc.coe_zero, one_mul, zero_mul,
        zero_add, Subgroup.smul_def] using
        geodesicLine_add_eq_smul_of_eq_conj_dilation h 0
  let f := lift.comp ((ContinuousMap.const I 1).prodMk (ContinuousMap.id I))
  have hf (t : I) : f t = lift (1, t) := by
    simp only [f, ContinuousMap.comp_apply, ContinuousMap.prod_eval, ContinuousMap.const_apply,
      ContinuousMap.id_apply]
  refine ⟨f, funext fun t ↦ ?_, ?_⟩
  · simpa only [Function.comp_apply, ContinuousMap.comp_apply, hf] using
      (hproj 1 t).trans (K.apply_one t)
  · simpa only [hf] using congr_fun hside 1

/-- Every loop freely homotopic to the projected axis has extended variation over one traversal
at least the translation length of the axis's deck element. -/
theorem ofReal_translationLength_le_eVariationOn_of_homotopic_projectedAxis
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹)
    {γ : C(AddCircle L, orbitRel.Quotient Γ ℍ)} (hγ : (projectedAxis h).Homotopic γ) :
    ENNReal.ofReal (translationLength ℍ (g : PSL(2, ℝ))) ≤
      eVariationOn (γ ∘ AddCircle.ofUnitInterval L) univ := by
  obtain ⟨f, hf, hend⟩ := exists_lift_of_projectedAxis_homotopic hγ
  calc
    ENNReal.ofReal (translationLength ℍ (g : PSL(2, ℝ))) ≤
        ENNReal.ofReal (dist ((g : PSL(2, ℝ)) • f 0) (f 0)) :=
      ENNReal.ofReal_le_ofReal (translationLength_le_dist_smul ℍ _ (f 0))
    _ = edist (f 0) (f 1) := by rw [edist_comm, edist_dist, hend, Subgroup.smul_def]
    _ ≤ _ := by
      rw [← hf]
      exact eVariationOn.edist_endpoints_le_comp_of_isometry_ball f.continuous
        (exists_isometry_ball_quotientMk (Γ := Γ))

end TauCeti.UpperHalfPlane
