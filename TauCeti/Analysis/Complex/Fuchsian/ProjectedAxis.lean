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
import TauCeti.Analysis.Complex.Fuchsian.Quotient.LocalIsometry
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Length
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.EMetricSpace.BoundedVariation
import TauCeti.Topology.EMetricSpace.BoundedVariation.LocalIsometry

/-!
# Projected hyperbolic axes in Fuchsian quotients

A hyperbolic element of a discrete torsion-free subgroup of `PSL(2, ℝ)` translates its oriented
unit-speed axis by its positive translation length. The axis projects to a loop of that length
in the orbit-metric quotient. Its periodic real parametrization is locally isometric at every
parameter, including the endpoints of a period.

Length is the extended variation of a loop traversed once on the unit interval. Lifting a free
homotopy transports the deck relation at the ends of the axis segment to the ends of the
competing lift. Subdividing this lift into intervals in isometry neighborhoods bounds its
endpoint distance by the length of the competing loop. For two projected axes, the transported
deck relation gives conjugate deck elements. The common translation length gives the period, and
their oriented lifts then agree up to a shift.

## Main declarations

* `projectedAxis` is the closed unit-speed local geodesic.
* `exists_isometry_projectedAxis_restrict_ball` gives the local isometry at every real parameter.
* `eVariationOn_projectedAxis_comp_ofUnitInterval` computes the length of one traversal.
* `ofReal_translationLength_le_eVariationOn_of_homotopic_projectedAxis` gives a lower bound on the
  length of every freely homotopic loop.
* `projectedAxis_period_eq_and_exists_shift_of_homotopic` gives uniqueness of the traversal period
  and of the projected parametrization up to a shift.

## References

For the classical uniqueness of the geodesic representative of an essential simple closed curve,
see Benson Farb and Dan Margalit, *A Primer on Mapping Class Groups*, §1.2. The formal theorem
here compares the full traversal periods and parametrizations of two given projected axes,
including iterates.
[Curves, Surfaces, and Hyperbolic Geometry](https://academic.oup.com/princeton-scholarship-online/book/41605/chapter-abstract/353391159).

The analogous covering and length arguments in lean-low-dimensional-topology are distributed
under [Apache 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE).

* Covering descent of the geodesic.
  [OriginalClosedGeodesicExistence.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalClosedGeodesicExistence.lean)
* Comparison of the closed geodesic length with translation length.
  [OriginalClosedGeodesicLength.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalClosedGeodesicLength.lean#L267)
* Covering transport of the deck element in a free homotopy between axis traversals.
  [FreeHomotopyGeodesicUniqueness.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/FreeHomotopyGeodesicUniqueness.lean#L40-L90).
  That reference credits the homotopy-lifting API to Wu Xiaobin's
  [Li-Zhong-QC-formalization](https://github.com/xiaodaonaoyangyang-prog/Li-Zhong-QC-formalization/tree/1c0d5473c020b66ed5106331a38a61536760b9b2)
  (Apache 2.0).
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
  have hmul := eq_mul_inv_iff_mul_eq.mp h
  calc
    (⟦geodesicLine p (t + L)⟧ : orbitRel.Quotient Γ ℍ) = ⟦g • geodesicLine p t⟧ := by
      rw [Subgroup.smul_def, smul_geodesicLine, hmul, geodesicLine_mul_dilation, add_comm t L]
    _ = ⟦geodesicLine p t⟧ := orbitRel.Quotient.quotient_smul_eq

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

private theorem axisTraversal_one_eq_smul_zero
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) :
    axisTraversal p L 1 = g • axisTraversal p L 0 := by
  have hmul := eq_mul_inv_iff_mul_eq.mp h
  simp only [axisTraversal_apply, Icc.coe_one, Icc.coe_zero, one_mul, zero_mul,
    Subgroup.smul_def, smul_geodesicLine, hmul, geodesicLine_mul_dilation, add_zero]

variable [DiscreteTopology Γ] [IsMulTorsionFree Γ]

/-- In the real parametrization of the circle, the projected axis is isometric on a
neighborhood of every parameter, including the endpoints of the period. -/
theorem exists_isometry_projectedAxis_restrict_ball
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) (t : ℝ) :
    ∃ r > 0, Isometry (fun s : ball t r ↦ projectedAxis h ((s : ℝ) : AddCircle L)) := by
  obtain ⟨r, hr, hq⟩ := Fuchsian.exists_isometry_domRestrict_ball_quotientMk (Γ := Γ)
    (geodesicLine p t)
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
        (axisTraversal p L).continuous
        (Fuchsian.exists_isometry_domRestrict_ball_quotientMk (Γ := Γ))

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
    · simpa only [hbase] using axisTraversal_one_eq_smul_zero h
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
        (Fuchsian.exists_isometry_domRestrict_ball_quotientMk (Γ := Γ))

/-- A free homotopy of projected axis traversals conjugates their deck elements in `Γ`. -/
private theorem exists_conj_of_projectedAxis_homotopic
    {g' : Γ} {p' : PSL(2, ℝ)} {U : ℝ}
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹)
    (h' : (g' : PSL(2, ℝ)) = p' * ↑(dilation U) * p'⁻¹)
    (hL : L ≠ 0) (hU : U ≠ 0)
    (hhom : (projectedAxis h).Homotopic ((projectedAxis h').comp
      (AddCircle.homeomorphAddCircle L U hL hU).toContinuousMap)) :
    ∃ a : Γ, g = a * g' * a⁻¹ := by
  obtain ⟨f, hf, hend⟩ := exists_lift_of_projectedAxis_homotopic hhom
  have hproject (t : I) :
      (⟦f t⟧ : orbitRel.Quotient Γ ℍ) = ⟦axisTraversal p' U t⟧ := by
    simpa only [Function.comp_apply, ContinuousMap.comp_apply, Homeomorph.coe_toContinuousMap,
      AddCircle.ofUnitInterval_apply, AddCircle.homeomorphAddCircle_apply_mk, projectedAxis_apply,
      axisTraversal_apply, mul_assoc, mul_inv_cancel_left₀ hL] using congr_fun hf t
  let : IsCancelSMul Γ ℍ := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have hcover := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ) (E := ℍ)
  -- Align the lifts at the initial point and use the ending points to compare the deck elements.
  obtain ⟨a, ha⟩ := mem_orbit_iff.mp (hcover.apply_eq_iff_mem_orbit.mp (hproject 0))
  have hlift : (f : I → ℍ) = fun t ↦ a • axisTraversal p' U t :=
    hcover.isCoveringMap.eq_of_comp_eq f.continuous
      ((continuous_const_smul a).comp (axisTraversal p' U).continuous)
      (funext fun t ↦ (hproject t).trans (hcover.map_smul a).symm) 0 ha.symm
  have hmul : g * a = a * g' := by
    apply IsCancelSMul.right_cancel _ _ (axisTraversal p' U 0)
    calc
      (g * a) • axisTraversal p' U 0 = g • f 0 := by rw [mul_smul, ha]
      _ = f 1 := hend.symm
      _ = (a * g') • axisTraversal p' U 0 := by
        rw [congr_fun hlift 1, axisTraversal_one_eq_smul_zero h', mul_smul]
  exact ⟨a, eq_mul_inv_iff_mul_eq.mpr hmul⟩

/-- Two frames conjugating the same nontrivial dilation to the same element differ by a
dilation on the right. -/
private theorem exists_eq_mul_dilation_of_conj_dilation_eq {p q : PSL(2, ℝ)} {L : ℝ}
    (hL : L ≠ 0) (h : p * ↑(dilation L) * p⁻¹ = q * ↑(dilation L) * q⁻¹) :
    ∃ s : ℝ, p = q * ↑(dilation s) := by
  have hframe : (q⁻¹ * p) * ↑(dilation L) * (q⁻¹ * p)⁻¹ = (dilation L : PSL(2, ℝ)) := calc
    _ = q⁻¹ * (p * ↑(dilation L) * p⁻¹) * q := by group
    _ = q⁻¹ * (q * ↑(dilation L) * q⁻¹) * q := by rw [h]
    _ = _ := by group
  rcases exists_eq_dilation_or_antidiag_of_conj_dilation hL (Or.inl hframe) with
    ⟨s, hs⟩ | ⟨X, hX, h₀₀, h₁₁⟩
  · exact ⟨s, inv_mul_eq_iff_eq_mul.mp hs⟩
  · -- An antidiagonal change of frame reverses the dilation.
    have hd : (dilation L : PSL(2, ℝ)) = ↑(dilation (-L)) := calc
      _ = (q⁻¹ * p) * ↑(dilation L) * (q⁻¹ * p)⁻¹ := hframe.symm
      _ = ↑(X * dilation L * X⁻¹) := by
        rw [← hX, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
      _ = _ := by rw [conj_dilation_eq_dilation_neg L h₀₀ h₁₁]
    have hline : geodesicLine 1 L = geodesicLine 1 (-L) := by
      simpa only [UpperHalfPlane.pslMk_smul, ← geodesicLine_one_eq_dilation_smul_I] using
        congrArg (fun k : PSL(2, ℝ) ↦ k • UpperHalfPlane.I) hd
    exact (hL (CharZero.eq_neg_self_iff.mp (geodesicLine_injective 1 hline))).elim

/-- Freely homotopic projected oriented axes have the same positive traversal period and
their unit-speed parametrizations agree up to a shift of the real parameter. The homotopy
compares the two circles by the linear rescaling of their periods. -/
theorem projectedAxis_period_eq_and_exists_shift_of_homotopic
    {g' : Γ} {p' : PSL(2, ℝ)} {U : ℝ}
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹)
    (h' : (g' : PSL(2, ℝ)) = p' * ↑(dilation U) * p'⁻¹)
    (hL : 0 < L) (hU : 0 < U)
    (hhom : (projectedAxis h).Homotopic ((projectedAxis h').comp
      (AddCircle.homeomorphAddCircle L U hL.ne' hU.ne').toContinuousMap)) :
    L = U ∧ ∃ s : ℝ, ∀ t : ℝ,
      projectedAxis h (t : AddCircle L) = projectedAxis h' ((t + s : ℝ) : AddCircle U) := by
  obtain ⟨a, hconj⟩ := exists_conj_of_projectedAxis_homotopic h h' hL.ne' hU.ne' hhom
  have hLU : L = U := calc
    L = translationLength ℍ (g : PSL(2, ℝ)) := by
      rw [h, translationLength_conj, translationLength_dilation, abs_of_pos hL]
    _ = translationLength ℍ (g' : PSL(2, ℝ)) := by
      rw [hconj, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, translationLength_conj]
    _ = U := by rw [h', translationLength_conj, translationLength_dilation, abs_of_pos hU]
  refine ⟨hLU, ?_⟩
  subst U
  let q : PSL(2, ℝ) := (a : PSL(2, ℝ)) * p'
  have hq : (g : PSL(2, ℝ)) = q * ↑(dilation L) * q⁻¹ := calc
    (g : PSL(2, ℝ)) = (a : PSL(2, ℝ)) * (g' : PSL(2, ℝ)) * (a : PSL(2, ℝ))⁻¹ := by
      rw [hconj, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
    _ = _ := by
      rw [h']
      dsimp only [q]
      group
  obtain ⟨s, hp⟩ := exists_eq_mul_dilation_of_conj_dilation_eq hL.ne' (h.symm.trans hq)
  refine ⟨s, fun t ↦ ?_⟩
  rw [projectedAxis_apply, projectedAxis_apply, hp, geodesicLine_mul_dilation, add_comm s t]
  simpa only [q, Subgroup.smul_def, smul_geodesicLine] using
    (orbitRel.Quotient.quotient_smul_eq (g := a) (a := geodesicLine p' (t + s)))

end TauCeti.UpperHalfPlane
