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

import Mathlib.Tactic.TypeStar
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.Fuchsian.ProperAction
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Length
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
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

* `exists_eq_conj_dilation_translationLength_of_two_lt_abs_trace`: a frame in which a
  hyperbolic element translates along the axis in the direction of increasing parameter.
* `projectedAxis`, `projectedAxis_locally_isometric`: the closed unit-speed local geodesic.
* `projectedAxis_length`, `projectedAxis_minimal`: its length and free-homotopy minimum.

## References

The analogous covering and length arguments in lean-low-dimensional-topology are distributed
under Apache 2.0.

* Covering descent of the geodesic.
  [OriginalClosedGeodesicExistence.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalClosedGeodesicExistence.lean)
* Comparison of the closed geodesic length with translation length.
  [OriginalClosedGeodesicLength.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalClosedGeodesicLength.lean#L267)
* Endpoint-distance bound for a covering lift.
  [RectifiableLiftBounds.lean](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/RectifiableLiftBounds.lean#L67)
-/

public section

open Matrix.ProjectiveSpecialLinearGroup Matrix.SpecialLinearGroup
open Metric MulAction Set Topology UpperHalfPlane
open scoped ENNReal MatrixGroups unitInterval

namespace TauCeti.UpperHalfPlane

/-- A hyperbolic matrix has a projective frame in which it dilates by a positive shift
equal to its translation length. -/
theorem exists_eq_conj_dilation_translationLength_of_two_lt_abs_trace {A : SL(2, ℝ)}
    (hA : 2 < |(A : Matrix (Fin 2) (Fin 2) ℝ).trace|) :
    ∃ p : PSL(2, ℝ), 0 < translationLength ℍ (A : PSL(2, ℝ)) ∧
      (A : PSL(2, ℝ)) = p * ↑(dilation (translationLength ℍ (A : PSL(2, ℝ)))) * p⁻¹ := by
  obtain ⟨p, s, hs, h⟩ := exists_eq_conj_dilation_of_two_lt_abs_trace hA
  have hlength : translationLength ℍ (A : PSL(2, ℝ)) = |s| := by
    rw [h, translationLength_conj, translationLength_dilation]
  rw [hlength]
  rcases lt_or_gt_of_ne hs with hneg | hpos
  · refine ⟨p * pslS, abs_pos.mpr hs, ?_⟩
    rw [abs_of_neg hneg, mul_inv_rev, pslS_inv, ← pslS_mul_dilation_mul_pslS, h]
    simp only [mul_assoc]
    simp only [← mul_assoc pslS pslS, pslS_mul_self, one_mul]
  · exact ⟨p, abs_pos.mpr hs, by simpa only [abs_of_pos hpos] using h⟩

/-- In a frame that expresses an element as a conjugate dilation, its action on the
parametrized axis adds the dilation shift. -/
theorem geodesicLine_add_eq_smul_of_eq_conj_dilation {g p : PSL(2, ℝ)} {L : ℝ}
    (h : g = p * ↑(dilation L) * p⁻¹) (t : ℝ) :
    geodesicLine p (t + L) = g • geodesicLine p t := by
  have hmul : g * p = p * ↑(dilation L) := by
    rw [h, mul_assoc, inv_mul_cancel, mul_one]
  rw [smul_geodesicLine, hmul, geodesicLine_mul_dilation, add_comm]

variable {Γ : Subgroup PSL(2, ℝ)} {g : Γ} {p : PSL(2, ℝ)} {L : ℝ}

private theorem projectedAxis_periodic (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) :
    Function.Periodic (fun t : ℝ ↦ (⟦geodesicLine p t⟧ : orbitRel.Quotient Γ ℍ)) L := by
  intro t
  change (⟦geodesicLine p (t + L)⟧ : orbitRel.Quotient Γ ℍ) = ⟦geodesicLine p t⟧
  rw [geodesicLine_add_eq_smul_of_eq_conj_dilation h]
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

variable [DiscreteTopology Γ] [IsMulTorsionFree Γ]

private theorem isCoveringMap_quotientMk :
    IsCoveringMap (Quotient.mk (orbitRel Γ ℍ)) := by
  let : IsCancelSMul Γ ℍ := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Γ)).isCoveringMap

private theorem exists_isometry_restrict_quotientMk (x : ℍ) :
    ∃ r > 0, Isometry ((ball x r).domRestrict (Quotient.mk (orbitRel Γ ℍ))) := by
  obtain ⟨U, hU, hUinj⟩ := isLocallyInjective_iff_nhds.mp
    (isCoveringMap_quotientMk (Γ := Γ)).isLocalHomeomorph.isLocallyInjective x
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  have hsep (a : Γ) (ha : dist x (a • x) < 4 * (r / 4)) : a ∈ stabilizer Γ x := by
    have hax : a • x ∈ ball x r := by
      rw [mem_ball, dist_comm]
      linarith
    exact mem_stabilizer_iff.mpr <|
      hUinj (hsub hax) (hsub (mem_ball_self hr)) orbitRel.Quotient.quotient_smul_eq
  -- The stabilizer is trivial, so taking its quotient preserves the metric of this ball.
  let : IsCancelSMul Γ ℍ := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree
  have hstab (a : stabilizer Γ x) : a = 1 := by
    apply Subtype.ext
    exact Subgroup.mem_bot.mp (by simpa only [IsCancelSMul.stabilizer_eq_bot] using a.property)
  let mk (y : ball x (r / 4)) : orbitRel.Quotient (stabilizer Γ x)
      (stabilizerBall Γ x (r / 4)) :=
    ⟦⟨y, (mem_stabilizerBall Γ x (r / 4)).mpr (mem_ball.mp y.property)⟩⟧
  have hmk : Isometry mk := by
    refine Isometry.of_dist_eq fun y z ↦ ?_
    simp only [mk, orbitRel.Quotient.dist_mk_mk, hstab, one_smul, ciInf_const, Subtype.dist_eq]
  refine ⟨r / 4, by positivity, Isometry.of_dist_eq fun y z ↦ ?_⟩
  simpa only [Function.comp_apply, mk, stabilizerBallQuotientMap_mk, Set.domRestrict_apply] using
    (isometry_subtypeVal.comp ((isometry_stabilizerBallQuotientMap hsep).comp hmk)).dist_eq y z

/-- In the real parametrization of the circle, the projected axis is isometric on a
neighborhood of every parameter, including the endpoints of the period. -/
theorem projectedAxis_locally_isometric
    (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) (t : ℝ) :
    ∃ r > 0, Isometry (fun s : ball t r ↦ projectedAxis h ((s : ℝ) : AddCircle L)) := by
  obtain ⟨r, hr, hq⟩ := exists_isometry_restrict_quotientMk (Γ := Γ) (geodesicLine p t)
  refine ⟨r, hr, Isometry.of_dist_eq fun u v ↦ ?_⟩
  have hmem (s : ball t r) : geodesicLine p (s : ℝ) ∈ ball (geodesicLine p t) r := by
    rw [mem_ball, (isometry_geodesicLine p).dist_eq]
    exact mem_ball.mp s.property
  simp only [projectedAxis_apply]
  exact (hq.dist_eq ⟨_, hmem u⟩ ⟨_, hmem v⟩).trans ((isometry_geodesicLine p).dist_eq _ _)

private theorem edist_le_eVariationOn_comp
    {X Y : Type*} [PseudoMetricSpace X] [PseudoEMetricSpace Y]
    {q : X → Y} (hq : ∀ x : X, ∃ r > 0, Isometry ((ball x r).domRestrict q))
    {f : I → X} (hf : Continuous f) :
    edist (f 0) (f 1) ≤ eVariationOn (q ∘ f) univ := by
  choose r hr hiso using hq
  obtain ⟨partition, hzero, hmono, ⟨n, hone⟩, hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (fun x : X ↦ (isOpen_ball (x := x) (ε := r x)).preimage hf)
      (fun t _ ↦ mem_iUnion.mpr ⟨f t, mem_ball_self (hr _)⟩)
  calc
    edist (f 0) (f 1) ≤
        ∑ i ∈ Finset.range n, edist (f (partition (i + 1))) (f (partition i)) := by
      simpa only [Function.comp_apply, hzero, hone n le_rfl, edist_comm] using
        edist_le_range_sum_edist (f ∘ partition) n
    _ = ∑ i ∈ Finset.range n,
        edist ((q ∘ f) (partition (i + 1))) ((q ∘ f) (partition i)) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      obtain ⟨x, hx⟩ := hsub i
      have hi : f (partition i) ∈ ball x (r x) := hx ⟨le_rfl, hmono (Nat.le_succ i)⟩
      have hj : f (partition (i + 1)) ∈ ball x (r x) := hx ⟨hmono (Nat.le_succ i), le_rfl⟩
      exact (hiso x ⟨_, hj⟩ ⟨_, hi⟩).symm
    _ ≤ eVariationOn (q ∘ f) univ := eVariationOn.sum_le hmono fun _ ↦ mem_univ _

/-- The length of the projected axis over one traversal equals the translation length of its
deck element. At zero shift the unit-interval traversal is constant. -/
theorem projectedAxis_length (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹) :
    eVariationOn (projectedAxis h ∘ AddCircle.ofUnitInterval L) univ =
      ENNReal.ofReal (translationLength ℍ (g : PSL(2, ℝ))) := by
  have hlength : translationLength ℍ (g : PSL(2, ℝ)) = |L| := by
    rw [h, translationLength_conj, translationLength_dilation]
  rw [hlength]
  simp only [Function.comp_def, AddCircle.ofUnitInterval_apply, projectedAxis_apply]
  let q := Quotient.mk (orbitRel Γ ℍ)
  let parameter : I → ℝ := fun t ↦ (t : ℝ) * L
  change eVariationOn ((q ∘ geodesicLine p) ∘ parameter) univ = ENNReal.ofReal |L|
  refine le_antisymm ?_ ?_
  · have hlip : LipschitzWith ‖L‖₊ (fun s : ℝ ↦ q (geodesicLine p (s * L))) := by
      refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
      refine (orbitRel.Quotient.dist_mk_mk_le (G := Γ) _ _).trans_eq ?_
      rw [(isometry_geodesicLine p).dist_eq, dist_mul_right₀, coe_nnNorm, mul_comm]
    have hmono : Monotone (Subtype.val : I → ℝ) := fun _ _ hst ↦ hst
    have hvariation : eVariationOn (Subtype.val : I → ℝ) univ = 1 := by
      simpa only [univ_inter, ← unitInterval.univ_eq_Icc, Icc.coe_zero, Icc.coe_one, sub_zero,
        ENNReal.ofReal_one] using
        (hmono.monotoneOn (s := univ)).eVariationOn_eq (mem_univ (0 : I)) (mem_univ (1 : I))
    change eVariationOn ((fun s : ℝ ↦ q (geodesicLine p (s * L))) ∘
      (Subtype.val : I → ℝ)) univ ≤ ENNReal.ofReal |L|
    simpa only [hvariation, mul_one, ← ENNReal.ofReal_coe_nnreal, coe_nnNorm, Real.norm_eq_abs]
      using hlip.lipschitzOnWith.comp_eVariationOn_le (mapsTo_univ (Subtype.val : I → ℝ) univ)
  · have hcont : Continuous (geodesicLine p ∘ parameter) :=
      (isometry_geodesicLine p).continuous.comp (continuous_subtypeVal.mul continuous_const)
    calc
      ENNReal.ofReal |L| = edist (geodesicLine p 0) (geodesicLine p L) := by
        rw [edist_comm, edist_dist, dist_geodesicLine, sub_zero]
      _ ≤ _ := by
        rw [Function.comp_assoc]
        simpa only [Function.comp_apply, parameter, Icc.coe_zero, Icc.coe_one, zero_mul,
          one_mul] using
          edist_le_eVariationOn_comp (exists_isometry_restrict_quotientMk (Γ := Γ)) hcont

private theorem exists_lift_of_projectedAxis_homotopic
    {h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹}
    {γ : C(AddCircle L, orbitRel.Quotient Γ ℍ)}
    (hγ : (projectedAxis h).Homotopic γ) :
    ∃ f : C(I, ℍ), (Quotient.mk (orbitRel Γ ℍ) ∘ f) = γ ∘ AddCircle.ofUnitInterval L ∧
      f 1 = g • f 0 := by
  obtain ⟨H⟩ := hγ
  let q := Quotient.mk (orbitRel Γ ℍ)
  let K := H.compContinuousMap (AddCircle.ofUnitInterval L)
  let axis : C(I, ℍ) := ⟨fun t ↦ geodesicLine p ((t : ℝ) * L),
    (isometry_geodesicLine p).continuous.comp (continuous_subtypeVal.mul continuous_const)⟩
  have hzero (t : I) : K (0, t) = q (axis t) := by
    rw [K.apply_zero, ContinuousMap.comp_apply, AddCircle.ofUnitInterval_apply, projectedAxis_apply]
    rfl
  have hcov := isCoveringMap_quotientMk (Γ := Γ)
  let lift := hcov.liftHomotopy K.toContinuousMap axis hzero
  have hproj (s t : I) : q (lift (s, t)) = K (s, t) :=
    congr_fun (hcov.liftHomotopy_lifts _ _ _) (s, t)
  have hbase (t : I) : lift (0, t) = axis t := hcov.liftHomotopy_zero _ _ _ t
  -- The two sides project to the same path and the initial points are related by `g`.
  have hside : (fun s : I ↦ lift (s, 1)) = fun s : I ↦ g • lift (s, 0) := by
    refine hcov.eq_of_comp_eq (lift.continuous.comp (Continuous.prodMk_left 1))
      ((continuous_const_smul g).comp (lift.continuous.comp (Continuous.prodMk_left 0)))
      (funext fun s ↦ ?_) 0 ?_
    · change q (lift (s, 1)) = q (g • lift (s, 0))
      have hsmul : q (g • lift (s, 0)) = q (lift (s, 0)) :=
        orbitRel.Quotient.quotient_smul_eq
      rw [hsmul, hproj, hproj]
      change H (s, AddCircle.ofUnitInterval L 1) = H (s, AddCircle.ofUnitInterval L 0)
      rw [AddCircle.ofUnitInterval_one, AddCircle.ofUnitInterval_zero]
    · rw [hbase, hbase]
      change geodesicLine p (((1 : I) : ℝ) * L) = g • geodesicLine p (((0 : I) : ℝ) * L)
      simpa only [Icc.coe_one, Icc.coe_zero, one_mul, zero_mul, zero_add, Subgroup.smul_def] using
        geodesicLine_add_eq_smul_of_eq_conj_dilation h 0
  exact ⟨lift.comp ((ContinuousMap.const I 1).prodMk (ContinuousMap.id I)),
    funext fun t ↦ (hproj 1 t).trans (K.apply_one t), congr_fun hside 1⟩

/-- The projected axis minimizes length in its free homotopy class when traversed over the
dilation shift. Competitors may have infinite extended variation. -/
theorem projectedAxis_minimal (h : (g : PSL(2, ℝ)) = p * ↑(dilation L) * p⁻¹)
    {γ : C(AddCircle L, orbitRel.Quotient Γ ℍ)} (hγ : (projectedAxis h).Homotopic γ) :
    eVariationOn (projectedAxis h ∘ AddCircle.ofUnitInterval L) univ ≤
      eVariationOn (γ ∘ AddCircle.ofUnitInterval L) univ := by
  obtain ⟨f, hf, hend⟩ := exists_lift_of_projectedAxis_homotopic hγ
  rw [projectedAxis_length h]
  calc
    ENNReal.ofReal (translationLength ℍ (g : PSL(2, ℝ))) ≤
        ENNReal.ofReal (dist ((g : PSL(2, ℝ)) • f 0) (f 0)) :=
      ENNReal.ofReal_le_ofReal (translationLength_le_dist_smul ℍ _ (f 0))
    _ = edist (f 0) (f 1) := by rw [edist_comm, edist_dist, hend, Subgroup.smul_def]
    _ ≤ _ := by
      rw [← hf]
      exact edist_le_eVariationOn_comp (exists_isometry_restrict_quotientMk (Γ := Γ)) f.continuous

end TauCeti.UpperHalfPlane
