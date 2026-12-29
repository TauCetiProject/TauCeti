/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry
public import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction.Discrete
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Quotient
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import TauCeti.AlgebraicTopology.UniversalCover.Classification.Pointed.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.Topology.Algebra.ConstMulAction.TorsionFree
import TauCeti.Topology.Covering.Quotient.Lift

/-!
# Lifting isometries of hyperbolic quotients

Every isometry between the metric orbit spaces of discrete torsion-free subgroups
of `PGL(2, ℝ)` lifts to a projective real isometry of the upper half-plane. The lift
conjugates the source subgroup onto the target, and any other lift differs by left
multiplication by an element of the target subgroup. A lift can be chosen to carry
a specified point to any representative of the image of its orbit.
Orientation-reversing classes are included, and no compactness or smoothness hypothesis
is required.

Discrete projective subgroups act properly discontinuously because their positive
determinant part has index at most two and pulls back to a discrete subgroup of
`PSL(2, ℝ)`. Torsion-freeness then makes the orbit projections covering maps.
The universal-cover comparison gives a homeomorphism lifting the quotient isometry.
Local preservation of distance, integrated along hyperbolic geodesics for this
homeomorphism and its inverse, makes the lift isometric. The projective isometry
classification identifies it with an element of `PGL(2, ℝ)`.

The covering and deck comparison follows the Apache 2.0 formalization
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision `87c21bb4fc1850e4008020b21dc35b8d2e913655`; the adapted steps are credited in
`TauCeti.Topology.Algebra.ConstMulAction.TorsionFree` and
`TauCeti.Topology.Covering.Quotient.Lift`.

The deck adjustment follows
`HyperbolicSurfaceModel.exists_originalAnticonformal_isometricLift_fixed` in
shuxuezhuyi's lean-low-dimensional-topology.
[Source](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LowDimensionalTopology/Geometry/Surfaces/Hyperbolic/OriginalAnticonformalFixedPointLift.lean#L28)
[Apache License 2.0](https://github.com/shuxuezhuyi/lean-low-dimensional-topology/blob/32410dd4a6d25ba4f63e21e4a71680a7dfb45d85/LICENSE)
-/

public section

noncomputable section

open Filter Set UpperHalfPlane
open scoped MatrixGroups NNReal Topology

namespace TauCeti.UpperHalfPlane

variable {G H : Type*} [Group G] [Group H]
  [MulAction G ℍ] [IsIsometricSMul G ℍ] [MulAction H ℍ] [IsIsometricSMul H ℍ]

open MulAction.orbitRel.Quotient

private theorem dist_le_of_quotient_lift
    (hq : IsCoveringMap (Quotient.mk (MulAction.orbitRel H ℍ)))
    (e : MulAction.orbitRel.Quotient G ℍ ≃ᵢ MulAction.orbitRel.Quotient H ℍ)
    (F : C(ℍ, ℍ)) (hF : ∀ z, ⟦F z⟧ = e ⟦z⟧) (x y : ℍ) :
    dist (F x) (F y) ≤ dist x y := by
  obtain ⟨g, hx, hy⟩ := exists_geodesicLine_zero_eq_and_dist_eq x y
  have hc := isometry_geodesicLine g
  have hl : LipschitzOnWith 1 (F ∘ geodesicLine g) univ := by
    refine (convex_univ : Convex ℝ (univ : Set ℝ)).lipschitzOnWith_of_locally_dist_le
      fun t _ ↦ ?_
    rw [nhdsWithin_univ]
    obtain ⟨U, hU, hi⟩ := isLocallyInjective_iff_nhds.mp
      hq.isLocalHomeomorph.isLocallyInjective (F (geodesicLine g t))
    filter_upwards [((F.continuous.comp hc.continuous).tendsto t).eventually
      (hi.eventually_dist_orbitRel_mk_eq hU)] with s hs
    simp only [Function.comp_apply, NNReal.coe_one, one_mul] at hs ⊢
    rw [← hs, hF, hF, e.dist_eq, ← hc.dist_eq s t]
    exact dist_mk_mk_le _ _
  simpa only [Function.comp_apply, hx, hy, NNReal.coe_one, one_mul, Real.dist_eq, zero_sub,
    abs_neg, abs_of_nonneg dist_nonneg] using
    hl.dist_le_mul 0 (mem_univ 0) (dist x y) (mem_univ (dist x y))

private theorem exists_isometry_quotient_lift
    (hp : IsCoveringMap (Quotient.mk (MulAction.orbitRel G ℍ)))
    (hq : IsCoveringMap (Quotient.mk (MulAction.orbitRel H ℍ)))
    (e : MulAction.orbitRel.Quotient G ℍ ≃ᵢ MulAction.orbitRel.Quotient H ℍ) :
    ∃ F : ℍ → ℍ, Isometry F ∧ ∀ z, ⟦F z⟧ = e ⟦z⟧ := by
  obtain ⟨y, hy⟩ := Quotient.exists_rep (e ⟦UpperHalfPlane.I⟧)
  obtain ⟨F, -, hf⟩ :=
    (hp.homeomorph_comp e.toHomeomorph).exists_homeomorph_comp_eq_of_simplyConnectedSpace
      hq (e₀ := UpperHalfPlane.I) rfl hy
  have hF (z : ℍ) : ⟦F z⟧ = e ⟦z⟧ := congrFun hf z
  have hL (z : ℍ) : ⟦F.symm z⟧ = e.symm ⟦z⟧ := by
    simpa only [F.apply_symm_apply, e.symm_apply_apply] using
      (congrArg e.symm (hF (F.symm z))).symm
  refine ⟨F, Isometry.of_dist_eq fun z w ↦
    le_antisymm (dist_le_of_quotient_lift hq e F.toContinuousMap hF z w) ?_, hF⟩
  simpa only [Homeomorph.coe_toContinuousMap, F.symm_apply_apply] using
    dist_le_of_quotient_lift hp e.symm F.symm.toContinuousMap hL (F z) (F w)

end TauCeti.UpperHalfPlane

/-- An isometry of hyperbolic quotient spaces lifts to a projective real isometry
conjugating the two groups. Every other lift differs by left multiplication by an
element of the target group. -/
theorem IsometryEquiv.exists_pgl_lift {Γ Δ : Subgroup PGL(2, ℝ)}
    [DiscreteTopology Γ] [DiscreteTopology Δ] [IsMulTorsionFree Γ] [IsMulTorsionFree Δ]
    (e : MulAction.orbitRel.Quotient Γ ℍ ≃ᵢ MulAction.orbitRel.Quotient Δ ℍ) :
    ∃ a : PGL(2, ℝ), (∀ z : ℍ, ⟦a • z⟧ = e ⟦z⟧) ∧
      Γ.map (MulAut.conj a).toMonoidHom = Δ ∧
      ∀ b : PGL(2, ℝ), (∀ z : ℍ, ⟦b • z⟧ = e ⟦z⟧) →
        ∃ d : Δ, b = (d : PGL(2, ℝ)) * a := by
  have := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Γ) (X := ℍ)
  have := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Δ) (X := ℍ)
  have hp := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Γ) (E := ℍ)).isCoveringMap
  have hq := (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
    (G := Δ) (E := ℍ)).isCoveringMap
  obtain ⟨F, hF, he⟩ := TauCeti.UpperHalfPlane.exists_isometry_quotient_lift hp hq e
  obtain ⟨a, ha⟩ := hF.exists_pgl_smul_eq
  have h (z : ℍ) : ⟦a • z⟧ = e ⟦z⟧ := by rw [ha, he]
  refine ⟨a, h, ?_, ?_⟩
  · ext b
    rw [Subgroup.mem_map_equiv, Γ.mem_iff_quotient_smul_eq hp,
      Δ.mem_iff_quotient_smul_eq hq]
    constructor
    · intro hb z
      have ht := congrArg e (hb (a⁻¹ • z))
      rw [← h, ← h] at ht
      simpa only [MulAut.conj_symm_apply, mul_smul, smul_inv_smul] using ht
    · intro hb z
      apply e.injective
      rw [← h, ← h]
      simpa only [MulAut.conj_symm_apply, mul_smul, smul_inv_smul] using hb (a • z)
  · intro b hb
    have hd : b * a⁻¹ ∈ Δ := by
      rw [Δ.mem_iff_quotient_smul_eq hq]
      intro z
      rw [mul_smul, hb, ← h, smul_inv_smul]
    exact ⟨⟨_, hd⟩, (inv_mul_cancel_right b a).symm⟩

/-- If a hyperbolic quotient isometry sends the orbit of `x` to the orbit of `y`,
it has a projective lift sending `x` to `y`. -/
theorem IsometryEquiv.exists_pgl_lift_smul_eq {Γ Δ : Subgroup PGL(2, ℝ)}
    [DiscreteTopology Γ] [DiscreteTopology Δ] [IsMulTorsionFree Γ] [IsMulTorsionFree Δ]
    (e : MulAction.orbitRel.Quotient Γ ℍ ≃ᵢ MulAction.orbitRel.Quotient Δ ℍ)
    {x y : ℍ} (hxy : e ⟦x⟧ = ⟦y⟧) :
    ∃ b : PGL(2, ℝ), (∀ z : ℍ, ⟦b • z⟧ = e ⟦z⟧) ∧ b • x = y := by
  have := ProperlyDiscontinuousSMul.isCancelSMul_of_isMulTorsionFree (G := Δ) (X := ℍ)
  have hq := isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := Δ) (E := ℍ)
  obtain ⟨a, ha, _, _⟩ := e.exists_pgl_lift
  obtain ⟨d, hd⟩ := hq.apply_eq_iff_mem_orbit.mp ((ha x).trans hxy).symm
  refine ⟨(d : PGL(2, ℝ)) * a, ?_, ?_⟩
  · intro z
    rw [mul_smul, ← Subgroup.smul_def, hq.map_smul d, ha]
  · simpa only [mul_smul, Subgroup.smul_def] using hd
