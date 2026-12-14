/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.UpperHalfPlane.Isometry
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.ProjGenLinGroup
public import TauCeti.Topology.MetricSpace.IsometricSMul
public import TauCeti.Topology.MetricSpace.Orbit.Covering
public import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Complex.UpperHalfPlane.FixedPoints
import Mathlib.FieldTheory.IsRealClosed.Real
import Mathlib.Topology.Algebra.Group.DiscontinuousSubgroup
import Mathlib.Topology.Homotopy.Lifting
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic
import TauCeti.Analysis.Convex.Lipschitz
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.ProjGenLinGroup.SignDet
import TauCeti.Topology.Algebra.Group.DiscontinuousSubgroup
import TauCeti.Topology.Algebra.ProperAction.TorsionFree
import TauCeti.Topology.Covering.Quotient.Lift

/-!
# Lifting isometries of hyperbolic quotients

Every isometry between the metric orbit spaces of discrete torsion-free subgroups
of `PGL(2, ℝ)` lifts to a projective real isometry of the upper half-plane. The lift
conjugates the source subgroup onto the target, and any other lift differs by left
multiplication by an element of the target subgroup. Orientation-reversing classes
are included, and no compactness or smoothness hypothesis is required.

Discrete projective subgroups act properly discontinuously because their positive
determinant part has index at most two and pulls back to a discrete subgroup of
`PSL(2, ℝ)`. Torsion-freeness then makes the orbit projections covering maps.
Continuous lifts of an isometry and its inverse exist by simple connectedness.
Local preservation of distance, integrated along hyperbolic geodesics, makes these
lifts isometric. The projective isometry classification identifies the lift with
an element of `PGL(2, ℝ)`.

The covering and deck comparison follows the Apache 2.0 formalization
[shuxuezhuyi/lean-low-dimensional-topology](https://github.com/shuxuezhuyi/lean-low-dimensional-topology),
revision `87c21bb4fc1850e4008020b21dc35b8d2e913655`; the adapted steps are credited in
`TauCeti.Topology.Algebra.ProperAction.TorsionFree` and
`TauCeti.Topology.Covering.Quotient.Lift`.
-/

public section

noncomputable section

open Filter Set UpperHalfPlane
open scoped MatrixGroups NNReal Topology

namespace Subgroup

/-- A discrete subgroup of the full projective isometry group acts properly
discontinuously on the upper half-plane. -/
instance properlyDiscontinuousSMul_upperHalfPlane (Γ : Subgroup PGL(2, ℝ))
    [DiscreteTopology Γ] : ProperlyDiscontinuousSMul Γ ℍ := by
  let f := Matrix.ProjectiveSpecialLinearGroup.toPGL (n := Fin 2) (R := ℝ)
  have hd : DiscreteTopology (Γ.comap f) :=
    DiscreteTopology.preimage_of_continuous_injective (Γ : Set PGL(2, ℝ))
      Matrix.ProjectiveSpecialLinearGroup.continuous_toPGL
      Matrix.ProjectiveSpecialLinearGroup.toPGL_injective
  have hdisc : ProperlyDiscontinuousSMul (Γ.comap f) ℍ :=
    ((Γ.comap f).properlyDiscontinuousSMul_iff_discreteTopology).mpr hd
  have hmap : ProperlyDiscontinuousSMul ((Γ.comap f).map f) ℍ := by
    rw [Subgroup.properlyDiscontinuousSMul_iff] at hdisc ⊢
    intro U V hu hv
    refine ((hdisc hu hv).image f).subset ?_
    rintro _ ⟨⟨k, hk, rfl⟩, z, ⟨x, hx, he⟩, hz⟩
    exact ⟨k, ⟨hk, z, ⟨x, hx, (UpperHalfPlane.toPGL_smul k x).symm.trans he⟩, hz⟩, rfl⟩
  have : ProperlyDiscontinuousSMul ↥(f.range ⊓ Γ : Subgroup PGL(2, ℝ)) ℍ := by
    rw [← Subgroup.map_comap_eq]
    exact hmap
  have hindex : f.range.IsFiniteRelIndex Γ :=
    Matrix.ProjectiveSpecialLinearGroup.isFiniteRelIndex_range_toPGL Γ
  have : (f.range ⊓ Γ).IsFiniteRelIndex Γ :=
    Subgroup.IsFiniteRelIndex.inf hindex inferInstance
  exact ProperlyDiscontinuousSMul.ofFiniteRelIndex Γ (f.range ⊓ Γ)

end Subgroup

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
    filter_upwards [((F.continuous.comp hc.continuous).tendsto t).eventually
      (eventually_dist_mk_eq hq.isLocalHomeomorph.isLocallyInjective
        (F (geodesicLine g t)))] with s hs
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
  obtain ⟨F, ⟨hx, hf⟩, -⟩ := hq.existsUnique_continuousMap_lifts
    ⟨_, e.continuous.comp hp.continuous⟩ UpperHalfPlane.I y hy
  obtain ⟨L, ⟨hy', hl⟩, -⟩ := hp.existsUnique_continuousMap_lifts
    ⟨_, e.symm.continuous.comp hq.continuous⟩ y UpperHalfPlane.I
      (e.symm_apply_eq.mpr hy).symm
  have hF (z : ℍ) : ⟦F z⟧ = e ⟦z⟧ := congrFun hf z
  have hL (z : ℍ) : ⟦L z⟧ = e.symm ⟦z⟧ := congrFun hl z
  have hleft : (L ∘ F : ℍ → ℍ) = id := by
    apply hp.eq_of_comp_eq (L.continuous.comp F.continuous) continuous_id _ UpperHalfPlane.I
    · simp [hx, hy']
    · funext z
      exact (hL (F z)).trans (by rw [hF, e.symm_apply_apply]; rfl)
  refine ⟨F, Isometry.of_dist_eq fun z w ↦
    le_antisymm (dist_le_of_quotient_lift hq e F hF z w) ?_, hF⟩
  have aux (z : ℍ) : L (F z) = z := congrFun hleft z
  simpa only [aux] using dist_le_of_quotient_lift hp e.symm L hL (F z) (F w)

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
