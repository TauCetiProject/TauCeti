/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct
public import TauCeti.Geometry.Manifold.FiberBundle.Principal.Quotient

import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# The principal bundle of a homogeneous space

For a closed subgroup `K` of a finite-dimensional real Lie group `G`, the projection
`G → G ⧸ K` is a smooth principal `K`-bundle. The fibres are the orbits of the free proper
action `k • g = g k⁻¹`, using `ProperSMul.orbitRelFiberBundle`.

* `Subgroup.orbitRelQuotientRightTranslationDiffeomorph` identifies the base with `G ⧸ K`
  with its canonical charts `Subgroup.quotientChartedSpaceOfIsClosed`.
* `Subgroup.principalBundle_rightTranslationFiber` and
  `Subgroup.contMDiffFiberBundle_rightTranslationFiber` give the principal and smooth bundle
  structures for `Subgroup.rightTranslationFiberBundle`.
* `Subgroup.rightTranslationFiberDiffeomorph` identifies the total space with `G` over the
  coset projection, carrying the principal action to right multiplication.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer, 2013, Theorem 21.17
  (the smooth structure on the homogeneous space).
-/

public section

noncomputable section

open Bundle Function Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {K : Subgroup G}

local notation "IK" => 𝓘(ℝ, LieSubalgebra.toSubmodule (Lie.lieSubalgebraOfSubgroup (I := I) K))
local notation "IQ" => 𝓘(ℝ, K.QuotientModelSpace I)
local notation "Q" => MulAction.orbitRel.Quotient K K.RightTranslation
local notation "F" => orbitRelFiber K K.RightTranslation

/-- Right-translation orbits are the cosets of `K`. -/
def rightTranslationQuotientHomeomorph : Q ≃ₜ G ⧸ K :=
  let e : K.RightTranslation ≃ₜ G :=
    ⟨K.toRightTranslation.symm, RightTranslation.continuous_toRightTranslation_symm,
      RightTranslation.continuous_toRightTranslation⟩
  Homeomorph.Quotient.congr e fun x y ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨k, rfl⟩ := MulAction.mem_orbit_iff.1 (MulAction.orbitRel_apply.1 h)
      have he (z : K.RightTranslation) : e z = K.toRightTranslation.symm z := rfl
      apply QuotientGroup.leftRel_apply.2
      simpa only [he, RightTranslation.toRightTranslation_symm_smul, mul_inv_rev, inv_inv,
        mul_assoc, inv_mul_cancel, mul_one] using k.property
    · have hxy : (K.toRightTranslation.symm x)⁻¹ * K.toRightTranslation.symm y ∈ K :=
        QuotientGroup.leftRel_apply.1 h
      refine MulAction.orbitRel_apply.2 (MulAction.mem_orbit_iff.2 ⟨⟨_, hxy⟩, ?_⟩)
      apply K.toRightTranslation.symm.injective
      rw [RightTranslation.toRightTranslation_symm_smul, coe_mk, mul_inv_rev, inv_inv,
        mul_inv_cancel_left]

/-- The homeomorphism sends an orbit representative to its coset. -/
@[simp]
theorem rightTranslationQuotientHomeomorph_apply_mk (x : K.RightTranslation) :
    rightTranslationQuotientHomeomorph (Quotient.mk _ x) = (K.toRightTranslation.symm x : G ⧸ K) :=
  (rfl)

variable (hK : IsClosed (K : Set G))

local notation "cosetCharts" => quotientChartedSpaceOfIsClosed I hK
local notation "subgroupData" => Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK

private abbrev withClosedSubgroup {α : Sort*}
    (f : [T2Space G] → [IsTopologicalGroup G] → [IsClosed (K : Set G)] →
      letI := (subgroupData).chartedSpace
      [LieGroup IK ∞ K] → [ContMDiffSMul IK I ∞ K G] → α) : α :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  letI : IsClosed (K : Set G) := hK
  @f _ _ hK (subgroupData).lieGroup ((subgroupData).contMDiffSMul (I'' := I) (M := G))

/-- The orbit manifold charts for right translation by a closed subgroup. -/
@[instance_reducible]
def rightTranslationQuotientChartedSpace : ChartedSpace (K.QuotientModelSpace I) Q :=
  withClosedSubgroup I hK (by
    intros
    letI := (subgroupData).chartedSpace
    exact ProperSMul.orbitRelQuotientChartedSpace IK K I K.RightTranslation)

local notation "orbitCharts" => rightTranslationQuotientChartedSpace I hK

/-- The orbit quotient for right translation is diffeomorphic to `G ⧸ K` with its canonical
charts `Subgroup.quotientChartedSpaceOfIsClosed`, by sending the orbit of `g` to its coset. -/
def orbitRelQuotientRightTranslationDiffeomorph :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitCharts
    letI := cosetCharts
    Q ≃ₘ^∞⟮IQ, IQ⟯ G ⧸ K := withClosedSubgroup I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := cosetCharts
  let e : Q ≃ₜ G ⧸ K := rightTranslationQuotientHomeomorph
  let p := Quotient.mk (MulAction.orbitRel K K.RightTranslation)
  let q : G → G ⧸ K := QuotientGroup.mk
  have hp : IsSubmersion I IQ ∞ p := ProperSMul.isSubmersion_quotientMk (I := IK)
  have hq : IsSubmersion I IQ ∞ q := isSubmersion_quotientMk hK
  have he (x : K.RightTranslation) : e (p x) = q (K.toRightTranslation.symm x) :=
    rightTranslationQuotientHomeomorph_apply_mk x
  refine ⟨e.toEquiv, (hp.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 ?_,
    (hq.contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 ?_⟩
  · have hc : e.toEquiv ∘ p = q ∘ K.toRightTranslation.symm := funext he
    rw [hc]
    exact hq.contMDiff.comp (RightTranslation.contMDiff_toRightTranslation_symm ∞)
  · have hc : e.toEquiv.symm ∘ q = p ∘ K.toRightTranslation := funext fun g ↦ by
      have hs : (e.toEquiv.symm : G ⧸ K → Q) = e.symm := rfl
      rw [hs]
      rw [comp_apply, comp_apply, ← e.symm_apply_apply (p (K.toRightTranslation g)),
        he, Equiv.symm_apply_apply]
    rw [hc]
    exact hp.contMDiff.comp (RightTranslation.contMDiff_toRightTranslation ∞))

/-- The base diffeomorphism sends the orbit represented by `x` to its coset. -/
@[simp]
theorem orbitRelQuotientRightTranslationDiffeomorph_apply_mk
    (x : K.RightTranslation) :
    orbitRelQuotientRightTranslationDiffeomorph I hK (Quotient.mk _ x) =
      (K.toRightTranslation.symm x : G ⧸ K) :=
  (rfl)

/-- The bundle of right-translation orbits for the closed-subgroup manifold structure on `K`. -/
@[instance_reducible]
def rightTranslationFiberBundle : FiberBundle K F := withClosedSubgroup I hK (by
  intros
  letI := (subgroupData).chartedSpace
  exact ProperSMul.orbitRelFiberBundle IK K I K.RightTranslation)

/-- The right-translation orbit bundle is principal for the right action of `K`. -/
theorem principalBundle_rightTranslationFiber :
    letI := rightTranslationFiberBundle I hK
    PrincipalBundle K F := withClosedSubgroup I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  exact ProperSMul.principalBundle_orbitRelFiber)

/-- The right-translation orbit bundle has smooth transition maps for the quotient charts. -/
theorem contMDiffFiberBundle_rightTranslationFiber :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := rightTranslationFiberBundle I hK
    ContMDiffFiberBundle ∞ K F IQ IK := withClosedSubgroup I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  exact ProperSMul.contMDiffFiberBundle_orbitRelFiber)

private def rightTranslationDiffeomorph : K.RightTranslation ≃ₘ^∞⟮I, I⟯ G :=
  ⟨K.toRightTranslation.symm, RightTranslation.contMDiff_toRightTranslation_symm ∞,
    RightTranslation.contMDiff_toRightTranslation ∞⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] [LieGroup I ∞ G] in
private theorem coe_rightTranslationDiffeomorph :
    ⇑(rightTranslationDiffeomorph I (K := K)) = K.toRightTranslation.symm := rfl

/-- The total space of the right-translation orbit bundle is diffeomorphic to `G`. -/
def rightTranslationFiberDiffeomorph :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := (subgroupData).chartedSpace
    letI := orbitCharts
    letI := rightTranslationFiberBundle I hK
    ManifoldTotalSpace K F ≃ₘ^∞⟮ModelWithCorners.prod IQ IK, I⟯ G := withClosedSubgroup I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := rightTranslationFiberBundle I hK
  exact (ProperSMul.orbitRelFiberDiffeomorph IK K I K.RightTranslation).trans
    (rightTranslationDiffeomorph I))

/-- The total-space diffeomorphism sends an orbit fibre point to its underlying element of `G`. -/
@[simp]
theorem rightTranslationFiberDiffeomorph_apply
    (x : ManifoldTotalSpace K F) :
    rightTranslationFiberDiffeomorph I hK x = K.toRightTranslation.symm
      ((LeftToRightAction.equiv K K.RightTranslation).symm
        ((ManifoldTotalSpace.homeomorph K F).symm x).snd.val) := withClosedSubgroup I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := rightTranslationFiberBundle I hK
  rw [rightTranslationFiberDiffeomorph, Diffeomorph.coe_trans, comp_apply,
    coe_rightTranslationDiffeomorph, ProperSMul.orbitRelFiberDiffeomorph_apply])

/-- Passing to the coset of the total-space image agrees with the bundle projection. -/
theorem quotientMk_rightTranslationFiberDiffeomorph
    (x : ManifoldTotalSpace K F) :
    (rightTranslationFiberDiffeomorph I hK x : G ⧸ K) =
      orbitRelQuotientRightTranslationDiffeomorph I hK
        ((ManifoldTotalSpace.homeomorph K F).symm x).proj := withClosedSubgroup I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := rightTranslationFiberBundle I hK
  let _ := cosetCharts
  rw [← ProperSMul.quotientMk_orbitRelFiberDiffeomorph (I := IK) (I' := I) x,
    orbitRelQuotientRightTranslationDiffeomorph_apply_mk, rightTranslationFiberDiffeomorph,
    Diffeomorph.coe_trans, comp_apply, coe_rightTranslationDiffeomorph])

/-- Under the total-space diffeomorphism the principal action is right multiplication. -/
theorem rightTranslationFiberDiffeomorph_op_smul
    (k : K) (x : ManifoldTotalSpace K F) :
    rightTranslationFiberDiffeomorph I hK (MulOpposite.op k • x) =
      rightTranslationFiberDiffeomorph I hK x * k := withClosedSubgroup I hK (by
  intros
  let _ := (subgroupData).chartedSpace
  let _ := orbitCharts
  let _ := rightTranslationFiberBundle I hK
  rw [rightTranslationFiberDiffeomorph, Diffeomorph.coe_trans, comp_apply, comp_apply,
    coe_rightTranslationDiffeomorph]
  -- Transport the principal action through the orbit bundle and the right-translation equivalence.
  rw [ProperSMul.orbitRelFiberDiffeomorph_op_smul, RightTranslation.toRightTranslation_symm_smul,
    coe_inv, inv_inv])

end Subgroup
