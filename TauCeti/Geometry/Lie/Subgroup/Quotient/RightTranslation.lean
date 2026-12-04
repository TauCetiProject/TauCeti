/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.BalancedProduct

import TauCeti.Geometry.Manifold.Submersion.Basic

/-!
# The right-translation orbit manifold

For a closed Lie subgroup, `Subgroup.orbitRelQuotientDiffeomorphRightTranslation`
identifies the orbit charts of the free proper action by right translation with the
canonical coset charts `Subgroup.quotientChartedSpaceOfIsClosed`.
-/

public section

noncomputable section

open Bundle Function Manifold TauCeti
open scoped ContDiff Manifold

namespace Subgroup

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {G : Type*} [TopologicalSpace G] [ChartedSpace H G]
  [Group G] (K : Subgroup G) (I : ModelWithCorners ℝ E H) [I.Boundaryless] [LieGroup I ∞ G]

local notation "IK" => 𝓘(ℝ, LieSubalgebra.toSubmodule (Lie.lieSubalgebraOfSubgroup (I := I) K))
local notation "IQ" => 𝓘(ℝ, K.QuotientModelSpace I)
local notation "Q" => MulAction.orbitRel.Quotient K K.RightTranslation
variable (hK : IsClosed (K : Set G))

local notation "cosetCharts" => quotientChartedSpaceOfIsClosed I hK
local notation "subgroupData" => Lie.EmbeddedLieSubgroupData.ofIsClosed (I := I) hK

/-- The orbit manifold charts for right translation by a closed subgroup. -/
abbrev orbitRelQuotientChartedSpaceRightTranslation : ChartedSpace (K.QuotientModelSpace I) Q :=
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  letI : IsClosed (K : Set G) := hK
  letI := (subgroupData).chartedSpace
  letI := (subgroupData).lieGroup
  letI := (subgroupData).contMDiffSMul (I'' := I) (M := G)
  ProperSMul.orbitRelQuotientChartedSpace IK K I K.RightTranslation

local notation "orbitCharts" => K.orbitRelQuotientChartedSpaceRightTranslation I hK

/-- The orbit quotient for right translation is diffeomorphic to `G ⧸ K` with its canonical
charts `Subgroup.quotientChartedSpaceOfIsClosed`, by sending the orbit of `g` to its coset. -/
def orbitRelQuotientDiffeomorphRightTranslation :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitCharts
    letI := cosetCharts
    Q ≃ₘ^∞⟮IQ, IQ⟯ G ⧸ K := by
  letI : T2Space G := I.t2Space_of_lieGroup ∞
  letI : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  letI : IsClosed (K : Set G) := hK
  letI := (subgroupData).chartedSpace
  letI := (subgroupData).lieGroup
  letI := (subgroupData).contMDiffSMul (I'' := I) (M := G)
  let _ := orbitCharts
  let _ := cosetCharts
  let e : Q ≃ₜ G ⧸ K := K.orbitRelQuotientHomeomorphRightTranslation
  let p := Quotient.mk (MulAction.orbitRel K K.RightTranslation)
  let q : G → G ⧸ K := QuotientGroup.mk
  have hp : IsSubmersion I IQ ∞ p := ProperSMul.isSubmersion_quotientMk (I := IK)
  have hq : IsSubmersion I IQ ∞ q := isSubmersion_quotientMk hK
  have he (x : K.RightTranslation) : e (p x) = q (K.toRightTranslation.symm x) :=
    K.orbitRelQuotientHomeomorphRightTranslation_mk x
  refine ⟨e.toEquiv, (hp.contMDiff_comp_iff Quotient.mk_surjective le_rfl).1 ?_,
    (hq.contMDiff_comp_iff QuotientGroup.mk_surjective le_rfl).1 ?_⟩
  · have hc : e ∘ p = q ∘ K.toRightTranslation.symm := funext he
    rw [Homeomorph.coe_toEquiv, hc]
    exact hq.contMDiff.comp (RightTranslation.contMDiff_toRightTranslation_symm ∞)
  · have hc : e.symm ∘ q = p ∘ K.toRightTranslation := funext fun g ↦ by
      rw [comp_apply, comp_apply, e.symm_apply_eq, he, Equiv.symm_apply_apply]
    rw [Homeomorph.coe_symm_toEquiv, hc]
    exact hp.contMDiff.comp (RightTranslation.contMDiff_toRightTranslation ∞)

/-- The base diffeomorphism has the same underlying map as the orbit-to-coset homeomorphism. -/
theorem coe_orbitRelQuotientDiffeomorphRightTranslation :
    ⇑(K.orbitRelQuotientDiffeomorphRightTranslation I hK) =
      K.orbitRelQuotientHomeomorphRightTranslation := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitCharts
  let _ := cosetCharts
  rw [← Diffeomorph.coe_toEquiv, orbitRelQuotientDiffeomorphRightTranslation,
    Homeomorph.coe_toEquiv]

/-- The base diffeomorphism sends an orbit representative to its coset. -/
@[simp]
theorem orbitRelQuotientDiffeomorphRightTranslation_mk (x : K.RightTranslation) :
    K.orbitRelQuotientDiffeomorphRightTranslation I hK (Quotient.mk _ x) =
      (K.toRightTranslation.symm x : G ⧸ K) := by
  rw [coe_orbitRelQuotientDiffeomorphRightTranslation,
    orbitRelQuotientHomeomorphRightTranslation_mk]

/-- The inverse base diffeomorphism sends a coset representative to its orbit. -/
@[simp]
theorem orbitRelQuotientDiffeomorphRightTranslation_symm_mk (g : G) :
    letI : T2Space G := I.t2Space_of_lieGroup ∞
    letI := orbitCharts
    letI := cosetCharts
    (K.orbitRelQuotientDiffeomorphRightTranslation I hK).symm (g : G ⧸ K) =
      Quotient.mk _ (K.toRightTranslation g) := by
  let _ : T2Space G := I.t2Space_of_lieGroup ∞
  let _ := orbitCharts
  let _ := cosetCharts
  apply (K.orbitRelQuotientDiffeomorphRightTranslation I hK).injective
  simp only [Diffeomorph.coe_toEquiv, Diffeomorph.apply_symm_apply,
    orbitRelQuotientDiffeomorphRightTranslation_mk, Equiv.symm_apply_apply]

end Subgroup
