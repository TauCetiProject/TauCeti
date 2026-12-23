/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.AlmostSimpleFactor.Basic
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Prod.Ideal
import TauCeti.Geometry.Lie.Prod
import TauCeti.Geometry.Lie.Subgroup.Immersed.Prod

/-!
# Almost-simple factors of a product of Lie groups

Let `G` and `G'` be real Lie groups, at least one of whose Lie algebras has trivial centre, for
instance is semisimple. The simple ideals of the Lie algebra of `G × G'` are the ideals `𝔞 × 0` and
`0 × 𝔟`, for simple ideals `𝔞` and `𝔟` of the two Lie algebras (`LieIdeal.isAtom_prod_iff`). So the
almost-simple factors of `G × G'` are the subgroups `G_𝔞 × 1` and `1 × G'_𝔟`.

## Main results

* `TauCeti.Lie.range_almostSimpleFactor_prod`: the almost-simple factors of `G × G'` are those of
  `G` and those of `G'`.
-/

public section

open LieAlgebra
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

universe w w'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {G' : Type w'} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  [SecondCountableTopology G']

variable (I G I' G') in
/-- **The almost-simple factors of a product** of Lie groups, one of whose Lie algebras has trivial
centre, for instance is semisimple, are the subgroups `G_𝔞 × 1` and `1 × G'_𝔟`, for the
almost-simple factors `G_𝔞` of `G` and `G'_𝔟` of `G'`. -/
theorem range_almostSimpleFactor_prod
    (hcenter : center ℝ (LeftInvariantDerivation I G) = ⊥ ∨
      center ℝ (LeftInvariantDerivation I' G') = ⊥) :
    Set.range (almostSimpleFactor (I := I.prod I') (G := G × G')) =
      Set.range (fun 𝔞 : {𝔞 : LieIdeal ℝ (LeftInvariantDerivation I G) // IsAtom 𝔞} ↦
        (almostSimpleFactor 𝔞).prod (⊥ : Subgroup G')) ∪
      Set.range (fun 𝔟 : {𝔟 : LieIdeal ℝ (LeftInvariantDerivation I' G') // IsAtom 𝔟} ↦
        (⊥ : Subgroup G).prod (almostSimpleFactor 𝔟)) := by
  let e := prodLieEquiv (I := I) (I' := I') (G := G) (G' := G')
  -- The simple ideals of the Lie algebra of `G × G'` are the preimages under `e` of simple ideals.
  have hatom (K : LieIdeal ℝ (LeftInvariantDerivation I G × LeftInvariantDerivation I' G')) :
      IsAtom (K.comap e.toLieHom) ↔ IsAtom K := by
    rw [← LieIdeal.orderIsoMapComap_symm_apply, OrderIso.isAtom_iff]
  ext K
  constructor
  · rintro ⟨⟨𝔠, h𝔠⟩, rfl⟩
    obtain ⟨𝔡, rfl⟩ : ∃ 𝔡, LieIdeal.comap e.toLieHom 𝔡 = 𝔠 :=
      ⟨_, (LieIdeal.orderIsoMapComap_symm_apply e _).symm.trans
        ((LieIdeal.orderIsoMapComap e).symm_apply_apply 𝔠)⟩
    rcases (LieIdeal.isAtom_prod_iff hcenter).mp ((hatom 𝔡).mp h𝔠) with
      ⟨𝔞, h𝔞, rfl⟩ | ⟨𝔟, h𝔟, rfl⟩
    · refine .inl ⟨⟨𝔞, h𝔞⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      rw [LieSubalgebra.integralLeafSubgroup_prod_bot I' G', map_lieMap_inl_eq_comap_prodLieEquiv]
    · refine .inr ⟨⟨𝔟, h𝔟⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      rw [LieSubalgebra.bot_prod_integralLeafSubgroup I G, map_lieMap_inr_eq_comap_prodLieEquiv]
  · rintro (⟨𝔞, rfl⟩ | ⟨𝔟, rfl⟩)
    · refine ⟨⟨_, (hatom _).mpr (LieIdeal.isAtom_comap_fst_inf_ker_snd 𝔞.property)⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      rw [LieSubalgebra.integralLeafSubgroup_prod_bot I' G', map_lieMap_inl_eq_comap_prodLieEquiv]
    · refine ⟨⟨_, (hatom _).mpr (LieIdeal.isAtom_comap_snd_inf_ker_fst 𝔟.property)⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      rw [LieSubalgebra.bot_prod_integralLeafSubgroup I G, map_lieMap_inr_eq_comap_prodLieEquiv]

end TauCeti.Lie
