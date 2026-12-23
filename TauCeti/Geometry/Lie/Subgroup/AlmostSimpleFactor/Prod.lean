/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.AlmostSimpleFactor.Basic
import Mathlib.Algebra.Lie.CartanCriterion
import TauCeti.Algebra.Group.Subgroup.Prod
import TauCeti.Algebra.Lie.Basic
import TauCeti.Algebra.Lie.Killing.Prod
import TauCeti.Algebra.Lie.Prod.Ideal
import TauCeti.Geometry.Lie.Prod
import TauCeti.Geometry.Lie.Subgroup.Immersed.Naturality

/-!
# Almost-simple factors of a product of Lie groups

Let `G` and `G'` be real Lie groups with semisimple Lie algebras. The simple ideals of the Lie
algebra of `G × G'` are the ideals `𝔞 × 0` and `0 × 𝔟`, for simple ideals `𝔞` and `𝔟` of the two
Lie algebras (`LieIdeal.isAtom_prod_iff`). So the almost-simple factors of `G × G'` are the
subgroups `G_𝔞 × 1` and `1 × G'_𝔟`.

## Main results

* `TauCeti.Lie.isSemisimple_leftInvariantDerivation_prod`: the Lie algebra of `G × G'` is
  semisimple.
* `TauCeti.Lie.range_almostSimpleFactor_prod`: the almost-simple factors of `G × G'` are those of
  `G` and those of `G'`.
-/

public section

open LieAlgebra
open scoped ContDiff Manifold

namespace TauCeti.Lie

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

section Semisimple

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {G' : Type*} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']

/-- The product of the semisimple Lie algebras of two real Lie groups is a Killing Lie algebra. -/
private theorem isKilling_leftInvariantDerivation_prod
    [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    [IsSemisimple ℝ (LeftInvariantDerivation I' G')] :
    IsKilling ℝ (LeftInvariantDerivation I G × LeftInvariantDerivation I' G') := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := I'.t2Space_of_lieGroup ∞ (G := G')
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have : FiniteDimensional ℝ (LeftInvariantDerivation I' G') :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  infer_instance

/-- The Lie algebra of a product of real Lie groups with semisimple Lie algebras is semisimple. -/
instance isSemisimple_leftInvariantDerivation_prod
    [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    [IsSemisimple ℝ (LeftInvariantDerivation I' G')] :
    IsSemisimple ℝ (LeftInvariantDerivation (I.prod I') (G × G')) := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := I'.t2Space_of_lieGroup ∞ (G := G')
  have : FiniteDimensional ℝ (LeftInvariantDerivation (I.prod I') (G × G')) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have := isKilling_leftInvariantDerivation_prod (I := I) (G := G) (I' := I') (G' := G')
  have := (prodLieEquiv (I := I) (I' := I') (G := G) (G' := G')).symm.isKilling
  infer_instance

end Semisimple

universe w w'

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type w} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SecondCountableTopology G]
  {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [I'.Boundaryless]
  {G' : Type w'} [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [LieGroup I' ∞ G']
  [SecondCountableTopology G']

/-- The connected Lie subgroup of the ideal `𝔞 × 0` of the Lie algebra of `G × G'`. -/
private theorem integralLeafSubgroup_comap_fst (𝔞 : LieIdeal ℝ (LeftInvariantDerivation I G)) :
    (((𝔞.comap (LieHom.fst ℝ _ (LeftInvariantDerivation I' G')) ⊓
        (LieHom.snd ℝ (LeftInvariantDerivation I G) _).ker).comap
          (prodLieEquiv (I := I) (I' := I') (G := G) (G' := G')).toLieHom :
        LieIdeal ℝ (LeftInvariantDerivation (I.prod I') (G × G'))) :
        LieSubalgebra ℝ (LeftInvariantDerivation (I.prod I') (G × G'))).integralLeafSubgroup
          (I := I.prod I') =
      ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup (I := I)).prod ⊥ := by
  have h : ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup (I := I)).prod (⊥ : Subgroup G') =
      ((𝔞 : LieSubalgebra ℝ (LeftInvariantDerivation I G)).integralLeafSubgroup (I := I)).map
        (ContMDiffMonoidMorphism.inl (I := I) (I' := I') (n := ∞) (G := G) (G' := G')).toMonoidHom := by
    rw [ContMDiffMonoidMorphism.toMonoidHom_inl, Subgroup.map_inl]
  rw [h, LieSubalgebra.map_integralLeafSubgroup]
  congr 1
  ext D
  rw [LieIdeal.mem_toLieSubalgebra, LieIdeal.mem_comap, LieSubmodule.mem_inf, LieIdeal.mem_comap,
    LieHom.mem_ker, LieSubalgebra.mem_map]
  simp only [LieEquiv.coe_toLieHom, prodLieEquiv_apply, LieHom.fst_apply, LieHom.snd_apply,
    LieIdeal.mem_toLieSubalgebra]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₁, by simpa [h₂] using lieMap_inl_add_lieMap_inr D⟩
  · rintro ⟨X, hX, rfl⟩
    simpa using hX

/-- The connected Lie subgroup of the ideal `0 × 𝔟` of the Lie algebra of `G × G'`. -/
private theorem integralLeafSubgroup_comap_snd (𝔟 : LieIdeal ℝ (LeftInvariantDerivation I' G')) :
    (((𝔟.comap (LieHom.snd ℝ (LeftInvariantDerivation I G) _) ⊓
        (LieHom.fst ℝ _ (LeftInvariantDerivation I' G')).ker).comap
          (prodLieEquiv (I := I) (I' := I') (G := G) (G' := G')).toLieHom :
        LieIdeal ℝ (LeftInvariantDerivation (I.prod I') (G × G'))) :
        LieSubalgebra ℝ (LeftInvariantDerivation (I.prod I') (G × G'))).integralLeafSubgroup
          (I := I.prod I') =
      (⊥ : Subgroup G).prod ((𝔟 : LieSubalgebra ℝ (LeftInvariantDerivation I' G')).integralLeafSubgroup (I := I')) := by
  have h : (⊥ : Subgroup G).prod ((𝔟 : LieSubalgebra ℝ (LeftInvariantDerivation I' G')).integralLeafSubgroup (I := I')) =
      ((𝔟 : LieSubalgebra ℝ (LeftInvariantDerivation I' G')).integralLeafSubgroup (I := I')).map
        (ContMDiffMonoidMorphism.inr (I := I) (I' := I') (n := ∞) (G := G) (G' := G')).toMonoidHom := by
    rw [ContMDiffMonoidMorphism.toMonoidHom_inr, Subgroup.map_inr]
  rw [h, LieSubalgebra.map_integralLeafSubgroup]
  congr 1
  ext D
  rw [LieIdeal.mem_toLieSubalgebra, LieIdeal.mem_comap, LieSubmodule.mem_inf, LieIdeal.mem_comap,
    LieHom.mem_ker, LieSubalgebra.mem_map]
  simp only [LieEquiv.coe_toLieHom, prodLieEquiv_apply, LieHom.fst_apply, LieHom.snd_apply,
    LieIdeal.mem_toLieSubalgebra]
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨_, h₁, by simpa [h₂] using lieMap_inl_add_lieMap_inr D⟩
  · rintro ⟨X, hX, rfl⟩
    simpa using hX

variable (I G I' G') in
/-- **The almost-simple factors of a product** of Lie groups with semisimple Lie algebras are the
subgroups `G_𝔞 × 1` and `1 × G'_𝔟`, for the almost-simple factors `G_𝔞` of `G` and `G'_𝔟` of
`G'`. -/
theorem range_almostSimpleFactor_prod [IsSemisimple ℝ (LeftInvariantDerivation I G)]
    [IsSemisimple ℝ (LeftInvariantDerivation I' G')] :
    Set.range (almostSimpleFactor (I := I.prod I') (G := G × G')) =
      Set.range (fun 𝔞 : {𝔞 : LieIdeal ℝ (LeftInvariantDerivation I G) // IsAtom 𝔞} ↦
        (almostSimpleFactor 𝔞).prod (⊥ : Subgroup G')) ∪
      Set.range (fun 𝔟 : {𝔟 : LieIdeal ℝ (LeftInvariantDerivation I' G') // IsAtom 𝔟} ↦
        (⊥ : Subgroup G).prod (almostSimpleFactor 𝔟)) := by
  let e := prodLieEquiv (I := I) (I' := I') (G := G) (G' := G')
  have := isKilling_leftInvariantDerivation_prod (I := I) (G := G) (I' := I') (G' := G')
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := I'.t2Space_of_lieGroup ∞ (G := G')
  have : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
  have : FiniteDimensional ℝ (LeftInvariantDerivation I' G') :=
    finiteDimensional_leftInvariantDerivation BoundarylessManifold.isInteriorPoint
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
    rcases LieIdeal.isAtom_prod_iff.mp ((hatom 𝔡).mp h𝔠) with ⟨𝔞, h𝔞, rfl⟩ | ⟨𝔟, h𝔟, rfl⟩
    · refine .inl ⟨⟨𝔞, h𝔞⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      exact (integralLeafSubgroup_comap_fst 𝔞).symm
    · refine .inr ⟨⟨𝔟, h𝔟⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      exact (integralLeafSubgroup_comap_snd 𝔟).symm
  · rintro (⟨𝔞, rfl⟩ | ⟨𝔟, rfl⟩)
    · refine ⟨⟨_, (hatom _).mpr (LieIdeal.isAtom_comap_fst_inf_ker_snd 𝔞.property)⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      exact integralLeafSubgroup_comap_fst 𝔞.val
    · refine ⟨⟨_, (hatom _).mpr (LieIdeal.isAtom_comap_snd_inf_ker_fst 𝔟.property)⟩, ?_⟩
      simp only [almostSimpleFactor_def]
      exact integralLeafSubgroup_comap_snd 𝔟.val

end TauCeti.Lie
