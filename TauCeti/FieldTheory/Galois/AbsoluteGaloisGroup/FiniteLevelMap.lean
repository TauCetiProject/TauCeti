/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.GaloisClosure

/-!
# Finite Galois levels along an embedding of algebraic closures

Let `L` be a field with an embedding `L → Kᵃˡᵍ` over `K`, and let `ι : Kᵃˡᵍ → Lᵃˡᵍ` be an
embedding over `L`. For a finite Galois level `M` of `Kᵃˡᵍ / K` containing the image of `L`, the
image `ι(M)` is a finite Galois level of `Lᵃˡᵍ / L`, and conjugation by `ι` identifies
`Gal(ι(M)/L)` with the subgroup of `Gal(M/K)` fixing the image of `L`. Restricting `σ ∈ G_L` to
`ι(M)` corresponds to restricting its image `Field.absoluteGaloisGroup.mapOfAlgebra K L σ ∈ G_K`
to `M`, and the levels `ι(M')`, for `M' ⊇ M`, are cofinal among the finite Galois levels of
`Lᵃˡᵍ / L`. These facts compare level by level a filtration of `G_K` with one of `G_L`.

## Main definitions

* `FiniteGaloisIntermediateField.mapAlgebraicClosure M hLM`: the level `ι(M)` of `Lᵃˡᵍ / L`.
* `FiniteGaloisIntermediateField.equivMapAlgebraicClosure M hLM`: `ι` as an isomorphism
  `M ≃ₐ[K] ι(M)`, Mathlib's `IntermediateField.equivMap`.
* `FiniteGaloisIntermediateField.mapAlgebraicClosureAutEquiv M hLM`: conjugation by `ι`, an
  isomorphism from `Gal(ι(M)/L)` onto the subgroup of `Gal(M/K)` fixing the image of `L`; it is
  `AlgEquiv.restrictScalarsAutCongr` along the inverse of `ι`.

## Main results

* `TauCeti.isScalarTower_algebraicClosure`: the embedding `ι` over `L` is also over `K`.
* `FiniteGaloisIntermediateField.finiteDimensional_of_fieldRange_le`: `L / K` is finite.
* `FiniteGaloisIntermediateField.mem_mapAlgebraicClosure_iff`: the elements of `ι(M)`.
* `FiniteGaloisIntermediateField.mapAlgebraicClosureAutEquiv_apply_apply`: the conjugation acts
  as `ι⁻¹ ∘ g ∘ ι`.
* `FiniteGaloisIntermediateField.mapAlgebraicClosureAutEquiv_restrictNormalHom`: it carries the
  restriction of `σ ∈ G_L` to `ι(M)` to the restriction of the image of `σ` in `G_K` to `M`.
* `FiniteGaloisIntermediateField.exists_le_mapAlgebraicClosure`: the levels `ι(M')`, `M' ⊇ M`,
  are cofinal among the finite Galois levels of `Lᵃˡᵍ / L`.
-/

public section
noncomputable section

namespace TauCeti

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
  [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower L (AlgebraicClosure K) (AlgebraicClosure L)]

/-- An embedding `Kᵃˡᵍ → Lᵃˡᵍ` over `L`, for `L` embedded in `Kᵃˡᵍ` over `K`, is an embedding over
`K`. With it, `Field.absoluteGaloisGroup.mapOfAlgebra K L` is defined along such an embedding. -/
theorem isScalarTower_algebraicClosure :
    IsScalarTower K (AlgebraicClosure K) (AlgebraicClosure L) :=
  IsScalarTower.to₁₃₄ K L _ _

end TauCeti

namespace FiniteGaloisIntermediateField

open TauCeti
open scoped IntermediateField

attribute [local instance] isScalarTower_algebraicClosure

variable {K : Type*} [Field K] {L : Type*} [Field L] [Algebra K L]
  [Algebra L (AlgebraicClosure K)] [IsScalarTower K L (AlgebraicClosure K)]
  (M : FiniteGaloisIntermediateField K (AlgebraicClosure K))
  (hLM : (IsScalarTower.toAlgHom K L (AlgebraicClosure K)).fieldRange ≤ M.toIntermediateField)

/-- `L` embeds into a finite Galois level `M` containing its image. -/
private def embeddingOfFieldRangeLe : L →ₐ[K] M :=
  (IntermediateField.inclusion hLM).comp
    (AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L (AlgebraicClosure K))).toAlgHom

include hLM in
/-- `L` is finite over `K` when its image in `Kᵃˡᵍ` lies in a finite Galois level `M`. -/
theorem finiteDimensional_of_fieldRange_le : FiniteDimensional K L :=
  .of_injective (embeddingOfFieldRangeLe M hLM).toLinearMap
    (embeddingOfFieldRangeLe M hLM).injective

include hLM in
private theorem isAlgebraic_of_fieldRange_le : Algebra.IsAlgebraic K L :=
  have := finiteDimensional_of_fieldRange_le M hLM
  Algebra.IsAlgebraic.of_finite K L

variable [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower L (AlgebraicClosure K) (AlgebraicClosure L)]

/-- The image `ι(M)` as an intermediate field of `Lᵃˡᵍ / L`: the image of `M` contains that of
`L`. -/
private def mapAlgebraicClosureField : IntermediateField L (AlgebraicClosure L) :=
  Subfield.toIntermediateField
    (M.toIntermediateField.map
      (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L))).toSubfield
    fun c ↦ ⟨algebraMap L (AlgebraicClosure K) c, hLM ⟨c, rfl⟩,
      (IsScalarTower.algebraMap_apply L (AlgebraicClosure K) (AlgebraicClosure L) c).symm⟩

private theorem mem_mapAlgebraicClosureField_iff {y : AlgebraicClosure L} :
    y ∈ mapAlgebraicClosureField M hLM ↔
      ∃ x ∈ M.toIntermediateField, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x = y :=
  IntermediateField.mem_map _

/-- `ι(M)` is normal over `L`: an automorphism `σ` of `Lᵃˡᵍ / L` acts on it through
`Field.absoluteGaloisGroup.mapOfAlgebra K L σ`, which preserves the normal extension `M` of `K`. -/
private theorem normal_mapAlgebraicClosureField : Normal L (mapAlgebraicClosureField M hLM) := by
  rw [IntermediateField.normal_iff_forall_map_le']
  rintro σ _ ⟨z, hz, rfl⟩
  obtain ⟨x, hx, rfl⟩ := (mem_mapAlgebraicClosureField_iff M hLM).mp hz
  let τ : Gal(AlgebraicClosure K/K) := Field.absoluteGaloisGroup.mapOfAlgebra K L σ
  refine (mem_mapAlgebraicClosureField_iff M hLM).mpr ⟨τ x, ?_, ?_⟩
  · have h := AlgEquiv.restrictNormal_commutes τ M ⟨x, hx⟩
    exact h ▸ (τ.restrictNormal M ⟨x, hx⟩).property
  · exact absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x

/-- **The image `ι(M)` of a finite Galois level `M ⊇ L` of `Kᵃˡᵍ / K`** under the embedding
`ι : Kᵃˡᵍ → Lᵃˡᵍ` over `L`, as a finite Galois level of `Lᵃˡᵍ / L`. Its elements are described by
`FiniteGaloisIntermediateField.mem_mapAlgebraicClosure_iff`. -/
def mapAlgebraicClosure : FiniteGaloisIntermediateField L (AlgebraicClosure L) where
  toIntermediateField := mapAlgebraicClosureField M hLM
  finiteDimensional := by
    have : FiniteDimensional K (mapAlgebraicClosureField M hLM) :=
      (M.toIntermediateField.equivMap
        (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L))).toLinearEquiv
        |>.finiteDimensional
    exact Module.Finite.of_restrictScalars_finite K L _
  isGalois := by
    have := normal_mapAlgebraicClosureField M hLM
    refine isGalois_iff.mpr ⟨⟨fun y ↦ ?_⟩, this⟩
    obtain ⟨x, hx, hxy⟩ := (mem_mapAlgebraicClosureField_iff M hLM).mp y.property
    refine IsSeparable.of_algHom L (mapAlgebraicClosureField M hLM).val ?_
    rw [IntermediateField.coe_val, ← hxy]
    have hsep : IsSeparable K x := by
      have := (Algebra.IsSeparable.isSeparable K (⟨x, hx⟩ : M)).map (f := M.val) M.val.injective
      simpa using this
    exact (hsep.map (f := IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L))
      (algebraMap (AlgebraicClosure K) (AlgebraicClosure L)).injective).tower_top L

/-- The elements of `ι(M)` are the images under `ι` of the elements of `M`. -/
theorem mem_mapAlgebraicClosure_iff {y : AlgebraicClosure L} :
    y ∈ (M.mapAlgebraicClosure hLM).toIntermediateField ↔
      ∃ x ∈ M.toIntermediateField, algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x = y :=
  mem_mapAlgebraicClosureField_iff M hLM

/-- **The embedding `ι` restricted to a finite Galois level `M ⊇ L`**, an isomorphism onto the
level `ι(M)` of `Lᵃˡᵍ / L`. It is Mathlib's `IntermediateField.equivMap` along `ι`. -/
def equivMapAlgebraicClosure : M ≃ₐ[K] M.mapAlgebraicClosure hLM :=
  M.toIntermediateField.equivMap
    (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L))

/-- `M.equivMapAlgebraicClosure hLM` is `ι` on elements. -/
@[simp]
theorem coe_equivMapAlgebraicClosure_apply (x : M) :
    ((M.equivMapAlgebraicClosure hLM x : M.mapAlgebraicClosure hLM) : AlgebraicClosure L) =
      algebraMap (AlgebraicClosure K) (AlgebraicClosure L) x :=
  IntermediateField.coe_equivMap_apply _ _ x

/-- `ι` carries the image of `c ∈ L` in `M` to the image of `c` in `ι(M)`. -/
theorem equivMapAlgebraicClosure_algebraMap (c : L) :
    M.equivMapAlgebraicClosure hLM ⟨algebraMap L (AlgebraicClosure K) c, hLM ⟨c, rfl⟩⟩ =
      algebraMap L (M.mapAlgebraicClosure hLM) c :=
  Subtype.ext <| (coe_equivMapAlgebraicClosure_apply M hLM _).trans
    (IsScalarTower.algebraMap_apply L (AlgebraicClosure K) (AlgebraicClosure L) c).symm

/-- The image of `L` in `ι(M)`, carried back to `M` by `ι⁻¹`, is the image of `L` in `M`. -/
private theorem fieldRange_equivMapAlgebraicClosure_symm_comp :
    (((M.equivMapAlgebraicClosure hLM).symm : M.mapAlgebraicClosure hLM →ₐ[K] M).comp
        (IsScalarTower.toAlgHom K L (M.mapAlgebraicClosure hLM))).fieldRange =
      IntermediateField.restrict hLM := by
  -- the composite sends `c ∈ L` to the image of `c` in `M`
  have h (c : L) : ((M.equivMapAlgebraicClosure hLM).symm : M.mapAlgebraicClosure hLM →ₐ[K] M)
      (IsScalarTower.toAlgHom K L (M.mapAlgebraicClosure hLM) c) =
        ⟨algebraMap L (AlgebraicClosure K) c, hLM ⟨c, rfl⟩⟩ := by
    rw [IsScalarTower.coe_toAlgHom', ← equivMapAlgebraicClosure_algebraMap,
      AlgEquiv.toAlgHom_apply, AlgEquiv.symm_apply_apply]
  ext x
  simp only [AlgHom.mem_fieldRange, AlgHom.comp_apply, h, IntermediateField.mem_restrict]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, congrArg Subtype.val hc⟩, fun ⟨c, hc⟩ ↦ ⟨c, Subtype.ext hc⟩⟩

/-- **Conjugation by `ι`**: the automorphisms of `ι(M)` over `L` correspond to the automorphisms
of `M` over `K` fixing the image of `L`, by `g ↦ ι⁻¹ ∘ g ∘ ι`
(`FiniteGaloisIntermediateField.mapAlgebraicClosureAutEquiv_apply_apply`). It is
`AlgEquiv.restrictScalarsAutCongr` along `ι⁻¹ : ι(M) ≃ₐ[K] M`. -/
def mapAlgebraicClosureAutEquiv :
    (M.mapAlgebraicClosure hLM ≃ₐ[L] M.mapAlgebraicClosure hLM) ≃*
      (IntermediateField.restrict hLM).fixingSubgroup :=
  have := isAlgebraic_of_fieldRange_le M hLM
  ((M.equivMapAlgebraicClosure hLM).symm.restrictScalarsAutCongr L).toMulEquiv.trans
    (MulEquiv.subgroupCongr
      (congrArg IntermediateField.fixingSubgroup
        (fieldRange_equivMapAlgebraicClosure_symm_comp M hLM)))

/-- `M.mapAlgebraicClosureAutEquiv hLM g` acts on `M` as `ι⁻¹ ∘ g ∘ ι`. -/
theorem mapAlgebraicClosureAutEquiv_apply_apply
    (g : M.mapAlgebraicClosure hLM ≃ₐ[L] M.mapAlgebraicClosure hLM) (x : M) :
    (M.mapAlgebraicClosureAutEquiv hLM g : M ≃ₐ[K] M) x =
      (M.equivMapAlgebraicClosure hLM).symm (g (M.equivMapAlgebraicClosure hLM x)) := by
  have := isAlgebraic_of_fieldRange_le M hLM
  rw [mapAlgebraicClosureAutEquiv, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply]
  exact AlgEquiv.restrictScalarsAutCongr_apply_apply L (M.equivMapAlgebraicClosure hLM).symm g x

/-- `ι` intertwines `M.mapAlgebraicClosureAutEquiv hLM g` with `g`. -/
theorem equivMapAlgebraicClosure_mapAlgebraicClosureAutEquiv_apply
    (g : M.mapAlgebraicClosure hLM ≃ₐ[L] M.mapAlgebraicClosure hLM) (x : M) :
    M.equivMapAlgebraicClosure hLM ((M.mapAlgebraicClosureAutEquiv hLM g : M ≃ₐ[K] M) x) =
      g (M.equivMapAlgebraicClosure hLM x) := by
  rw [mapAlgebraicClosureAutEquiv_apply_apply, AlgEquiv.apply_symm_apply]

/-- **Restriction commutes with conjugation by `ι`**: the restriction of `σ ∈ G_L` to `ι(M)`
corresponds to the restriction of `Field.absoluteGaloisGroup.mapOfAlgebra K L σ ∈ G_K` to `M`. -/
theorem mapAlgebraicClosureAutEquiv_restrictNormalHom (σ : Field.absoluteGaloisGroup L) :
    (M.mapAlgebraicClosureAutEquiv hLM
        (AlgEquiv.restrictNormalHom (M.mapAlgebraicClosure hLM) σ) : M ≃ₐ[K] M) =
      AlgEquiv.restrictNormalHom M (Field.absoluteGaloisGroup.mapOfAlgebra K L σ) := by
  refine AlgEquiv.ext fun x ↦ (M.equivMapAlgebraicClosure hLM).injective (Subtype.ext ?_)
  rw [equivMapAlgebraicClosure_mapAlgebraicClosureAutEquiv_apply,
    coe_equivMapAlgebraicClosure_apply]
  -- `Field.absoluteGaloisGroup L` is a plain definition, so `σ` is read as an automorphism of
  -- `Lᵃˡᵍ` over `L` by definitional unfolding, and the goal is closed by `Eq.trans` rather than
  -- `rw`.
  exact (AlgEquiv.restrictNormalHom_apply _ σ _).trans <|
    (congrArg _ (coe_equivMapAlgebraicClosure_apply M hLM x)).trans <|
      (absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x).symm.trans
        (congrArg _ (AlgEquiv.restrictNormalHom_apply _ _ x).symm)

/-- **The levels `ι(M')` are cofinal.** For finite Galois levels `M' ⊇ M` of `Kᵃˡᵍ / K`, the levels
`ι(M')` are cofinal among the finite Galois levels of `Lᵃˡᵍ / L`: a primitive element of a level
`N` of `Lᵃˡᵍ / L` comes from a separable element `x` of `Kᵃˡᵍ`, and `M'` is the compositum of `M`
with the normal closure of `K(x)`. -/
theorem exists_le_mapAlgebraicClosure (N : FiniteGaloisIntermediateField L (AlgebraicClosure L)) :
    ∃ (M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)) (hMM' : M ≤ M'),
      N ≤ M'.mapAlgebraicClosure (hLM.trans ((le_iff M M').mp hMM')) := by
  have : Algebra.IsSeparable K L := .of_algHom K M (embeddingOfFieldRangeLe M hLM)
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L N
  -- the primitive element `y` of `N` is `ι x` for an element `x` of `Kᵃˡᵍ` separable over `K`
  let y : AlgebraicClosure L := α
  obtain ⟨x, hxy⟩ := (algebraMap_algebraicClosure_bijective K L).2 y
  have hy : IsSeparable K y := IsSeparable.of_algebra_isSeparable_of_isSeparable K
    ((Algebra.IsSeparable.isSeparable L α).map (f := N.val) N.val.injective)
  have hx : IsSeparable K x := IsSeparable.of_algHom K
    (IsScalarTower.toAlgHom K (AlgebraicClosure K) (AlgebraicClosure L)) (hxy ▸ hy)
  have := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have := (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable K _).mpr hx
  let M' := normalClosure K K⟮x⟯ ⊔ M
  refine ⟨M', le_sup_right, (le_iff _ _).mpr ?_⟩
  have hxM' : x ∈ M'.toIntermediateField :=
    (le_iff _ _).mp le_sup_left
      (le_normalClosure K K⟮x⟯ (IntermediateField.mem_adjoin_simple_self K x))
  rw [← IntermediateField.lift_top L N.toIntermediateField, ← hα,
    IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  exact (mem_mapAlgebraicClosure_iff M' _).mpr ⟨x, hxM', hxy⟩

end FiniteGaloisIntermediateField
