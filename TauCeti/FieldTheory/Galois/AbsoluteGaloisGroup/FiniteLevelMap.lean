/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.FieldTheory.Galois.MapOfTower
import TauCeti.FieldTheory.Galois.GaloisClosure

/-!
# Finite Galois levels along an embedding of algebraic closures

Let `L` be a field with an embedding `L → Kᵃˡᵍ` over `K`, and let `ι : Kᵃˡᵍ → Lᵃˡᵍ` be an
embedding over `L`. For a finite Galois level `M` of `Kᵃˡᵍ / K` containing the image of `L`, the
image `ι(M)` is a finite Galois level of `Lᵃˡᵍ / L`
(`FiniteGaloisIntermediateField.mapOfTower`), and conjugation by `ι` identifies `Gal(ι(M)/L)` with
the subgroup of `Gal(M/K)` fixing the image of `L`
(`FiniteGaloisIntermediateField.mapOfTowerAutEquiv`). Restricting `σ ∈ G_L` to `ι(M)` corresponds
to restricting its image `Field.absoluteGaloisGroup.mapOfAlgebra K L σ ∈ G_K` to `M`, and the
levels `ι(M')`, for `M' ⊇ M`, are cofinal among the finite Galois levels of `Lᵃˡᵍ / L`. These facts
compare level by level a filtration of `G_K` with one of `G_L`.

## Main results

* `TauCeti.isScalarTower_algebraicClosure`: the embedding `ι` over `L` is also over `K`.
* `FiniteGaloisIntermediateField.mapOfTowerAutEquiv_restrictNormalHom`: conjugation by `ι` carries
  the restriction of `σ ∈ G_L` to `ι(M)` to the restriction of the image of `σ` in `G_K` to `M`.
* `FiniteGaloisIntermediateField.exists_le_mapOfTower`: the levels `ι(M')`, `M' ⊇ M`, are cofinal
  among the finite Galois levels of `Lᵃˡᵍ / L`.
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

variable [Algebra (AlgebraicClosure K) (AlgebraicClosure L)]
  [IsScalarTower L (AlgebraicClosure K) (AlgebraicClosure L)]

/-- **Restriction commutes with conjugation by `ι`**: the restriction of `σ ∈ G_L` to `ι(M)`
corresponds to the restriction of `Field.absoluteGaloisGroup.mapOfAlgebra K L σ ∈ G_K` to `M`. -/
theorem mapOfTowerAutEquiv_restrictNormalHom (σ : Field.absoluteGaloisGroup L) :
    (M.mapOfTowerAutEquiv (AlgebraicClosure L) hLM
        (AlgEquiv.restrictNormalHom (M.mapOfTower (AlgebraicClosure L) hLM) σ) : M ≃ₐ[K] M) =
      AlgEquiv.restrictNormalHom M (Field.absoluteGaloisGroup.mapOfAlgebra K L σ) := by
  refine AlgEquiv.ext fun x ↦
    (M.equivMapOfTower (AlgebraicClosure L) hLM).injective (Subtype.ext ?_)
  rw [equivMapOfTower_mapOfTowerAutEquiv_apply, coe_equivMapOfTower_apply]
  -- `Field.absoluteGaloisGroup L` is a plain definition, so `σ` is read as an automorphism of
  -- `Lᵃˡᵍ` over `L` by definitional unfolding, and the goal is closed by `Eq.trans` rather than
  -- `rw`.
  exact (AlgEquiv.restrictNormalHom_apply _ σ _).trans <|
    (congrArg _ (coe_equivMapOfTower_apply _ M hLM x)).trans <|
      (absoluteGaloisGroup_mapOfAlgebra_commutes K L σ x).symm.trans
        (congrArg _ (AlgEquiv.restrictNormalHom_apply _ _ x).symm)

/-- **The levels `ι(M')` are cofinal.** Every finite Galois level `N` of `Lᵃˡᵍ / L` is contained in
`ι(M')` for some finite Galois level `M' ⊇ M` of `Kᵃˡᵍ / K`. -/
theorem exists_le_mapOfTower (N : FiniteGaloisIntermediateField L (AlgebraicClosure L)) :
    ∃ (M' : FiniteGaloisIntermediateField K (AlgebraicClosure K)) (hMM' : M ≤ M'),
      N ≤ M'.mapOfTower (AlgebraicClosure L) (hLM.trans ((le_iff M M').mp hMM')) := by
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
  -- `M'` is the compositum of `M` with the normal closure of `K(x)`
  let M' := normalClosure K K⟮x⟯ ⊔ M
  refine ⟨M', le_sup_right, (le_iff _ _).mpr ?_⟩
  have hxM' : x ∈ M'.toIntermediateField :=
    (le_iff _ _).mp le_sup_left
      (le_normalClosure K K⟮x⟯ (IntermediateField.mem_adjoin_simple_self K x))
  rw [← IntermediateField.lift_top L N.toIntermediateField, ← hα,
    IntermediateField.lift_adjoin_simple, IntermediateField.adjoin_simple_le_iff]
  exact (mem_mapOfTower_iff M' _).mpr ⟨x, hxM', hxy⟩

end FiniteGaloisIntermediateField
