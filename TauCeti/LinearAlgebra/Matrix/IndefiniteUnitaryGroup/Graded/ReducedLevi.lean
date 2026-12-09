/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.IndefiniteUnitaryGroup.Graded.Bessel.Group
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Elementary

/-!
# Reduction of the embedded unitary factor of a graded Bessel group

Reducing the embedded factor `diag(a, 1)` retains exactly the reduction of `a` in the
middle block. Thus its image can be computed in the smaller matrix group, and its order
is the index of the congruence kernel on the source unitary group. The target ring need
not carry an involution, and the image comparison does not require surjectivity.

The application to split residue groups is the calculation of the image of the Bessel Levi
and the corresponding source level index in `New.Filling.exists_mulEquiv_reducedImage_besselH`
and `New.Filling.relIndex_sourceLevel` in lsernau/grh-lean,
`grh/src/New/Spanning/Unfolding/ReducedGroups.lean` (revision `72fead1`).
-/

public noncomputable section

open Matrix

namespace TauCeti

variable {X R S : Type*} [Fintype X] [DecidableEq X]
  [CommRing R] [StarRing R] [CommRing S] {s : ℕ} {N : R}

/-- Reduction of the embedded unitary factor is block diagonal with the reduced `X`-block
and the identity on the string. -/
@[simp]
theorem map_gradedInclusion (f : R →+* S) (a : unitaryGroup X R) :
    GeneralLinearGroup.map f (gradedInclusion X s N a : GL (X ⊕ Fin s) R) =
      fromBlocksGL (GeneralLinearGroup.map f (Unitary.toUnits a), 1) := by
  apply Units.ext
  simp [coe_gradedInclusion, Matrix.fromBlocks_map]

/-- Identify the image of the smaller unitary group under entrywise reduction with the image
of its embedding in the graded Bessel group under the same reduction. -/
def rangeMapGradedInclusionEquiv (f : R →+* S) :
    ((GeneralLinearGroup.map f).comp (Unitary.toUnits (R := Matrix X X R))).range ≃*
      ((GeneralLinearGroup.map f).comp
        ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedInclusion X s N))).range :=
  let ι : GL X S →* GL (X ⊕ Fin s) S := fromBlocksGL.comp (MonoidHom.inl _ _)
  let red := (GeneralLinearGroup.map f).comp (Unitary.toUnits (R := Matrix X X R))
  have hι : Function.Injective ι := fromBlocksGL_injective.comp fun _ _ h ↦ congrArg Prod.fst h
  (red.range.equivMapOfInjective ι hι).trans <| MulEquiv.subgroupCongr <| by
    rw [← MonoidHom.range_comp]
    congr 1
    ext a : 1
    exact (map_gradedInclusion (N := N) f a).symm

/-- On matrices the comparison inserts an identity block. -/
@[simp]
theorem coe_rangeMapGradedInclusionEquiv (f : R →+* S)
    (g : ((GeneralLinearGroup.map f).comp (Unitary.toUnits (R := Matrix X X R))).range) :
    (rangeMapGradedInclusionEquiv (s := s) (N := N) f g : GL (X ⊕ Fin s) S) =
      fromBlocksGL (g.val, 1) := by
  simp [rangeMapGradedInclusionEquiv]

/-- Recover the smaller matrix by reading the `X`-block of the reduced embedded matrix. -/
@[simp]
theorem coe_rangeMapGradedInclusionEquiv_symm (f : R →+* S)
    (g : ((GeneralLinearGroup.map f).comp
      ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedInclusion X s N))).range) :
    (((rangeMapGradedInclusionEquiv f).symm g).val : Matrix X X S) =
      (g.val : Matrix (X ⊕ Fin s) (X ⊕ Fin s) S).toBlocks₁₁ := by
  obtain ⟨a, rfl⟩ := (rangeMapGradedInclusionEquiv f).surjective g
  simp

/-- The index of the reduction kernel on the smaller unitary group is the order of the
reduced embedded factor. -/
theorem index_ker_eq_card_range_map_gradedInclusion (f : R →+* S) :
    ((GeneralLinearGroup.map f).comp (Unitary.toUnits (R := Matrix X X R))).ker.index =
      Nat.card (((GeneralLinearGroup.map f).comp
        ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedInclusion X s N))).range) := by
  rw [Subgroup.index_ker]
  exact Nat.card_congr (rangeMapGradedInclusionEquiv f).toEquiv

/-- If the smaller unitary group surjects onto the general linear group over a product of
residue rings, the reduced embedded factor is the product of the corresponding smaller
matrix groups. The surjectivity input is for the smaller rank, not the ambient Bessel group. -/
def rangeMapGradedInclusionPiEquiv {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] (f : R →+* ∀ i, A i)
    (hf : Function.Surjective
      ((GeneralLinearGroup.map f).comp (Unitary.toUnits (R := Matrix X X R)))) :
    ((GeneralLinearGroup.map f).comp
      ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedInclusion X s N))).range ≃*
      (∀ i, GL X (A i)) :=
  (rangeMapGradedInclusionEquiv f).symm.trans <|
    (MulEquiv.subgroupCongr (MonoidHom.range_eq_top_of_surjective _ hf)).trans <|
      Subgroup.topEquiv.trans (GeneralLinearGroup.piEquiv A)

/-- The comparison with the product reads the smaller block at each residue coordinate. -/
@[simp]
theorem coe_rangeMapGradedInclusionPiEquiv_apply {ι : Type*} {A : ι → Type*}
    [∀ i, CommRing (A i)] (f : R →+* ∀ i, A i)
    (hf : Function.Surjective
      ((GeneralLinearGroup.map f).comp (Unitary.toUnits (R := Matrix X X R))))
    (g : ((GeneralLinearGroup.map f).comp
      ((unitaryGroupOf (gradedGram X s N)).subtype.comp (gradedInclusion X s N))).range)
    (i : ι) :
    (rangeMapGradedInclusionPiEquiv f hf g i : Matrix X X (A i)) =
      ((g.val : Matrix (X ⊕ Fin s) (X ⊕ Fin s) (∀ j, A j)).toBlocks₁₁).map (fun x ↦ x i) := by
  simp [rangeMapGradedInclusionPiEquiv]

end TauCeti
