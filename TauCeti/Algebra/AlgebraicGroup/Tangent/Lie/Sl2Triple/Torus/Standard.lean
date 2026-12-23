/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.Datum
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Reductive.Over
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Relabel
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Root.Adjoint

/-!
# The standard triples of `SL₂` and `GL₂`

The homomorphism from `SL₂` attached to an `sl₂` triple gives a cocharacter of a torus and a
reflection of its characters (`TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Sl2Triple.Torus.Basic`).
This file computes both for the standard triple of `SL₂`, with `e = E₀₁`, `f = E₁₀` and
`h = E₀₀ - E₁₁`, and for its image in `GL₂`, with respect to the diagonal tori.

* For `SL₂`, the cocharacter is `SpecialLinear.simpleCorootCocharacter`, and the Weyl point acts on
  the character lattice `ℤ` by `-1`.
* For `GL₂`, the cocharacter is `(1, -1)`, and the Weyl point exchanges the two coordinates of the
  character lattice `ℤ²`. In particular it fixes the character `(1, 1)`, which is the restriction of
  the determinant to the torus.

## Main results

* `TauCeti.SpecialLinear.cocharacter_splitMaximalTorus_eq` and
  `TauCeti.SpecialLinear.normalizerCharacterHom_weylPoint_ofAdd`: the case of `SL₂`.
* `TauCeti.GeneralLinear.cocharacter_splitMaximalTorus_eq` and
  `TauCeti.GeneralLinear.normalizerCharacterHom_weylPoint_eq_characterRelabel`: the case of `GL₂`.
* `TauCeti.GeneralLinear.normalizerCharacterHom_weylPoint_determinant`: the determinant is fixed.

## References

* J. S. Milne, *Algebraic Groups* (2017), §20.b and Example 21.2.
-/

public section

open CategoryTheory TauCeti

universe u

variable (R : Type u) [CommRing R] (k : Type u) [Field k] [CharZero k]

namespace TauCeti.SpecialLinear

/-- The cocharacter of the standard triple of `SL₂` is the cocharacter of the diagonal torus that
sends a character to its coordinate in the basis of the fundamental weight. -/
theorem cocharacter_splitMaximalTorus_eq :
    (splitMaximalTorus k 1).coordinateMap.hom.cocharacter
        (FunLike.evalAddMonoidHom (ULift.{u} (Fin 1) →₀ ℤ) (ULift.up 0)).toMultiplicative =
      (isSl2Triple_tangentLieEquivSl_symm_single k).cocharacter := by
  rw [cocharacter_isSl2Triple_tangentLieEquivSl_symm_single, simpleCorootCocharacter_def,
    splitMaximalTorus_coordinateMap]

/-- The vector `E₀₁` of `Lie(SL₂)` has weight `2` for the diagonal torus, that is, twice the
fundamental weight. -/
theorem cotangentLinearEquiv_symm_single_zero_one_mem_adjointWeightSpace :
    (Derivation.cotangentLinearEquiv (B := R)).symm
        ((tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)) ∈
      Derivation.adjointWeightSpace (splitMaximalTorus R 1).coordinateMap.hom
        (Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 2)) := by
  let p : SplitTorus.CoordinateRootIndex (Fin (1 + 1)) := ⟨(0, 1), zero_ne_one⟩
  have hp : (diagonalRootDatum.{u} 1).root p = Finsupp.single (ULift.up 0) 2 := by
    refine Finsupp.ext fun ⟨i⟩ ↦ ?_
    fin_cases i
    rw [diagonalRootDatum_root_apply]
    simp [p]
  rw [splitMaximalTorus_coordinateMap, ← hp]
  exact cotangentLinearEquiv_symm_single_mem_adjointWeightSpace p

/-- **The Weyl point of the standard triple of `SL₂` acts on the characters of the diagonal torus by
`-1`.** -/
theorem normalizerCharacterHom_weylPoint_ofAdd (χ : ULift.{u} (Fin 1) →₀ ℤ) :
    BialgHom.normalizerCharacterHom (splitMaximalTorus k 1).coordinateMap.hom
        (splitMaximalTorus k 1).surjective
        ⟨(isSl2Triple_tangentLieEquivSl_symm_single k).weylPoint,
          (isSl2Triple_tangentLieEquivSl_symm_single k).weylPoint_mem_normalizerPoints
            (splitMaximalTorus k 1).surjective
            (cocharacter_splitMaximalTorus_eq k)
            (cotangentLinearEquiv_symm_single_zero_one_mem_adjointWeightSpace k)⟩
        (Multiplicative.ofAdd χ) = Multiplicative.ofAdd (-χ) := by
  refine ((isSl2Triple_tangentLieEquivSl_symm_single
    k).normalizerCharacterHom_splitMaximalTorus_weylPoint
      (T := splitMaximalTorus k 1) (cocharacter_splitMaximalTorus_eq k)
      (cotangentLinearEquiv_symm_single_zero_one_mem_adjointWeightSpace k) χ).trans ?_
  congr 1
  refine Finsupp.ext fun ⟨i⟩ ↦ ?_
  fin_cases i
  simp
  ring

end TauCeti.SpecialLinear

namespace TauCeti.GeneralLinear

/-- **The standard triple of `GL₂`**, the image of the standard triple of `SL₂`. -/
theorem isSl2Triple_derivationCompLieHom_coordinateMap [Nontrivial R] :
    IsSl2Triple
      (derivationCompLieHom (B := R) (SpecialLinear.coordinateMap R 2).hom
        ((SpecialLinear.tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.singleSubSingle 0 1 1)))
      (derivationCompLieHom (B := R) (SpecialLinear.coordinateMap R 2).hom
        ((SpecialLinear.tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1)))
      (derivationCompLieHom (B := R) (SpecialLinear.coordinateMap R 2).hom
        ((SpecialLinear.tangentLieEquivSl (R := R) (B := R) 2).symm
          (LieAlgebra.SpecialLinear.single 1 0 one_ne_zero 1))) :=
  (SpecialLinear.isSl2Triple_tangentLieEquivSl_symm_single R).map _ <|
    (map_ne_zero_iff _ (derivationCompLieHom_injective_of_surjective _
      (CommHopfAlgCat.mkQuotient_surjective _ _))).mpr
        (SpecialLinear.isSl2Triple_tangentLieEquivSl_symm_single R).h_ne_zero

/-- The cocharacter `(1, -1)` of the diagonal torus of `GL₂` restricts to the coroot of `SL₂`. -/
private theorem evalAddMonoidHom_sub_single (i : Fin 2) :
    (FunLike.evalAddMonoidHom (ULift.{u} (Fin 2) →₀ ℤ) (ULift.up 0) -
        FunLike.evalAddMonoidHom (ULift.{u} (Fin 2) →₀ ℤ) (ULift.up 1))
          (Finsupp.single (ULift.up i) 1) =
      FunLike.evalAddMonoidHom (ULift.{u} (Fin 1) →₀ ℤ) (ULift.up 0)
        (Finsupp.equivFunOnFinite.symm (SpecialLinear.diagonalTorusWeight 1 i)) := by
  fin_cases i <;> simp

/-- The cocharacter of the standard triple of `GL₂` is the cocharacter `(1, -1)` of the diagonal
torus. -/
theorem cocharacter_splitMaximalTorus_eq :
    (splitMaximalTorus k 2).coordinateMap.hom.cocharacter
        (FunLike.evalAddMonoidHom (ULift.{u} (Fin 2) →₀ ℤ) (ULift.up 0) -
          FunLike.evalAddMonoidHom (ULift.{u} (Fin 2) →₀ ℤ) (ULift.up 1)).toMultiplicative =
      (isSl2Triple_derivationCompLieHom_coordinateMap k).cocharacter := by
  have h1 := (SpecialLinear.isSl2Triple_tangentLieEquivSl_symm_single k).cocharacter_map
    (SpecialLinear.coordinateMap k 2) (isSl2Triple_derivationCompLieHom_coordinateMap k).h_ne_zero
  refine Eq.trans ?_ h1.symm
  rw [SpecialLinear.cocharacter_isSl2Triple_tangentLieEquivSl_symm_single,
    SpecialLinear.simpleCorootCocharacter_def, splitMaximalTorus_coordinateMap]
  -- Both sides send a generic matrix entry off the diagonal to zero, and the two diagonal
  -- entries to `T` and `T⁻¹`.
  apply coordinateHopfAlgebra_bialgHom_ext k 2
  intro i j
  have hX := DFunLike.congr_fun (congrArg CommHopfAlgCat.Hom.hom
    (SpecialLinear.coordinateMap_comp_diagonalTorusCoordinateMap.{u} 1 k))
      (coordinateHopfAlgebraAlgEquiv k 2 (coordinateRingMap k 2 (MvPolynomial.X (i, j))))
  rw [CommHopfAlgCat.hom_comp, BialgHom.comp_apply, weightTorusCoordinateMap_X] at hX
  rw [← BialgHom.cocharacter_id_comp, BialgHom.comp_apply, diagonalTorusCoordinateMap_X,
    ← BialgHom.cocharacter_id_comp (SpecialLinear.diagonalTorusCoordinateMap 1 k).hom,
    BialgHom.comp_apply, BialgHom.comp_apply, hX]
  split_ifs with hij
  · rw [BialgHom.cocharacter_id_single, BialgHom.cocharacter_id_single]
    exact congrArg (fun n : ℤ ↦ (AddMonoidAlgebra.single n (1 : k) : LaurentPolynomial k))
      (evalAddMonoidHom_sub_single i)
  · rw [map_zero, map_zero]

/-- The vector `E₀₁` of `Lie(GL₂)` has weight `ε₀ - ε₁` for the diagonal torus. -/
theorem cotangentLinearEquiv_symm_single_zero_one_mem_adjointWeightSpace :
    (Derivation.cotangentLinearEquiv (B := R)).symm
        (derivationCompLieHom (B := R) (SpecialLinear.coordinateMap R 2).hom
          ((SpecialLinear.tangentLieEquivSl (R := R) (B := R) 2).symm
            (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1))) ∈
      Derivation.adjointWeightSpace (splitMaximalTorus R 2).coordinateMap.hom
        (Multiplicative.ofAdd (diagonalRoot 0 1)) := by
  rw [splitMaximalTorus_coordinateMap]
  exact cotangentLinearEquiv_symm_single_mem_adjointWeightSpace zero_ne_one

/-- The reflection in the root `ε₀ - ε₁` of `GL₂` exchanges the two coordinates. -/
private theorem sub_smul_diagonalRoot (χ : ULift.{u} (Fin 2) →₀ ℤ) :
    χ - (χ (ULift.up 0) - χ (ULift.up 1)) • diagonalRoot 0 1 =
      Finsupp.equivMapDomain (Equiv.ulift.{u}.symm.permCongr (Equiv.swap 0 1)) χ := by
  refine Finsupp.ext fun ⟨i⟩ ↦ ?_
  rw [Finsupp.equivMapDomain_apply, sub_apply, smul_apply, diagonalRoot_apply]
  fin_cases i <;> simp [Equiv.permCongr_def]

/-- **The Weyl point of the standard triple of `GL₂` exchanges the two coordinates** of the
character lattice of the diagonal torus. -/
theorem normalizerCharacterHom_weylPoint_eq_characterRelabel :
    BialgHom.normalizerCharacterHom (splitMaximalTorus k 2).coordinateMap.hom
        (splitMaximalTorus k 2).surjective
        ⟨(isSl2Triple_derivationCompLieHom_coordinateMap k).weylPoint,
          (isSl2Triple_derivationCompLieHom_coordinateMap k).weylPoint_mem_normalizerPoints
            (splitMaximalTorus k 2).surjective (cocharacter_splitMaximalTorus_eq k)
            (cotangentLinearEquiv_symm_single_zero_one_mem_adjointWeightSpace k)⟩ =
      SplitTorus.characterRelabel (Equiv.ulift.{u}.symm.permCongr (Equiv.swap 0 1)) := by
  refine MulEquiv.ext fun χ ↦ ?_
  refine ((isSl2Triple_derivationCompLieHom_coordinateMap
    k).normalizerCharacterHom_splitMaximalTorus_weylPoint
      (T := splitMaximalTorus k 2) (cocharacter_splitMaximalTorus_eq k)
      (cotangentLinearEquiv_symm_single_zero_one_mem_adjointWeightSpace k) χ.toAdd).trans ?_
  exact (congrArg Multiplicative.ofAdd (sub_smul_diagonalRoot χ.toAdd)).trans
    (SplitTorus.characterRelabel_apply _ χ).symm

/-- Exchanging the coordinates fixes the character `ε₀ + ε₁`. -/
private theorem equivMapDomain_swap_single_add_single :
    Finsupp.equivMapDomain (Equiv.ulift.{u}.symm.permCongr (Equiv.swap (0 : Fin 2) 1))
        (Finsupp.single (ULift.up 0) (1 : ℤ) + Finsupp.single (ULift.up 1) 1) =
      Finsupp.single (ULift.up 0) 1 + Finsupp.single (ULift.up 1) 1 := by
  refine Finsupp.ext fun ⟨i⟩ ↦ ?_
  rw [Finsupp.equivMapDomain_apply]
  fin_cases i <;> simp [Equiv.permCongr_def]

/-- **The Weyl point of the standard triple of `GL₂` fixes the determinant**, which is the character
`ε₀ + ε₁` of the diagonal torus by `splitMaximalTorus_coordinateMap_determinantGroupLike` and
`Fin.sum_univ_two`. -/
theorem normalizerCharacterHom_weylPoint_determinant :
    BialgHom.normalizerCharacterHom (splitMaximalTorus k 2).coordinateMap.hom
        (splitMaximalTorus k 2).surjective
        ⟨(isSl2Triple_derivationCompLieHom_coordinateMap k).weylPoint,
          (isSl2Triple_derivationCompLieHom_coordinateMap k).weylPoint_mem_normalizerPoints
            (splitMaximalTorus k 2).surjective (cocharacter_splitMaximalTorus_eq k)
            (cotangentLinearEquiv_symm_single_zero_one_mem_adjointWeightSpace k)⟩
        (Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1 + Finsupp.single (ULift.up 1) 1)) =
      Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1 + Finsupp.single (ULift.up 1) 1) := by
  rw [normalizerCharacterHom_weylPoint_eq_characterRelabel]
  exact (SplitTorus.characterRelabel_ofAdd _ _).trans
    (congrArg Multiplicative.ofAdd equivMapDomain_swap_single_add_single)

end TauCeti.GeneralLinear
