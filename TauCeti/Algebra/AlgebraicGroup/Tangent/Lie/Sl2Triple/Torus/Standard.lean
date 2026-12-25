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
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Adjoint.Comodule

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
  have hE := rootVector_mem_adjointWeightSpace (R := R) p
  rwa [rootVector_def] at hE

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
  simp [mul_two]

end TauCeti.SpecialLinear

namespace TauCeti.GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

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
  have hE : matrixUnitTangent (k := R) (0 : Fin 2) 1 =
      (Derivation.cotangentLinearEquiv (B := R)).symm
        (derivationCompLieHom (B := R) (SpecialLinear.coordinateMap R 2).hom
          ((SpecialLinear.tangentLieEquivSl (R := R) (B := R) 2).symm
            (LieAlgebra.SpecialLinear.single 0 1 zero_ne_one 1))) := by
    apply cotangentDualMatrixEquiv.injective
    rw [cotangentDualMatrixEquiv_matrixUnitTangent, cotangentDualMatrixEquiv_apply,
      LinearEquiv.apply_symm_apply,
      SpecialLinear.derivationCompLieHom_coordinateMap_tangentLieEquivSl_symm,
      ← tangentLieEquivMatrix_apply, LieEquiv.apply_symm_apply,
      LieAlgebra.SpecialLinear.val_single]
  rw [splitMaximalTorus_coordinateMap, ← hE]
  exact (ofAdd_diagonalRoot (0 : Fin 2) 1).symm ▸ matrixUnitTangent_mem_adjointWeightSpace 0 1

/-- The reflection in the root `ε₀ - ε₁` of `GL₂` exchanges the two coordinates. -/
private theorem sub_smul_diagonalRoot (χ : ULift.{u} (Fin 2) →₀ ℤ) :
    χ - (χ (ULift.up 0) - χ (ULift.up 1)) • diagonalRoot 0 1 =
      Finsupp.equivMapDomain (Equiv.ulift.{u}.symm.permCongr (Equiv.swap 0 1)) χ := by
  let p : DiagonalRootIndex.{u} 2 := ⟨(ULift.up 0, ULift.up 1), by simp⟩
  refine Finsupp.ext fun a ↦ ?_
  have h := diagonalRootDatum_reflection_apply p χ a
  rw [RootPairing.reflection_apply, diagonalRootDatum_coroot'_apply, diagonalRootDatum_root] at h
  rw [h, Finsupp.equivMapDomain_apply, Equiv.permCongr_def, Equiv.symm_trans_swap_trans,
    Equiv.symm_swap]
  simp only [p, Equiv.ulift_symm_apply]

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

/-- **The Weyl point of the standard triple of `GL₂` fixes the determinant character** `ε₀ + ε₁` of
the diagonal torus. -/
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
  refine (map_mul _ (Multiplicative.ofAdd (Finsupp.single (ULift.up 0) 1))
    (Multiplicative.ofAdd (Finsupp.single (ULift.up 1) 1))).trans ?_
  rw [SplitTorus.characterRelabel_ofAdd_single, SplitTorus.characterRelabel_ofAdd_single, mul_comm]
  simp only [Equiv.permCongr_def, Equiv.trans_apply, Equiv.symm_symm, Equiv.ulift_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right]
  exact (ofAdd_add _ _).symm

end TauCeti.GeneralLinear
