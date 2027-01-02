/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix
public import TauCeti.LinearAlgebra.Matrix.Compound
import TauCeti.LinearAlgebra.ExteriorPower.Determinant

/-!
# The exterior power homomorphisms between general linear groups

The `k`-th exterior power of the standard representation of `GLₙ` over a commutative ring `R` is a
homomorphism `GLₙ → GLₘ` of group schemes, once the `k`-element subsets of the coordinates, which
index the basis of the exterior power, are listed by a bijection
`e : Set.powersetCard (Fin n) k ≃ Fin m`. On coordinate rings it sends the generic matrix of `GLₘ`
to the compound matrix of `k × k` minors of the generic matrix of `GLₙ`. Over every commutative
`R`-algebra it sends an invertible matrix `g` to its compound matrix `Matrix.compound g k`, with
rows and columns listed by `e`. The case `GL₄ → GL₆` is the exterior square `k = 2`.

## Main definitions

* `TauCeti.GeneralLinear.exteriorPowerBialgHom`: the exterior power `GLₙ → GLₘ`, as a morphism of
  coordinate Hopf algebras.

## Main results

* `TauCeti.GeneralLinear.map_genericMatrix_exteriorPowerBialgHom`: the image of the generic matrix.
* `TauCeti.GeneralLinear.coe_matrixHom_exteriorPowerBialgHom`: its values on invertible matrices.
* `TauCeti.GeneralLinear.exteriorPowerBialgHom_ofSingleton_symm`,
  `TauCeti.GeneralLinear.exteriorPowerBialgHom_zero`: in degree `1` it is the identity, in degree
  `0` it is trivial.
* `TauCeti.GeneralLinear.exteriorPowerBialgHom_self`: in degree `n` it is the determinant.
* `TauCeti.GeneralLinear.mapGroupLike_exteriorPowerBialgHom_determinantGroupLike`: its determinant
  is `det ^ (n - 1).choose (k - 1)` for `k ≠ 0`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.
-/

public section

open Matrix

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] {k m n : ℕ} (e : Set.powersetCard (Fin n) k ≃ Fin m)

/-- **The exterior power homomorphism** `GLₙ → GLₘ` of degree `k`, as a morphism of coordinate Hopf
algebras. The bijection `e` lists the `k`-element subsets of the coordinates, which index the basis
of the `k`-th exterior power of the standard representation. -/
noncomputable def exteriorPowerBialgHom :
    coordinateHopfAlgebra R m →ₐc[R] coordinateHopfAlgebra R n :=
  coordinateBialgHomOfMultiplicative R m (reindex e e ((genericMatrix R n).compound k))
    (by simp only [reindex_apply, ← submatrix_map, ← compound_map, map_comul_genericMatrix,
      compound_mul, submatrix_mul_equiv])
    (by rw [reindex_apply, ← submatrix_map, ← compound_map, map_counit_genericMatrix,
      compound_one, submatrix_one_equiv])

/-- The exterior power homomorphism sends the generic matrix of `GLₘ` to the compound matrix of
the generic matrix of `GLₙ`. -/
@[simp]
theorem map_genericMatrix_exteriorPowerBialgHom :
    (genericMatrix R m).map (exteriorPowerBialgHom R e) =
      reindex e e ((genericMatrix R n).compound k) :=
  map_genericMatrix_coordinateBialgHomOfMultiplicative ..

/-- **The exterior power homomorphism on invertible matrices** is the compound matrix of `k × k`
minors. -/
@[simp]
theorem coe_matrixHom_exteriorPowerBialgHom {A : Type v} [CommRing A] [Algebra R A]
    (g : GL (Fin n) A) :
    (matrixHom (exteriorPowerBialgHom R e) A g : Matrix (Fin m) (Fin m) A) =
      reindex e e (g.val.compound k) := by
  have h : (matrixHom (exteriorPowerBialgHom R e) A g : Matrix (Fin m) (Fin m) A) =
      ((genericMatrix R m).map (exteriorPowerBialgHom R e)).map
        (generalLinearToPoint (R := R) n g).ofConv := by
    ext i j
    rw [matrixHom_apply_apply, map_apply, map_apply, genericMatrix_apply]
  rw [h, map_genericMatrix_exteriorPowerBialgHom, reindex_apply, ← submatrix_map,
    ← compound_map, map_genericMatrix_generalLinearToPoint, ← reindex_apply]

/-- The first exterior power, with the singletons listed as the coordinates, is the
identity of `GLₙ`. -/
@[simp]
theorem exteriorPowerBialgHom_ofSingleton_symm :
    exteriorPowerBialgHom R (Set.powersetCard.ofSingleton (α := Fin n)).symm =
      BialgHom.id R (coordinateHopfAlgebra R n) :=
  BialgHom.coe_toAlgHom_injective <| coordinateHopfAlgebra_algHom_ext_of_map_genericMatrix R n <| by
    rw [BialgHom.coe_toAlgHom, map_genericMatrix_exteriorPowerBialgHom,
      reindex_ofSingleton_symm_compound]
    ext i j
    simp

/-- The zeroth exterior power is the trivial homomorphism `GLₙ → GL₁`. -/
theorem exteriorPowerBialgHom_zero (e : Set.powersetCard (Fin n) 0 ≃ Fin m) :
    exteriorPowerBialgHom R e =
      (Bialgebra.unitBialgHom R (coordinateHopfAlgebra R n)).comp
        (Bialgebra.counitBialgHom R (coordinateHopfAlgebra R m)) :=
  BialgHom.coe_toAlgHom_injective <| coordinateHopfAlgebra_algHom_ext_of_map_genericMatrix R m <| by
    rw [BialgHom.coe_toAlgHom, map_genericMatrix_exteriorPowerBialgHom, compound_zero_right,
      reindex_apply, submatrix_one_equiv]
    ext i j
    have h := congrFun₂ (map_counit_genericMatrix R m) i j
    rw [map_apply, Bialgebra.counitAlgHom_apply] at h
    rw [map_apply, BialgHom.coe_toAlgHom, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, h,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

/-- **The determinant of the exterior power of degree `k ≠ 0`** of the standard representation of
`GLₙ` is `det ^ (n - 1).choose (k - 1)`. -/
@[simp]
theorem mapGroupLike_exteriorPowerBialgHom_determinantGroupLike (hk : k ≠ 0) :
    (exteriorPowerBialgHom R e).mapGroupLike (determinantGroupLike R m) =
      determinantGroupLike R n ^ (n - 1).choose (k - 1) :=
  GroupLike.val_injective <| by
    rw [val_mapGroupLike_determinantGroupLike, map_genericMatrix_exteriorPowerBialgHom,
      det_reindex_self, det_compound _ (Nat.pos_of_ne_zero hk), Fintype.card_fin,
      det_genericMatrix, GroupLike.val_pow]

/-- **The top exterior power is the determinant** `GLₙ → GL₁`. -/
theorem exteriorPowerBialgHom_self (e : Set.powersetCard (Fin n) n ≃ Fin 1) :
    exteriorPowerBialgHom R e = coordinateBialgHomOfGroupLike R (determinantGroupLike R n) := by
  rw [← coordinateBialgHomOfGroupLike_mapGroupLike R (exteriorPowerBialgHom R e)]
  refine congrArg _ (GroupLike.val_injective ?_)
  have := e.unique
  rw [val_mapGroupLike_determinantGroupLike, map_genericMatrix_exteriorPowerBialgHom,
    det_reindex_self, compound_self_fin, det_genericMatrix, det_smul, det_one, mul_one,
    Fintype.card_unique, pow_one]

end TauCeti.GeneralLinear
