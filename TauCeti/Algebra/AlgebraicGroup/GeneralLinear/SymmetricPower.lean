/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MatrixHom
public import TauCeti.LinearAlgebra.SymmetricPower.Matrix
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MultiplicativeMatrix

/-!
# The symmetric power homomorphisms between general linear groups

The `k`-th symmetric power of the standard representation of `GLₙ` over a commutative ring `R` is a
homomorphism `GLₙ → GLₘ` of group schemes, once the monomials of degree `k` in `n` variables are
listed by a bijection `e : Sym (Fin n) k ≃ Fin m`. On coordinate rings it sends the generic matrix
of `GLₘ` to the symmetric power of the generic matrix of `GLₙ`. Over every commutative `R`-algebra
it sends an invertible matrix `g` to its symmetric power `Matrix.symmetricPower g k`, with rows and
columns listed by `e`.

## Main definitions

* `TauCeti.GeneralLinear.symmetricPowerBialgHom`: the symmetric power `GLₙ → GLₘ`, as a morphism of
  coordinate Hopf algebras.

## Main results

* `TauCeti.GeneralLinear.map_genericMatrix_symmetricPowerBialgHom`: the image of the generic matrix.
* `TauCeti.GeneralLinear.coe_matrixHom_symmetricPowerBialgHom`: its values on invertible matrices.
* `TauCeti.GeneralLinear.symmetricPowerBialgHom_oneEquiv_symm`,
  `TauCeti.GeneralLinear.symmetricPowerBialgHom_zero`: in degree `1` it is the identity, in degree
  `0` it is trivial.
* `TauCeti.GeneralLinear.mapGroupLike_symmetricPowerBialgHom_determinantGroupLike`: its determinant
  is `det ^ (n + k - 1).choose n`.

## References

* J. S. Milne, *Algebraic Groups* (2017), §4.
-/

public section

open Matrix

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) [CommRing R] {k m n : ℕ} (e : Sym (Fin n) k ≃ Fin m)

/-- **The symmetric power homomorphism** `GLₙ → GLₘ` of degree `k`, as a morphism of coordinate Hopf
algebras. The bijection `e` lists the monomials of degree `k`, which form the basis of the `k`-th
symmetric power of the standard representation. -/
noncomputable def symmetricPowerBialgHom :
    coordinateHopfAlgebra R m →ₐc[R] coordinateHopfAlgebra R n :=
  coordinateBialgHomOfMultiplicative R m (reindex e e ((genericMatrix R n).symmetricPower k))
    (by simp only [reindex_apply, ← submatrix_map, ← symmetricPower_map, map_comul_genericMatrix,
      symmetricPower_mul, submatrix_mul_equiv])
    (by rw [reindex_apply, ← submatrix_map, ← symmetricPower_map, map_counit_genericMatrix,
      symmetricPower_one, submatrix_one_equiv])

/-- The symmetric power homomorphism sends the generic matrix of `GLₘ` to the symmetric power of the
generic matrix of `GLₙ`. -/
@[simp]
theorem map_genericMatrix_symmetricPowerBialgHom :
    (genericMatrix R m).map (symmetricPowerBialgHom R e) =
      reindex e e ((genericMatrix R n).symmetricPower k) :=
  map_genericMatrix_coordinateBialgHomOfMultiplicative ..

/-- **The symmetric power homomorphism on invertible matrices** is the symmetric power of
matrices. -/
@[simp]
theorem coe_matrixHom_symmetricPowerBialgHom {A : Type v} [CommRing A] [Algebra R A]
    (g : GL (Fin n) A) :
    (matrixHom (symmetricPowerBialgHom R e) A g : Matrix (Fin m) (Fin m) A) =
      reindex e e (g.val.symmetricPower k) := by
  have h : (matrixHom (symmetricPowerBialgHom R e) A g : Matrix (Fin m) (Fin m) A) =
      ((genericMatrix R m).map (symmetricPowerBialgHom R e)).map
        (generalLinearToPoint (R := R) n g).ofConv := by
    ext i j
    rw [matrixHom_apply_apply, map_apply, map_apply, genericMatrix_apply]
  rw [h, map_genericMatrix_symmetricPowerBialgHom, reindex_apply, ← submatrix_map,
    ← symmetricPower_map, map_genericMatrix_generalLinearToPoint, ← reindex_apply]

/-- The first symmetric power, with the monomials of degree one listed as the coordinates, is the
identity of `GLₙ`. -/
@[simp]
theorem symmetricPowerBialgHom_oneEquiv_symm :
    symmetricPowerBialgHom R (Sym.oneEquiv.symm : Sym (Fin n) 1 ≃ Fin n) =
      BialgHom.id R (coordinateHopfAlgebra R n) :=
  BialgHom.coe_toAlgHom_injective <| coordinateHopfAlgebra_algHom_ext_of_map_genericMatrix R n <| by
    rw [BialgHom.coe_toAlgHom, map_genericMatrix_symmetricPowerBialgHom, symmetricPower_one_right]
    ext i j
    rw [reindex_apply, reindex_apply, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
      map_apply, BialgHom.coe_toAlgHom, BialgHom.id_apply]

/-- The zeroth symmetric power is the trivial homomorphism `GLₙ → GL₁`. -/
theorem symmetricPowerBialgHom_zero (e : Sym (Fin n) 0 ≃ Fin m) :
    symmetricPowerBialgHom R e =
      (Bialgebra.unitBialgHom R (coordinateHopfAlgebra R n)).comp
        (Bialgebra.counitBialgHom R (coordinateHopfAlgebra R m)) :=
  BialgHom.coe_toAlgHom_injective <| coordinateHopfAlgebra_algHom_ext_of_map_genericMatrix R m <| by
    rw [BialgHom.coe_toAlgHom, map_genericMatrix_symmetricPowerBialgHom, symmetricPower_zero_right,
      reindex_apply, submatrix_one_equiv]
    ext i j
    have h := congrFun₂ (map_counit_genericMatrix R m) i j
    rw [map_apply, Bialgebra.counitAlgHom_apply] at h
    rw [map_apply, BialgHom.coe_toAlgHom, BialgHom.comp_apply, Bialgebra.counitBialgHom_apply, h,
      Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

/-- **The determinant of the symmetric power of degree `k`** of the standard representation of `GLₙ`
is `det ^ (n + k - 1).choose n`. -/
@[simp]
theorem mapGroupLike_symmetricPowerBialgHom_determinantGroupLike :
    (symmetricPowerBialgHom R e).mapGroupLike (determinantGroupLike R m) =
      determinantGroupLike R n ^ (n + k - 1).choose n :=
  GroupLike.val_injective <| by
    rw [val_mapGroupLike_determinantGroupLike, map_genericMatrix_symmetricPowerBialgHom,
      det_reindex_self, det_symmetricPower, Fintype.card_fin, det_genericMatrix, GroupLike.val_pow]

end TauCeti.GeneralLinear
