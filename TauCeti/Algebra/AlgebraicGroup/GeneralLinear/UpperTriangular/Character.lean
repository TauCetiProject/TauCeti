/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CharacterValue
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Character
public import TauCeti.Algebra.Coalgebra.Comodule.Induced.LeftRegular

/-!
# The diagonal characters of the upper-triangular subgroup of `GLₙ`

Let `B ⊆ GLₙ` be the closed subgroup scheme of upper-triangular matrices, over a commutative ring
`R`. The `i`-th diagonal entry is a character of `B`: restricted to `B`, the generic matrix is
upper triangular, so in `Δ xᵢᵢ = ∑ₗ xᵢₗ ⊗ xₗᵢ` only the term `xᵢᵢ ⊗ xᵢᵢ` survives. This file
records these characters as group-like elements of the coordinate Hopf algebra of `B`, together
with their monomials: an integer vector `d` gives the character
`b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` (`TauCeti.GeneralLinear.UpperTriangular.weightGroupLike`). The determinant of
`GLₙ` restricts to the character of the constant vector `1`.

A function `f` on `GLₙ` has right weight `χ` for a character `χ` of `B` when
`f(g b) = χ(b) f(g)` (`GroupLike.rightWeightSubcomodule`). In terms of matrices, such a function
satisfies `f(g b) = f(g) χ(b)` for every invertible matrix `g` and every invertible
upper-triangular matrix `b` with entries in a commutative `R`-algebra
(`TauCeti.GeneralLinear.UpperTriangular.ofConv_mul_of_mem_rightWeightSubcomodule`).

## Main declarations

* `TauCeti.GeneralLinear.UpperTriangular.diagonalGroupLike`: the `i`-th diagonal entry, as a
  group-like element of the coordinate Hopf algebra of the upper-triangular subgroup.
* `TauCeti.GeneralLinear.UpperTriangular.weightGroupLike`: the character
  `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of an integer vector `d`.
* `TauCeti.GeneralLinear.UpperTriangular.characterValue_weightGroupLike`: its value at a point of
  the subgroup is the product of the powers of the diagonal entries of the matrix of the point.
* `TauCeti.GeneralLinear.UpperTriangular.mapGroupLike_determinantGroupLike`: the determinant
  restricts to the character of the constant vector `1`.
* `mul_determinantGroupLike_zpow_mem_rightWeightSubcomodule_iff`, in the same namespace:
  multiplying a function by `det ^ m` shifts its right weight by the constant vector `m`.

## References

* J. S. Milne, *Algebraic Groups* (2017), Example 21.2 and Definition 22.21.
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., II.1.8 and II.1.18.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear.UpperTriangular

universe u w

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Restricted to the upper-triangular subgroup of `GLₙ`, the generic matrix is upper
triangular. -/
theorem isUpperTriangular_map_coordinateMap_genericMatrix :
    ((genericMatrix R n).map (coordinateMap R n).hom).IsUpperTriangular := fun i j hij ↦
  blockTriangular_map_weightParabolicCoordinateMap_genericMatrix R (weights n)
    (OrderDual.toDual_lt_toDual.mpr ((weights_lt_weights_iff n i j).mpr hij))

/-- The `i`-th diagonal character of the upper-triangular subgroup of `GLₙ`: the image of the
generic diagonal entry `xᵢᵢ` in the coordinate Hopf algebra of the subgroup, where it is
group-like. On points it sends an upper-triangular matrix to its `i`-th diagonal entry. It is
the diagonal character `TauCeti.GeneralLinear.weightParabolicDiagonalGroupLike` of the weight
parabolic of the strictly decreasing ranking. -/
noncomputable def diagonalGroupLike (i : Fin n) : GroupLike R (coordinateHopfAlgebra R n) :=
  weightParabolicDiagonalGroupLike R (weights_injective n) i

/-- The `i`-th diagonal character is the image of the generic diagonal entry `xᵢᵢ`. -/
@[simp]
theorem val_diagonalGroupLike (i : Fin n) :
    (diagonalGroupLike R n i : coordinateHopfAlgebra R n) =
      (coordinateMap R n).hom (genericMatrix R n i i) :=
  val_weightParabolicDiagonalGroupLike R (weights_injective n) i

/-- **The diagonal characters on points.** The value of the `i`-th diagonal character at a point
of the upper-triangular subgroup of `GLₙ` is the `i`-th diagonal entry of the matrix of the
point. -/
@[simp]
theorem characterValue_diagonalGroupLike {A : Type w} [CommRing A] [Algebra R A] (i : Fin n)
    (h : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    (diagonalGroupLike R n i).characterValue A h =
      UpperTriangularGroup.diag (pointsMulEquiv R n (A := A) h) i := by
  refine Units.ext ?_
  -- Pass to the matrix of the underlying point of `GLₙ`, whose entries are values of the point:
  -- both sides are then the value of `h` at the image of `xᵢᵢ`.
  rw [UpperTriangularGroup.diag_apply_val, ← pointsMulEquiv_coe, pointToGeneralLinear_apply,
    CommHopfAlgCat.quotientPointsHom_apply_apply]
  simp [coordinateMap_def]

/-- The character `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` of the upper-triangular subgroup of `GLₙ` attached to an
integer vector `d`: the product of the powers `χᵢ ^ dᵢ` of the diagonal characters. -/
noncomputable def weightGroupLike (d : Fin n → ℤ) : GroupLike R (coordinateHopfAlgebra R n) :=
  weightParabolicWeightGroupLike R (weights_injective n) d

/-- The character of an integer vector `d` on the upper-triangular subgroup of `GLₙ` is its
character `TauCeti.GeneralLinear.weightParabolicWeightGroupLike` on the weight parabolic of the
strictly decreasing ranking. -/
theorem weightGroupLike_eq_weightParabolicWeightGroupLike (d : Fin n → ℤ) :
    weightGroupLike R n d = weightParabolicWeightGroupLike R (weights_injective n) d :=
  (rfl)

/-- The character of an integer vector `d` is the product of the powers `χᵢ ^ dᵢ` of the diagonal
characters. -/
theorem weightGroupLike_def (d : Fin n → ℤ) :
    weightGroupLike R n d = ∏ i, diagonalGroupLike R n i ^ d i :=
  weightParabolicWeightGroupLike_def R (weights_injective n) d

/-- The character of the zero vector is trivial. -/
@[simp]
theorem weightGroupLike_zero : weightGroupLike R n 0 = 1 :=
  weightParabolicWeightGroupLike_zero R (weights_injective n)

/-- The character of a sum of integer vectors is the product of their characters. -/
theorem weightGroupLike_add (d e : Fin n → ℤ) :
    weightGroupLike R n (d + e) = weightGroupLike R n d * weightGroupLike R n e :=
  weightParabolicWeightGroupLike_add R (weights_injective n) d e

/-- The character of the opposite of an integer vector is the inverse of its character. -/
theorem weightGroupLike_neg (d : Fin n → ℤ) :
    weightGroupLike R n (-d) = (weightGroupLike R n d)⁻¹ :=
  weightParabolicWeightGroupLike_neg R (weights_injective n) d

/-- The character of an integer multiple of an integer vector is the power of its character. -/
theorem weightGroupLike_zsmul (m : ℤ) (d : Fin n → ℤ) :
    weightGroupLike R n (m • d) = weightGroupLike R n d ^ m :=
  weightParabolicWeightGroupLike_zsmul R (weights_injective n) m d

/-- The character of the vector with the single nonzero entry `k`, at the index `i`, is the
power `χᵢ ^ k` of the `i`-th diagonal character. -/
theorem weightGroupLike_single (i : Fin n) (k : ℤ) :
    weightGroupLike R n (Pi.single i k) = diagonalGroupLike R n i ^ k :=
  weightParabolicWeightGroupLike_single R (weights_injective n) i k

/-- The character of a vector `e` of natural numbers is the image of the monomial
`∏ᵢ xᵢᵢ ^ eᵢ` in the diagonal entries of the generic matrix. -/
theorem val_weightGroupLike_natCast (e : Fin n → ℕ) :
    (weightGroupLike R n (fun i ↦ (e i : ℤ)) : coordinateHopfAlgebra R n) =
      ∏ i, (coordinateMap R n).hom (genericMatrix R n i i) ^ e i :=
  val_weightParabolicWeightGroupLike_natCast R (weights_injective n) e

/-- **The characters `b ↦ ∏ᵢ bᵢᵢ ^ dᵢ` on points.** The value of the character of an integer
vector `d` at a point of the upper-triangular subgroup of `GLₙ` is the product of the powers
`bᵢᵢ ^ dᵢ` of the diagonal entries of the matrix `b` of the point. -/
@[simp]
theorem characterValue_weightGroupLike {A : Type w} [CommRing A] [Algebra R A] (d : Fin n → ℤ)
    (h : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    (weightGroupLike R n d).characterValue A h =
      ∏ i, UpperTriangularGroup.diag (pointsMulEquiv R n (A := A) h) i ^ d i := by
  rw [weightGroupLike_def, GroupLike.characterValue_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [GroupLike.characterValue_zpow, characterValue_diagonalGroupLike]

/-- For a vector `e` of natural numbers, the value of its character at a point of the
upper-triangular subgroup of `GLₙ` is the monomial `∏ᵢ bᵢᵢ ^ eᵢ` in the diagonal entries of the
matrix `b` of the point. -/
theorem val_characterValue_weightGroupLike_natCast {A : Type w} [CommRing A] [Algebra R A]
    (e : Fin n → ℕ)
    (h : HopfAlgebra.points (R := R) (H := coordinateHopfAlgebra R n) (CommAlgCat.of R A)) :
    ((weightGroupLike R n fun i ↦ (e i : ℤ)).characterValue A h : A) =
      ∏ i, ((pointsMulEquiv R n (A := A) h : GL (Fin n) A) : Matrix (Fin n) (Fin n) A) i i ^
        e i := by
  rw [characterValue_weightGroupLike, Units.coe_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- **The determinant restricts to the product of the diagonal characters**: on the
upper-triangular subgroup of `GLₙ` the determinant is the character `b ↦ ∏ᵢ bᵢᵢ` of the constant
vector `1`. -/
theorem mapGroupLike_determinantGroupLike :
    (coordinateMap R n).hom.mapGroupLike (determinantGroupLike R n) = weightGroupLike R n 1 :=
  mapGroupLike_weightParabolicCoordinateMap_determinantGroupLike R (weights_injective n)

variable {R n} in
/-- **Twisting by the determinant.** Multiplying a function on `GLₙ` by the power `det ^ m` of
the determinant, for an integer `m`, shifts its right weight for the upper-triangular subgroup by
the constant vector `m`. -/
theorem mul_determinantGroupLike_zpow_mem_rightWeightSubcomodule_iff (d : Fin n → ℤ) (m : ℤ)
    {f : GeneralLinear.coordinateHopfAlgebra R n} :
    f * ((determinantGroupLike R n ^ m : GroupLike R (GeneralLinear.coordinateHopfAlgebra R n)) :
        GeneralLinear.coordinateHopfAlgebra R n) ∈
        (weightGroupLike R n fun i ↦ d i + m).rightWeightSubcomodule (coordinateMap R n).hom ↔
      f ∈ (weightGroupLike R n d).rightWeightSubcomodule (coordinateMap R n).hom := by
  have h : weightGroupLike R n (fun i ↦ d i + m) = weightGroupLike R n d *
      (coordinateMap R n).hom.mapGroupLike (determinantGroupLike R n ^ m) :=
    weightParabolicWeightGroupLike_add_const R (weights_injective n) d m
  rw [h]
  exact GroupLike.mul_val_mem_rightWeightSubcomodule_iff _

variable {R n}

/-- **Functions of a right weight on matrices.** A function `f` on `GLₙ` of right weight `χ`, for
a character `χ` of the upper-triangular subgroup, satisfies `f(g b) = f(g) χ(b)` for every point
`g` of `GLₙ` and every invertible upper-triangular matrix `b`, with values in a commutative
`R`-algebra. -/
theorem ofConv_mul_of_mem_rightWeightSubcomodule {χ : GroupLike R (coordinateHopfAlgebra R n)}
    {f : GeneralLinear.coordinateHopfAlgebra R n}
    (hf : f ∈ χ.rightWeightSubcomodule (coordinateMap R n).hom) {A : Type w} [CommRing A]
    [Algebra R A] (g : WithConv (GeneralLinear.coordinateHopfAlgebra R n →ₐ[R] A))
    (b : upperTriangularGroup (Fin n) A) :
    (g * (GeneralLinear.pointsMulEquiv (R := R) n).symm (b : GL (Fin n) A)).ofConv f =
      g.ofConv f * (χ.characterValue A ((pointsMulEquiv R n (A := A)).symm b) : A) := by
  rw [← quotientPointsHom_pointsMulEquiv_symm, CommHopfAlgCat.quotientPointsHom_apply,
    ← coordinateMap_def, GroupLike.val_characterValue]
  exact GroupLike.ofConv_mul_comp_apply_of_mem_rightWeightSubcomodule hf g _

end TauCeti.GeneralLinear.UpperTriangular
