/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Determinant.Basic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Basic
public import TauCeti.Algebra.AlgebraicGroup.Representation.Coordinate
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix

/-!
# Coordinate morphisms out of `GLₙ` determined by a multiplicative matrix

A square matrix `Y` over a commutative Hopf algebra `S` is **multiplicative** when

```text
Y.map Δ = (Y ⊗ 1) (1 ⊗ Y),   Y.map ε = 1,
```

that is, when each entry comultiplies as `Δ Yᵢⱼ = ∑ₖ Yᵢₖ ⊗ Yₖⱼ` and counits to the corresponding
entry of the identity matrix. The generic matrix satisfies these identities, and transporting it
along a bialgebra morphism preserves them. Conversely, a multiplicative matrix determines a
morphism
of commutative Hopf algebras

```text
O(GLₙ) →ₐc[R] S
```

carrying the generic matrix to `Y`. Contravariantly, a multiplicative matrix over the coordinate
Hopf algebra of an affine group scheme `G` is the same thing as a homomorphism `G → GLₙ`, hence the
same thing as an `n`-dimensional representation of `G`; the conditions say that the matrix is
multiplicative and unital on points, functorially in the value algebra.

The determinant of a multiplicative matrix is automatically invertible — it is a group-like
element of
`S` — so no separate hypothesis is needed to land in `GLₙ` rather than in the matrix monoid.

The matrix-to-comodule construction lives in
`TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.FromMatrix`. This file applies it to obtain
the coordinate morphism. The coordinate algebra of `GLₙ` inverts the determinant, and the entries
of the inverse matrix are received through the antipode, so the target is required to be a Hopf
algebra.

## Main declarations

* `TauCeti.GeneralLinear.coordinateBialgHomOfMultiplicative`: the coordinate morphism of a
  multiplicative matrix, with its evaluation lemmas on the generic entries and their antipodes.
* `TauCeti.GeneralLinear.coordinateBialgHomOfMultiplicative_map_genericMatrix`: reconstructing a
  coordinate morphism from its transported generic matrix returns the original morphism.
* `TauCeti.GeneralLinear.map_comul_map_genericMatrix` and
  `TauCeti.GeneralLinear.map_counit_map_genericMatrix`: the image of the generic matrix under a
  morphism of commutative bialgebras is multiplicative.
* `TauCeti.GeneralLinear.isUnit_det_map_mk_genericMatrix`,
  `TauCeti.GeneralLinear.algHom_ext_of_map_mk_genericMatrix`,
  `TauCeti.GeneralLinear.map_counit_map_mk_genericMatrix`,
  `TauCeti.GeneralLinear.map_comul_map_mk_genericMatrix` and
  `TauCeti.GeneralLinear.map_antipode_map_mk_genericMatrix`: the generic matrix modulo a Hopf ideal
  is the universal matrix of the closed subgroup of `GLₙ` cut out by that ideal.
* `TauCeti.GeneralLinear.coordinateBialgHomOfGroupLike`: the coordinate morphism of a group-like
  element, that is, a character as a homomorphism to `GL₁`. It is inverse to taking the image of the
  determinant (`TauCeti.GeneralLinear.mapGroupLike_coordinateBialgHomOfGroupLike` and
  `TauCeti.GeneralLinear.coordinateBialgHomOfGroupLike_mapGroupLike`), and natural in the group
  (`TauCeti.GeneralLinear.comp_coordinateBialgHomOfGroupLike`).
* `TauCeti.GeneralLinear.coordinateBialgHomOfDiagonal`: the coordinate morphism of a diagonal matrix
  of group-like elements, that is, `n` characters as a homomorphism to the diagonal torus of `GLₙ`,
  with its values on points
  (`TauCeti.GeneralLinear.pointsMulEquiv_mapDomain_coordinateBialgHomOfDiagonal`), its determinant
  (`TauCeti.GeneralLinear.mapGroupLike_coordinateBialgHomOfDiagonal`) and its naturality
  (`TauCeti.GeneralLinear.comp_coordinateBialgHomOfDiagonal`).

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes* (1979), §3.2, where representations of
  an affine group scheme are matched with comodules through their matrix coefficients.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.8.

The standard comodule `TauCeti.GeneralLinear.standardComodule` is obtained by specializing this
construction to the generic matrix.
-/

public section

open Module WithConv
open scoped TensorProduct

namespace TauCeti.GeneralLinear

universe u v

variable (R : Type u) (n : ℕ)


/-! ### The generic matrix transported along a coordinate morphism -/

section Transport

variable [CommRing R] {S : Type v} [Semiring S] [Bialgebra R S] {R n}
variable (φ : coordinateHopfAlgebra R n →ₐc[R] S)

/-- **The comultiplication condition for the generic matrix transported along a morphism of
commutative bialgebras.** The image of the generic matrix under any such morphism is
multiplicative, since the generic matrix is and the morphism respects comultiplication. -/
@[simp] theorem map_comul_map_genericMatrix :
    (genericMatrix R n).map ((Bialgebra.comulAlgHom R S) ∘ φ) =
      ((genericMatrix R n).map φ).map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        ((genericMatrix R n).map φ).map (Algebra.TensorProduct.includeRight (R := R)) :=
  Matrix.map_map.symm.trans
    (Comodule.map_comul_map R (genericMatrix R n) φ (map_comul_genericMatrix R n))

/-- **The counit condition for the generic matrix transported along a morphism of commutative
bialgebras.** -/
@[simp] theorem map_counit_map_genericMatrix :
    (genericMatrix R n).map ((Bialgebra.counitAlgHom R S) ∘ φ) = 1 :=
  Matrix.map_map.symm.trans
    (Comodule.map_counit_map R (genericMatrix R n) φ (map_counit_genericMatrix R n))

end Transport

/-! ### The generic matrix modulo a Hopf ideal

The image of the generic matrix in `O(GLₙ) ⧸ I` is the universal matrix of the closed subgroup of
`GLₙ` cut out by the Hopf ideal `I`. -/

section Quotient

variable [CommRing R] {R n} (I : HopfIdeal R (coordinateHopfAlgebra R n))

/-- The generic matrix modulo a Hopf ideal has invertible determinant. -/
theorem isUnit_det_map_mk_genericMatrix :
    IsUnit ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).det := by
  rw [← AlgHom.mapMatrix_apply, ← AlgHom.map_det]
  exact (isUnit_det_genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)

variable {I} in
/-- Algebra maps out of the quotient of `O(GLₙ)` by a Hopf ideal agree if they agree on the generic
matrix. -/
theorem algHom_ext_of_map_mk_genericMatrix {S : Type*} [Semiring S] [Algebra R S]
    {f g : CommHopfAlgCat.quotient (coordinateHopfAlgebra R n) I →ₐ[R] S}
    (h : ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).map f =
      ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).map g) : f = g := by
  refine Ideal.Quotient.algHom_ext R (coordinateHopfAlgebra_algHom_ext_of_map_genericMatrix R n ?_)
  simpa only [Matrix.map_map, AlgHom.coe_comp] using h

/-- The counit sends the generic matrix modulo a Hopf ideal to the identity. -/
theorem map_counit_map_mk_genericMatrix :
    ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).map
      (Bialgebra.counitAlgHom R (CommHopfAlgCat.quotient (coordinateHopfAlgebra R n) I)) = 1 := by
  rw [Matrix.map_map, ← Bialgebra.Quotient.mkBialgHom_toAlgHom, BialgHom.coe_toAlgHom]
  exact map_counit_map_genericMatrix _

/-- Comultiplication sends the generic matrix modulo a Hopf ideal to the product of its two copies
in the tensor square. -/
theorem map_comul_map_mk_genericMatrix :
    ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).map
        (Bialgebra.comulAlgHom R (CommHopfAlgCat.quotient (coordinateHopfAlgebra R n) I)) =
      ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).map
          (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
        ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).map
          (Algebra.TensorProduct.includeRight (R := R)) := by
  rw [Matrix.map_map, ← Bialgebra.Quotient.mkBialgHom_toAlgHom, BialgHom.coe_toAlgHom]
  exact map_comul_map_genericMatrix _

/-- The antipode sends the generic matrix modulo a Hopf ideal to its inverse. -/
theorem map_antipode_map_mk_genericMatrix :
    ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal)).map
        (HopfAlgebra.antipodeAlgHom (R := R)
          (A := CommHopfAlgCat.quotient (coordinateHopfAlgebra R n) I)) =
      ((genericMatrix R n).map (Ideal.Quotient.mkₐ R I.toIdeal))⁻¹ := by
  rw [← map_inv_genericMatrix, ← map_antipode_genericMatrix,
    ← Bialgebra.Quotient.mkBialgHom_toAlgHom]
  ext i j
  simp only [Matrix.map_apply, HopfAlgebra.antipodeAlgHom_apply, BialgHom.coe_toAlgHom,
    BialgHomClass.map_antipode]

end Quotient

/-! ### The coordinate morphism of a multiplicative matrix

The coordinate algebra of `GLₙ` inverts the determinant, so a morphism out of it needs the
antipode of `S` to receive the entries of the inverse matrix; this part asks for a Hopf
algebra. -/

section CoordinateMorphism

variable [CommRing R]
variable {S : Type v} [CommRing S] [HopfAlgebra R S]
variable (Y : Matrix (Fin n) (Fin n) S)
variable (hcomul : Y.map (Bialgebra.comulAlgHom R S) =
    Y.map (Algebra.TensorProduct.includeLeft (R := R) (S := R)) *
      Y.map (Algebra.TensorProduct.includeRight (R := R)))
variable (hcounit : Y.map (Bialgebra.counitAlgHom R S) = 1)

include hcomul hcounit in
/-- **The coordinate morphism of a multiplicative matrix**: the morphism of commutative Hopf
algebras out of the coordinate algebra of `GL n` sending the generic matrix to `Y`. -/
noncomputable def coordinateBialgHomOfMultiplicative :
    coordinateHopfAlgebra R n →ₐc[R] S := by
  letI : Comodule R S (Fin n → R) := Comodule.matrixComodule R Y hcomul
    (Comodule.counit_basisFun_of_map_counit R Y hcounit)
  exact Comodule.coordinateBialgHom (Pi.basisFun R (Fin n))

include hcomul hcounit in
/-- The coordinate morphism of a multiplicative matrix sends a generic matrix entry to the
corresponding entry of the matrix. -/
@[simp]
theorem coordinateBialgHomOfMultiplicative_X (i j : Fin n) :
    coordinateBialgHomOfMultiplicative R n Y hcomul hcounit
        (coordinateHopfAlgebraAlgEquiv R n
          (coordinateRingMap R n (MvPolynomial.X (i, j)))) = Y i j := by
  let : Comodule R S (Fin n → R) := Comodule.matrixComodule R Y hcomul
    (Comodule.counit_basisFun_of_map_counit R Y hcounit)
  unfold coordinateBialgHomOfMultiplicative
  refine Eq.trans (Comodule.coordinateBialgHom_X (H := S) (Pi.basisFun R (Fin n)) i j) ?_
  exact congrFun (congrFun (Comodule.coefficientMatrix_matrixComodule R Y hcomul
    (Comodule.counit_basisFun_of_map_counit R Y hcounit)) i) j

include hcomul hcounit in
/-- The coordinate morphism of a multiplicative matrix sends an inverse generic-matrix entry to the
antipode of the corresponding matrix entry. -/
@[simp]
theorem coordinateBialgHomOfMultiplicative_antipode_X (i j : Fin n) :
    coordinateBialgHomOfMultiplicative R n Y hcomul hcounit
        (coordinateHopfAlgebraAlgEquiv R n ((localizedGenericMatrix R n)⁻¹ i j)) =
      HopfAlgebra.antipode R (Y i j) := by
  let : Comodule R S (Fin n → R) := Comodule.matrixComodule R Y hcomul
    (Comodule.counit_basisFun_of_map_counit R Y hcounit)
  unfold coordinateBialgHomOfMultiplicative
  refine Eq.trans (Comodule.coordinateBialgHom_antipode_X
    (H := S) (Pi.basisFun R (Fin n)) i j) ?_
  exact congrArg (HopfAlgebra.antipode R)
    (congrFun (congrFun (Comodule.coefficientMatrix_matrixComodule R Y hcomul
      (Comodule.counit_basisFun_of_map_counit R Y hcounit)) i) j)

include hcomul hcounit in
/-- The coordinate morphism of a multiplicative matrix carries the generic matrix to that matrix. -/
@[simp]
theorem map_genericMatrix_coordinateBialgHomOfMultiplicative :
    (genericMatrix R n).map (coordinateBialgHomOfMultiplicative R n Y hcomul hcounit) = Y := by
  refine Matrix.ext fun i j => ?_
  rw [Matrix.map_apply, genericMatrix_apply, coordinateBialgHomOfMultiplicative_X]

/-- Reconstructing a bialgebra morphism from its image of the generic matrix returns the original
morphism. -/
@[simp]
theorem coordinateBialgHomOfMultiplicative_map_genericMatrix
    (φ : coordinateHopfAlgebra R n →ₐc[R] S) :
    coordinateBialgHomOfMultiplicative R n ((genericMatrix R n).map φ)
        (Matrix.map_map.trans (map_comul_map_genericMatrix φ))
        (Matrix.map_map.trans (map_counit_map_genericMatrix φ)) = φ := by
  apply coordinateHopfAlgebra_bialgHom_ext
  intro i j
  rw [coordinateBialgHomOfMultiplicative_X, Matrix.map_apply, genericMatrix_apply]

end CoordinateMorphism

/-! ### Characters as morphisms to `GL₁`

A multiplicative matrix of size one is a group-like element, so a character of an affine group
scheme is a homomorphism to `GL₁`. -/

section GroupLike

variable [CommRing R] {S : Type v} [CommRing S] [HopfAlgebra R S]

/-- **The homomorphism to `GL₁` of a character**: the morphism of commutative Hopf algebras out of
the coordinate algebra of `GL₁` sending the generic entry to the group-like element `g`. -/
noncomputable def coordinateBialgHomOfGroupLike (g : _root_.GroupLike R S) :
    coordinateHopfAlgebra R 1 →ₐc[R] S :=
  coordinateBialgHomOfMultiplicative R 1 (Matrix.of fun _ _ ↦ (g : S))
    (by ext i j; simp [Matrix.mul_apply])
    (by ext i j; obtain rfl := Subsingleton.elim i j; simp)

/-- The morphism of a group-like element `g` sends the generic entry to `g`. -/
@[simp]
theorem coordinateBialgHomOfGroupLike_X (g : _root_.GroupLike R S) (i j : Fin 1) :
    coordinateBialgHomOfGroupLike R g (coordinateHopfAlgebraAlgEquiv R 1
      (coordinateRingMap R 1 (MvPolynomial.X (i, j)))) = g :=
  coordinateBialgHomOfMultiplicative_X ..

/-- The morphism of a group-like element `g` carries the generic matrix of size one to `(g)`. -/
@[simp]
theorem map_genericMatrix_coordinateBialgHomOfGroupLike (g : _root_.GroupLike R S) :
    (genericMatrix R 1).map (coordinateBialgHomOfGroupLike R g) = Matrix.of fun _ _ ↦ (g : S) :=
  map_genericMatrix_coordinateBialgHomOfMultiplicative ..

/-- The morphism of a group-like element `g` carries the determinant to `g`. -/
@[simp]
theorem mapGroupLike_coordinateBialgHomOfGroupLike (g : _root_.GroupLike R S) :
    (coordinateBialgHomOfGroupLike R g).mapGroupLike (determinantGroupLike R 1) = g :=
  GroupLike.val_injective <| by simp

/-- **Homomorphisms to `GL₁` are characters**: every morphism out of the coordinate algebra of `GL₁`
is the morphism of the image of the determinant. -/
@[simp]
theorem coordinateBialgHomOfGroupLike_mapGroupLike (φ : coordinateHopfAlgebra R 1 →ₐc[R] S) :
    coordinateBialgHomOfGroupLike R (φ.mapGroupLike (determinantGroupLike R 1)) = φ := by
  refine coordinateHopfAlgebra_bialgHom_ext R 1 fun i j ↦ ?_
  rw [coordinateBialgHomOfGroupLike_X, val_mapGroupLike_determinantGroupLike, Matrix.det_fin_one,
    Matrix.map_apply, genericMatrix_apply, Subsingleton.elim i 0, Subsingleton.elim j 0]

/-- The morphism of the determinant of `GL₁` is the identity. -/
@[simp]
theorem coordinateBialgHomOfGroupLike_determinantGroupLike :
    coordinateBialgHomOfGroupLike R (determinantGroupLike R 1) = BialgHom.id R _ := by
  simpa using coordinateBialgHomOfGroupLike_mapGroupLike R (BialgHom.id R _)

/-- **A character is determined by its homomorphism to `GL₁`.** -/
theorem coordinateBialgHomOfGroupLike_injective :
    Function.Injective (coordinateBialgHomOfGroupLike R : _root_.GroupLike R S → _) :=
  fun g h hgh ↦ by
    rw [← mapGroupLike_coordinateBialgHomOfGroupLike R g, hgh,
      mapGroupLike_coordinateBialgHomOfGroupLike]

/-- The homomorphism to `GL₁` of the trivial character is trivial. -/
@[simp]
theorem coordinateBialgHomOfGroupLike_one :
    coordinateBialgHomOfGroupLike R (1 : _root_.GroupLike R S) =
      (Bialgebra.unitBialgHom R S).comp
        (Bialgebra.counitBialgHom R (coordinateHopfAlgebra R 1)) := by
  rw [← coordinateBialgHomOfGroupLike_mapGroupLike R ((Bialgebra.unitBialgHom R S).comp _)]
  congr 1
  refine GroupLike.val_injective ?_
  simp

/-- **Naturality of the homomorphism to `GL₁` of a character**: restricting the character `g` along
`f` restricts its homomorphism to `GL₁`. -/
@[simp]
theorem comp_coordinateBialgHomOfGroupLike {T : Type*} [CommRing T] [HopfAlgebra R T]
    (f : S →ₐc[R] T) (g : _root_.GroupLike R S) :
    f.comp (coordinateBialgHomOfGroupLike R g) =
      coordinateBialgHomOfGroupLike R (f.mapGroupLike g) := by
  rw [← coordinateBialgHomOfGroupLike_mapGroupLike R (f.comp _), BialgHom.mapGroupLike_comp,
    MonoidHom.comp_apply, mapGroupLike_coordinateBialgHomOfGroupLike]

/-- **The homomorphism to `GL₁` of a character on points**: the image of a point `x` is the
invertible matrix of size one whose determinant is the value of the character at `x`. -/
theorem det_pointsMulEquiv_mapDomain_coordinateBialgHomOfGroupLike {A : Type*} [CommRing A]
    [Algebra R A] (g : _root_.GroupLike R S) (x : WithConv (S →ₐ[R] A)) :
    Matrix.GeneralLinearGroup.det
        (pointsMulEquiv 1 (BialgHom.mapDomain (coordinateBialgHomOfGroupLike R g) x)) =
      g.characterValue A x := by
  rw [← characterValue_determinantGroupLike, GroupLike.characterValue_mapDomain,
    mapGroupLike_coordinateBialgHomOfGroupLike]

/-! ### Diagonal matrices of group-like elements -/

variable {n : ℕ}

/-- The morphism of coordinate Hopf algebras `O(GLₙ) ⟶ S` of a family of `n` group-like elements of
a commutative Hopf algebra `S`: it sends the generic matrix to the diagonal matrix with these
entries. Contravariantly, this is the homomorphism to the diagonal torus of `GLₙ` given by `n`
characters of an affine group. For the coordinate morphism of a diagonal representation of a
diagonalizable group, with respect to any basis, see
`TauCeti.DiagonalizableGroup.diagonalCoordinateMap`. -/
noncomputable def coordinateBialgHomOfDiagonal (g : Fin n → _root_.GroupLike R S) :
    coordinateHopfAlgebra R n →ₐc[R] S :=
  coordinateBialgHomOfMultiplicative R n (Matrix.diagonal fun i ↦ (g i : S))
    (by
      ext i j
      obtain rfl | h := eq_or_ne i j
      · simp [Matrix.diagonal_map]
      · simp [h, Matrix.diagonal_map])
    (by
      rw [Matrix.diagonal_map (map_zero _)]
      simp)

/-- The coordinate morphism of a family of group-like elements sends the generic matrix entries to
the entries of the diagonal matrix. -/
@[simp]
theorem coordinateBialgHomOfDiagonal_X (g : Fin n → _root_.GroupLike R S) (i j : Fin n) :
    coordinateBialgHomOfDiagonal R g (coordinateHopfAlgebraAlgEquiv R n
      (coordinateRingMap R n (MvPolynomial.X (i, j)))) = Matrix.diagonal (fun i ↦ (g i : S)) i j :=
  coordinateBialgHomOfMultiplicative_X ..

/-- The image of the generic matrix under the coordinate morphism of a family of group-like
elements is the diagonal matrix with these entries. -/
@[simp]
theorem map_genericMatrix_coordinateBialgHomOfDiagonal (g : Fin n → _root_.GroupLike R S) :
    (genericMatrix R n).map (coordinateBialgHomOfDiagonal R g) =
      Matrix.diagonal fun i ↦ (g i : S) :=
  map_genericMatrix_coordinateBialgHomOfMultiplicative ..

/-- The determinant of the homomorphism to the diagonal torus given by `n` characters is their
product. -/
@[simp]
theorem mapGroupLike_coordinateBialgHomOfDiagonal (g : Fin n → _root_.GroupLike R S) :
    (coordinateBialgHomOfDiagonal R g).mapGroupLike (determinantGroupLike R n) = ∏ i, g i :=
  GroupLike.val_injective <| by
    rw [val_mapGroupLike_determinantGroupLike, map_genericMatrix_coordinateBialgHomOfDiagonal,
      Matrix.det_diagonal, ← GroupLike.valMonoidHom_apply, map_prod]
    simp

/-- For a single character, the homomorphism to the diagonal torus of `GL₁` is the character. -/
@[simp]
theorem coordinateBialgHomOfDiagonal_fin_one (g : Fin 1 → _root_.GroupLike R S) :
    coordinateBialgHomOfDiagonal R g = coordinateBialgHomOfGroupLike R (g 0) :=
  coordinateHopfAlgebra_bialgHom_ext R 1 fun i j ↦ by simp [Subsingleton.elim i 0,
    Subsingleton.elim j 0]

/-- Composing the coordinate morphism of a family of group-like elements with a bialgebra morphism
gives that of the images. -/
@[simp]
theorem comp_coordinateBialgHomOfDiagonal {T : Type*} [CommRing T] [HopfAlgebra R T]
    (f : S →ₐc[R] T) (g : Fin n → _root_.GroupLike R S) :
    f.comp (coordinateBialgHomOfDiagonal R g) =
      coordinateBialgHomOfDiagonal R fun i ↦ f.mapGroupLike (g i) :=
  coordinateHopfAlgebra_bialgHom_ext R n fun i j ↦ by
    simp [Matrix.diagonal_apply, apply_ite f]

/-- On points, the homomorphism to `GLₙ` given by `n` characters is the diagonal matrix of their
values. -/
theorem pointsMulEquiv_mapDomain_coordinateBialgHomOfDiagonal {A : Type*} [CommRing A]
    [Algebra R A] (g : Fin n → _root_.GroupLike R S) (x : WithConv (S →ₐ[R] A)) :
    pointsMulEquiv n (BialgHom.mapDomain (coordinateBialgHomOfDiagonal R g) x) =
      Matrix.GeneralLinearGroup.diagonal fun i ↦ (g i).characterValue A x := by
  ext i j
  simp [Matrix.diagonal_apply, apply_ite x.ofConv]

end GroupLike

end TauCeti.GeneralLinear
