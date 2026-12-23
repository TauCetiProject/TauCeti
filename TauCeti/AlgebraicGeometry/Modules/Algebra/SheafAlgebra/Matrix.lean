/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.LinearAlgebra.Matrix.Reindex
public import Mathlib.LinearAlgebra.Matrix.Unique
public import Mathlib.RingTheory.MatrixAlgebra
public import TauCeti.Algebra.Matrix.BaseChange
public import TauCeti.AlgebraicGeometry.Modules.Algebra.SheafAlgebra.Tensor

/-!
# Matrix algebras over the structure sheaf

For a finite type `n`, the matrix algebra `Mat_n(𝒪_X)` on a scheme `X` is defined as the pullback of
the sheaf of algebras of `n × n` integer matrices along `X ⟶ Spec ℤ`. With this definition matrix
algebras are visibly compatible with pullback, and on `Spec R` one gets the sheaf of algebras
associated with `Matrix n n R`. Isomorphisms between matrix algebras need only be given over `ℤ`,
and each is characterized by its composite with `pullbackIntMatrixIso`, the identification of the
matrix algebra with the pullback of the integer matrices along any morphism to `Spec ℤ`.

## Main declarations

* `TauCeti.AlgebraicGeometry.SheafAlgebra.matrix X n`: the matrix algebra `Mat_n(𝒪_X)`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.pullbackMatrixIso`: pullback of matrix algebras.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.matrixSpecIso`: `Mat_n(𝒪_{Spec R})` is the sheaf of
  algebras of `Matrix n n R`.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.matrixTensorIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.matrixOppositeIso`,
  `TauCeti.AlgebraicGeometry.SheafAlgebra.matrixReindexIso`: tensor products are Kronecker products,
  and transposition identifies a matrix algebra with its opposite.
* `TauCeti.AlgebraicGeometry.SheafAlgebra.matrixUniqueIso`: matrices of size one are scalars.

## References

* The Stacks Project, Section 59.62 (Tag 0A2J).
-/

public section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry.SheafAlgebra

open _root_.AlgebraicGeometry

universe u

noncomputable section

variable (X : Scheme.{u}) {Y : Scheme.{u}} (m n : Type) [Fintype m] [DecidableEq m] [Fintype n]
  [DecidableEq n]

/-- The matrix algebra `Mat_n(𝒪_X)` on a scheme `X`: the pullback of the sheaf of algebras of
`n × n` integer matrices along the morphism from `X` to the terminal scheme `Spec ℤ`. -/
def matrix : SheafAlgebra X :=
  (pullback (specULiftZIsTerminal.from X)).obj
    (ofAlgebra (ULift.{u} ℤ) (Matrix n n (ULift.{u} ℤ)))

lemma matrix_def : matrix X n = (pullback (specULiftZIsTerminal.from X)).obj
    (ofAlgebra (ULift.{u} ℤ) (Matrix n n (ULift.{u} ℤ))) :=
  (rfl)

variable {X} in
/-- The matrix algebra is the pullback of the integer matrices along any morphism to `Spec ℤ`, all
of these being equal. -/
def pullbackIntMatrixIso (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullback f).obj (ofAlgebra (ULift.{u} ℤ) (Matrix n n (ULift.{u} ℤ))) ≅ matrix X n :=
  eqToIso (by rw [matrix_def, specULiftZIsTerminal.hom_ext f (specULiftZIsTerminal.from X)])

/-- For the morphism used in the definition of `matrix`, the identification `pullbackIntMatrixIso`
is the identity. -/
private theorem pullbackIntMatrixIso_from_hom :
    (pullbackIntMatrixIso n (specULiftZIsTerminal.from X)).hom = 𝟙 (matrix X n) :=
  -- `matrix X n` unfolds to the pullback on the left, so the transport `eqToIso` is an identity.
  (rfl)

variable {X} in
/-- The pullback of a matrix algebra is the matrix algebra of the same size. -/
def pullbackMatrixIso (f : Y ⟶ X) : (pullback f).obj (matrix X n) ≅ matrix Y n :=
  (pullbackComp f (specULiftZIsTerminal.from X)).app _ ≪≫ pullbackIntMatrixIso n _

variable {X} in
/-- `pullbackMatrixIso` is the composition comparison of pullbacks of the integer matrices, along
any morphism `g` to `Spec ℤ`. -/
@[reassoc]
theorem pullbackIntMatrixIso_hom_comp_pullbackMatrixIso_hom (f : Y ⟶ X)
    (g : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullback f).map (pullbackIntMatrixIso n g).hom ≫ (pullbackMatrixIso n f).hom =
      (pullbackComp f g).hom.app _ ≫ (pullbackIntMatrixIso n (f ≫ g)).hom := by
  obtain rfl := specULiftZIsTerminal.hom_ext g (specULiftZIsTerminal.from X)
  -- What remains is the definition of `pullbackMatrixIso`.
  exact (congrArg (· ≫ (pullbackMatrixIso n f).hom)
    ((congrArg (pullback f).map (pullbackIntMatrixIso_from_hom X n)).trans
      ((pullback f).map_id _))).trans (Category.id_comp _)

/-- On `Spec R` the matrix algebra is the sheaf of algebras associated with `Matrix n n R`. -/
def matrixSpecIso (R : Type u) [CommRing R] :
    matrix (Spec (.of R)) n ≅ ofAlgebra R (Matrix n n R) :=
  letI : Algebra (ULift.{u} ℤ) R := ULift.algebra' ℤ R
  (pullbackIntMatrixIso n (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).symm ≪≫
    pullbackOfAlgebraIso (ULift.{u} ℤ) R (Matrix n n (ULift.{u} ℤ)) ≪≫
      ofAlgebraIso (Algebra.matrixBaseChangeAlgEquiv (ULift.{u} ℤ) R n)

/-- `matrixSpecIso` is the base change of the integer matrices to `R`, computed entrywise. -/
@[reassoc]
theorem pullbackIntMatrixIso_hom_comp_matrixSpecIso_hom (R : Type u) [CommRing R] :
    letI : Algebra (ULift.{u} ℤ) R := ULift.algebra' ℤ R
    (pullbackIntMatrixIso n (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).hom ≫
        (matrixSpecIso n R).hom =
      (pullbackOfAlgebraIso (ULift.{u} ℤ) R (Matrix n n (ULift.{u} ℤ))).hom ≫
        (ofAlgebraIso (Algebra.matrixBaseChangeAlgEquiv (ULift.{u} ℤ) R n)).hom :=
  Iso.hom_inv_id_assoc _ _

variable {m n} in
/-- A bijection between the index types induces an isomorphism of matrix algebras. -/
def matrixReindexIso (e : m ≃ n) : matrix X m ≅ matrix X n :=
  (pullback _).mapIso (ofAlgebraIso (Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ) e))

variable {X m n} in
/-- `matrixReindexIso` is the pullback of the reindexing of integer matrices, along any morphism to
`Spec ℤ`. -/
@[reassoc]
theorem pullbackIntMatrixIso_hom_comp_matrixReindexIso_hom (f : X ⟶ Spec (.of (ULift.{u} ℤ)))
    (e : m ≃ n) :
    (pullbackIntMatrixIso m f).hom ≫ (matrixReindexIso X e).hom =
      (pullback f).map (ofAlgebraIso (Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ) e)).hom ≫
        (pullbackIntMatrixIso n f).hom := by
  obtain rfl := specULiftZIsTerminal.hom_ext f (specULiftZIsTerminal.from X)
  -- Without the identities, both sides are the definition of `matrixReindexIso`.
  exact ((congrArg (· ≫ (matrixReindexIso X e).hom) (pullbackIntMatrixIso_from_hom X m)).trans
    (Category.id_comp _)).trans
      ((congrArg (_ ≫ ·) (pullbackIntMatrixIso_from_hom X n)).trans (Category.comp_id _)).symm

/-- Reindexing along the identity is the identity. -/
@[simp]
theorem matrixReindexIso_refl : matrixReindexIso X (Equiv.refl n) = Iso.refl (matrix X n) := by
  have h : Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ) (Equiv.refl n) = AlgEquiv.refl :=
    AlgEquiv.ext fun _ ↦ rfl
  unfold matrixReindexIso
  rw [h, ofAlgebraIso_refl]
  exact Functor.mapIso_refl _ _

variable {m n} in
/-- Reindexing along a composite is the composite of the reindexings. -/
@[simp]
theorem matrixReindexIso_trans {k : Type} [Fintype k] [DecidableEq k] (e : m ≃ n) (e' : n ≃ k) :
    matrixReindexIso X (e.trans e') = matrixReindexIso X e ≪≫ matrixReindexIso X e' := by
  have h : Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ) (e.trans e') =
      (Matrix.reindexAlgEquiv _ _ e).trans (Matrix.reindexAlgEquiv _ _ e') :=
    AlgEquiv.ext fun _ ↦ rfl
  unfold matrixReindexIso
  rw [h, ofAlgebraIso_trans]
  exact Functor.mapIso_trans _ _ _

variable {X m n} in
/-- Reindexing matrix algebras commutes with pullback. -/
@[reassoc]
theorem pullback_map_matrixReindexIso_hom_comp_pullbackMatrixIso_hom (f : Y ⟶ X) (e : m ≃ n) :
    (pullback f).map (matrixReindexIso X e).hom ≫ (pullbackMatrixIso n f).hom =
      (pullbackMatrixIso m f).hom ≫ (matrixReindexIso Y e).hom := by
  let g := specULiftZIsTerminal.from X
  rw [← cancel_epi ((pullback f).map (pullbackIntMatrixIso m g).hom), ← Functor.map_comp_assoc,
    pullbackIntMatrixIso_hom_comp_matrixReindexIso_hom, Functor.map_comp_assoc,
    pullbackIntMatrixIso_hom_comp_pullbackMatrixIso_hom,
    pullbackIntMatrixIso_hom_comp_pullbackMatrixIso_hom_assoc,
    pullbackIntMatrixIso_hom_comp_matrixReindexIso_hom]
  exact (pullbackComp f g).hom.naturality_assoc _ _

/-- Matrices of size one are scalars. -/
def matrixUniqueIso [Unique n] : matrix X n ≅ 𝟙_ (SheafAlgebra X) :=
  matrixReindexIso X (Equiv.ofUnique n Unit) ≪≫ (pullback _).mapIso
    (ofAlgebraIso (Matrix.uniqueAlgEquiv (m := Unit) (R := ULift.{u} ℤ) (A := ULift.{u} ℤ)) ≪≫
      ofAlgebraSelfIso (ULift.{u} ℤ)) ≪≫ pullbackTensorUnitIso _

variable {X} in
/-- `matrixUniqueIso` is the pullback of the identification of integer matrices of size one with
integers, along any morphism to `Spec ℤ`. -/
@[reassoc]
theorem pullbackIntMatrixIso_hom_comp_matrixUniqueIso_hom [Unique n]
    (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullbackIntMatrixIso n f).hom ≫ (matrixUniqueIso X n).hom =
      (pullback f).map ((ofAlgebraIso ((Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ)
        (Equiv.ofUnique n Unit)).trans Matrix.uniqueAlgEquiv)).hom ≫
          (ofAlgebraSelfIso (ULift.{u} ℤ)).hom) ≫ (pullbackTensorUnitIso f).hom := by
  obtain rfl := specULiftZIsTerminal.hom_ext f (specULiftZIsTerminal.from X)
  refine ((congrArg (· ≫ (matrixUniqueIso X n).hom) (pullbackIntMatrixIso_from_hom X n)).trans
    (Category.id_comp _)).trans ?_
  rw [ofAlgebraIso_trans, Iso.trans_hom, Category.assoc, Functor.map_comp, Category.assoc]
  -- Both sides are now the composite of three isomorphisms defining `matrixUniqueIso`, of which the
  -- first is `matrixReindexIso`, by definition the pullback of the reindexing.
  rfl

/-- The tensor product of two matrix algebras is a matrix algebra, by the Kronecker product. -/
def matrixTensorIso : matrix X m ⊗ matrix X n ≅ matrix X (m × n) :=
  (pullbackTensorIso _ _ _).symm ≪≫ (pullback _).mapIso
    (ofAlgebraTensorIso _ _ _ ≪≫ ofAlgebraIso (Matrix.kroneckerAlgEquiv m n (ULift.{u} ℤ)))

variable {X} in
/-- `matrixTensorIso` is the pullback of the Kronecker product of integer matrices, along any
morphism to `Spec ℤ`. -/
@[reassoc]
theorem tensorHom_pullbackIntMatrixIso_hom_comp_matrixTensorIso_hom
    (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    ((pullbackIntMatrixIso m f).hom ⊗ₘ (pullbackIntMatrixIso n f).hom) ≫
        (matrixTensorIso X m n).hom =
      (pullbackTensorIso f _ _).inv ≫ (pullback f).map ((ofAlgebraTensorIso _ _ _).hom ≫
        (ofAlgebraIso (Matrix.kroneckerAlgEquiv m n (ULift.{u} ℤ))).hom) ≫
          (pullbackIntMatrixIso (m × n) f).hom := by
  obtain rfl := specULiftZIsTerminal.hom_ext f (specULiftZIsTerminal.from X)
  refine (congrArg (· ≫ (matrixTensorIso X m n).hom)
    ((congrArg₂ (· ⊗ₘ ·) (pullbackIntMatrixIso_from_hom X m)
      (pullbackIntMatrixIso_from_hom X n)).trans (id_tensorHom_id _ _))).trans
        ((Category.id_comp _).trans ?_)
  -- What remains is the definition of `matrixTensorIso`, up to an identity on the right.
  exact congrArg ((pullbackTensorIso _ _ _).inv ≫ ·)
    ((congrArg (_ ≫ ·) (pullbackIntMatrixIso_from_hom X (m × n))).trans (Category.comp_id _)).symm

/-- A matrix algebra is isomorphic to its opposite, by transposition. -/
def matrixOppositeIso : (matrix X n).opposite ≅ matrix X n :=
  (pullbackOppositeIso _ _).symm ≪≫ (pullback _).mapIso
    (ofAlgebraOppositeIso _ _ ≪≫
      ofAlgebraIso (Matrix.transposeAlgEquiv n (ULift.{u} ℤ) (ULift.{u} ℤ)).symm)

variable {X} in
/-- `matrixOppositeIso` is the pullback of the transposition of integer matrices, along any morphism
to `Spec ℤ`. -/
@[reassoc]
theorem oppositeIso_pullbackIntMatrixIso_hom_comp_matrixOppositeIso_hom
    (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (oppositeIso (pullbackIntMatrixIso n f)).hom ≫ (matrixOppositeIso X n).hom =
      (pullbackOppositeIso f _).inv ≫ (pullback f).map ((ofAlgebraOppositeIso _ _).hom ≫
        (ofAlgebraIso (Matrix.transposeAlgEquiv n (ULift.{u} ℤ) (ULift.{u} ℤ)).symm).hom) ≫
          (pullbackIntMatrixIso n f).hom := by
  obtain rfl := specULiftZIsTerminal.hom_ext f (specULiftZIsTerminal.from X)
  refine (congrArg (· ≫ (matrixOppositeIso X n).hom)
    ((congrArg oppositeMap (pullbackIntMatrixIso_from_hom X n)).trans (oppositeMap_id _))).trans
      ((Category.id_comp _).trans ?_)
  -- What remains is the definition of `matrixOppositeIso`, up to an identity on the right.
  exact congrArg ((pullbackOppositeIso _ _).inv ≫ ·)
    ((congrArg (_ ≫ ·) (pullbackIntMatrixIso_from_hom X n)).trans (Category.comp_id _)).symm

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
