/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Data.Matrix.Basic
public import TauCeti.AlgebraicGeometry.Modules.Algebra.SheafAlgebra.Tensor
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.MatrixAlgebra
import TauCeti.Algebra.Matrix.BaseChange

/-!
# Matrix algebras over the structure sheaf

For a finite type `n`, the matrix algebra `Mat_n(𝒪_X)` on a scheme `X` is defined as the pullback of
the sheaf of algebras of `n × n` integer matrices along `X ⟶ Spec ℤ`. With this definition matrix
algebras are visibly compatible with pullback, and on `Spec R` one gets the sheaf of algebras
associated with `Matrix n n R`. Isomorphisms between matrix algebras need only be given over `ℤ`.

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

variable {X} in
/-- The pullback of a matrix algebra is the matrix algebra of the same size. -/
def pullbackMatrixIso (f : Y ⟶ X) : (pullback f).obj (matrix X n) ≅ matrix Y n :=
  (pullbackComp f (specULiftZIsTerminal.from X)).app _ ≪≫ pullbackIntMatrixIso n _

/-- On `Spec R` the matrix algebra is the sheaf of algebras associated with `Matrix n n R`. -/
def matrixSpecIso (R : Type u) [CommRing R] :
    matrix (Spec (.of R)) n ≅ ofAlgebra R (Matrix n n R) :=
  letI : Algebra (ULift.{u} ℤ) R := ULift.algebra' ℤ R
  (pullbackIntMatrixIso n (Spec.map (CommRingCat.ofHom (algebraMap (ULift.{u} ℤ) R)))).symm ≪≫
    pullbackOfAlgebraIso (ULift.{u} ℤ) R (Matrix n n (ULift.{u} ℤ)) ≪≫
      ofAlgebraIso (Algebra.matrixBaseChangeAlgEquiv (ULift.{u} ℤ) R n)

variable {m n} in
/-- A bijection between the index types induces an isomorphism of matrix algebras. -/
def matrixReindexIso (e : m ≃ n) : matrix X m ≅ matrix X n :=
  (pullback _).mapIso (ofAlgebraIso (Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ) e))

/-- Matrices of size one are scalars. -/
def matrixUniqueIso [Unique n] : matrix X n ≅ 𝟙_ (SheafAlgebra X) :=
  matrixReindexIso X (Equiv.ofUnique n Unit) ≪≫ (pullback _).mapIso
    (ofAlgebraIso (Matrix.uniqueAlgEquiv (m := Unit) (R := ULift.{u} ℤ) (A := ULift.{u} ℤ)) ≪≫
      ofAlgebraSelfIso (ULift.{u} ℤ)) ≪≫ pullbackTensorUnitIso _

/-- The tensor product of two matrix algebras is a matrix algebra, by the Kronecker product. -/
def matrixTensorIso : matrix X m ⊗ matrix X n ≅ matrix X (m × n) :=
  (pullbackTensorIso _ _ _).symm ≪≫ (pullback _).mapIso
    (ofAlgebraTensorIso _ _ _ ≪≫ ofAlgebraIso (Matrix.kroneckerAlgEquiv m n (ULift.{u} ℤ)))

/-- A matrix algebra is isomorphic to its opposite, by transposition. -/
def matrixOppositeIso : (matrix X n).opposite ≅ matrix X n :=
  (pullbackOppositeIso _ _).symm ≪≫ (pullback _).mapIso
    (ofAlgebraOppositeIso _ _ ≪≫
      ofAlgebraIso (Matrix.transposeAlgEquiv n (ULift.{u} ℤ) (ULift.{u} ℤ)).symm)

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
