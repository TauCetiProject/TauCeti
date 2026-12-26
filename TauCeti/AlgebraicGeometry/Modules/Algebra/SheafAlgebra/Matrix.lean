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
public import TauCeti.CategoryTheory.Monoidal.Mon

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
* `TauCeti.AlgebraicGeometry.SheafAlgebra.nonempty_pullback_comp_iso_matrix` and
  `TauCeti.AlgebraicGeometry.SheafAlgebra.nonempty_pullback_ofAlgebra_iso_matrix_iff`: when a
  pullback is a matrix algebra.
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
/-- The matrix algebra is equal to the pullback of the integer matrices along any morphism to
`Spec ℤ`, since `Spec ℤ` is terminal. -/
theorem pullback_obj_ofAlgebra_int_matrix (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullback f).obj (ofAlgebra (ULift.{u} ℤ) (Matrix n n (ULift.{u} ℤ))) = matrix X n := by
  rw [matrix_def, specULiftZIsTerminal.hom_ext f (specULiftZIsTerminal.from X)]

variable {X} in
/-- The matrix algebra is the pullback of the integer matrices along any morphism to `Spec ℤ`, all
of these being equal. -/
def pullbackIntMatrixIso (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullback f).obj (ofAlgebra (ULift.{u} ℤ) (Matrix n n (ULift.{u} ℤ))) ≅ matrix X n :=
  eqToIso (pullback_obj_ofAlgebra_int_matrix n f)

variable {X} in
/-- `pullbackIntMatrixIso` is the transport along `pullback_obj_ofAlgebra_int_matrix`. -/
theorem pullbackIntMatrixIso_hom (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullbackIntMatrixIso n f).hom = eqToHom (pullback_obj_ofAlgebra_int_matrix n f) :=
  (rfl)

variable {X} in
/-- The inverse of `pullbackIntMatrixIso` is the transport along
`pullback_obj_ofAlgebra_int_matrix`. -/
theorem pullbackIntMatrixIso_inv (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullbackIntMatrixIso n f).inv = eqToHom (pullback_obj_ofAlgebra_int_matrix n f).symm :=
  (rfl)

variable {X} in
/-- On underlying modules `pullbackIntMatrixIso` is the transport along the equality of modules
induced by `pullback_obj_ofAlgebra_int_matrix`. -/
theorem pullbackIntMatrixIso_hom_hom_hom (f : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullbackIntMatrixIso n f).hom.hom.hom =
      eqToHom (congrArg (·.obj.X) (pullback_obj_ofAlgebra_int_matrix n f)) := by
  simp [pullbackIntMatrixIso_hom]

variable {X} in
/-- The pullback of a matrix algebra is the matrix algebra of the same size. -/
def pullbackMatrixIso (f : Y ⟶ X) : (pullback f).obj (matrix X n) ≅ matrix Y n :=
  (pullback f).mapIso (pullbackIntMatrixIso n (specULiftZIsTerminal.from X)).symm ≪≫
    (pullbackComp f _).app _ ≪≫ pullbackIntMatrixIso n _

variable {X} in
/-- `pullbackMatrixIso` is the composition comparison of pullbacks of the integer matrices, along
any morphism `g` to `Spec ℤ`. -/
@[reassoc]
theorem pullback_map_pullbackIntMatrixIso_hom_comp_pullbackMatrixIso_hom (f : Y ⟶ X)
    (g : X ⟶ Spec (.of (ULift.{u} ℤ))) :
    (pullback f).map (pullbackIntMatrixIso n g).hom ≫ (pullbackMatrixIso n f).hom =
      (pullbackComp f g).hom.app _ ≫ (pullbackIntMatrixIso n (f ≫ g)).hom := by
  obtain rfl := specULiftZIsTerminal.hom_ext g (specULiftZIsTerminal.from X)
  simp [pullbackMatrixIso, ← Functor.map_comp_assoc]

variable {X n} in
/-- A sheaf of algebras isomorphic to a matrix algebra over `U ⟶ X` is isomorphic to a matrix
algebra of the same size over every `V ⟶ X` factoring through `U`. -/
theorem nonempty_pullback_comp_iso_matrix {A : SheafAlgebra X} {U V : Scheme.{u}} {f : U ⟶ X}
    (h : Nonempty ((pullback f).obj A ≅ matrix U n)) (g : V ⟶ U) :
    Nonempty ((pullback (g ≫ f)).obj A ≅ matrix V n) :=
  h.map fun e ↦ ((pullbackComp g f).app A).symm ≪≫ (pullback g).mapIso e ≪≫ pullbackMatrixIso n g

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
        (ofAlgebraIso (Algebra.matrixBaseChangeAlgEquiv (ULift.{u} ℤ) R n)).hom := by
  simp [matrixSpecIso]

/-- The restriction of the sheaf of algebras of `C` along `Spec S ⟶ Spec R` is a matrix algebra if
and only if `S ⊗[R] C` is an algebra of matrices over `S`. -/
theorem nonempty_pullback_ofAlgebra_iso_matrix_iff {R C : Type u} [CommRing R] [Ring C]
    [Algebra R C] (S : Type u) [CommRing S] [Algebra R S] :
    Nonempty ((pullback (Spec.map (CommRingCat.ofHom (algebraMap R S)))).obj (ofAlgebra R C) ≅
      matrix (Spec (.of S)) n) ↔ Nonempty (S ⊗[R] C ≃ₐ[S] Matrix n n S) :=
  Iff.trans
    ⟨Nonempty.map fun e ↦ (pullbackOfAlgebraIso R S C).symm ≪≫ e ≪≫ matrixSpecIso n S,
      Nonempty.map fun e ↦ pullbackOfAlgebraIso R S C ≪≫ e ≪≫ (matrixSpecIso n S).symm⟩
    nonempty_ofAlgebra_iso_iff

variable {m n} in
/-- A bijection between the index types induces an isomorphism of matrix algebras. -/
def matrixReindexIso (e : m ≃ n) : matrix X m ≅ matrix X n :=
  (pullbackIntMatrixIso m (specULiftZIsTerminal.from X)).symm ≪≫
    (pullback _).mapIso (ofAlgebraIso (Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ) e)) ≪≫
      pullbackIntMatrixIso n _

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
  simp [matrixReindexIso]

/-- Reindexing along the identity is the identity. -/
@[simp]
theorem matrixReindexIso_refl : matrixReindexIso X (Equiv.refl n) = Iso.refl (matrix X n) := by
  rw [matrixReindexIso, Matrix.reindexAlgEquiv_refl, ofAlgebraIso_refl, Functor.mapIso_refl,
    Iso.refl_trans, Iso.symm_self_id]

variable {m n} in
/-- Reindexing along a composite is the composite of the reindexings. -/
@[simp]
theorem matrixReindexIso_trans {k : Type} [Fintype k] [DecidableEq k] (e : m ≃ n) (e' : n ≃ k) :
    matrixReindexIso X (e.trans e') = matrixReindexIso X e ≪≫ matrixReindexIso X e' := by
  rw [matrixReindexIso, ← Matrix.reindexAlgEquiv_trans_reindexAlgEquiv, ofAlgebraIso_trans,
    Functor.mapIso_trans]
  simp [matrixReindexIso]

variable {X m n} in
/-- Reindexing matrix algebras commutes with pullback. -/
@[reassoc]
theorem pullback_map_matrixReindexIso_hom_comp_pullbackMatrixIso_hom (f : Y ⟶ X) (e : m ≃ n) :
    (pullback f).map (matrixReindexIso X e).hom ≫ (pullbackMatrixIso n f).hom =
      (pullbackMatrixIso m f).hom ≫ (matrixReindexIso Y e).hom := by
  let g := specULiftZIsTerminal.from X
  rw [← cancel_epi ((pullback f).map (pullbackIntMatrixIso m g).hom), ← Functor.map_comp_assoc,
    pullbackIntMatrixIso_hom_comp_matrixReindexIso_hom, Functor.map_comp_assoc,
    pullback_map_pullbackIntMatrixIso_hom_comp_pullbackMatrixIso_hom,
    pullback_map_pullbackIntMatrixIso_hom_comp_pullbackMatrixIso_hom_assoc,
    pullbackIntMatrixIso_hom_comp_matrixReindexIso_hom]
  exact (pullbackComp f g).hom.naturality_assoc _ _

/-- Matrices of size one are scalars. -/
def matrixUniqueIso [Unique n] : matrix X n ≅ 𝟙_ (SheafAlgebra X) :=
  (pullbackIntMatrixIso n (specULiftZIsTerminal.from X)).symm ≪≫ (pullback _).mapIso
    (ofAlgebraIso ((Matrix.reindexAlgEquiv (ULift.{u} ℤ) (ULift.{u} ℤ)
      (Equiv.ofUnique n Unit)).trans Matrix.uniqueAlgEquiv) ≪≫ ofAlgebraSelfIso (ULift.{u} ℤ)) ≪≫
        pullbackTensorUnitIso _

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
  simp [matrixUniqueIso]

/-- The tensor product of two matrix algebras is a matrix algebra, by the Kronecker product. -/
def matrixTensorIso : matrix X m ⊗ matrix X n ≅ matrix X (m × n) :=
  ((pullbackIntMatrixIso m (specULiftZIsTerminal.from X)).symm ⊗ᵢ
      (pullbackIntMatrixIso n (specULiftZIsTerminal.from X)).symm) ≪≫
    (pullbackTensorIso _ _ _).symm ≪≫ (pullback _).mapIso
      (ofAlgebraTensorIso _ _ _ ≪≫ ofAlgebraIso (Matrix.kroneckerAlgEquiv m n (ULift.{u} ℤ))) ≪≫
        pullbackIntMatrixIso (m × n) _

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
  simp only [matrixTensorIso, Iso.trans_hom, Iso.symm_hom, tensorIso_hom, Functor.mapIso_hom,
    tensorHom_comp_tensorHom_assoc, Iso.hom_inv_id, id_tensorHom_id, Category.id_comp]

/-- A matrix algebra is isomorphic to its opposite, by transposition. -/
def matrixOppositeIso : (matrix X n).opposite ≅ matrix X n :=
  oppositeIso (pullbackIntMatrixIso n (specULiftZIsTerminal.from X)).symm ≪≫
    (pullbackOppositeIso _ _).symm ≪≫ (pullback _).mapIso
      (ofAlgebraOppositeIso _ _ ≪≫
        ofAlgebraIso (Matrix.transposeAlgEquiv n (ULift.{u} ℤ) (ULift.{u} ℤ)).symm) ≪≫
          pullbackIntMatrixIso n _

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
  simp [matrixOppositeIso, ← oppositeMap_comp_assoc]

end

end TauCeti.AlgebraicGeometry.SheafAlgebra
