/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Preadditive
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Matrix
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Intertwiner
import TauCeti.CategoryTheory.Linear.Endomorphism

/-!
# The endomorphism algebra of a comodule as an algebra of matrices

Let `M` be a finitely generated right comodule over an `R`-algebra `C` with a coalgebra structure,
and `b` a finite basis of `M`. The matrix of an endomorphism of `M` in the basis `b` is an algebra
homomorphism `Module.Basis.endToMatrix` from `CategoryTheory.End M` to the matrices over `R`. It is
injective, and its image consists of the matrices over `R` whose entrywise images under
`algebraMap R C` commute with the coefficient matrix of `b` (`Module.Basis.range_endToMatrix`).

## Main definitions

* `Module.Basis.endToMatrix`: the matrices of the endomorphisms of a comodule.

## Main results

* `Module.Basis.endToMatrix_injective`: an endomorphism is determined by its matrix.
* `Module.Basis.mem_range_endToMatrix_iff` and
  `Module.Basis.range_endToMatrix`: the image consists of the matrices over `R` whose
  entrywise images under `algebraMap R C` commute with the coefficient matrix.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2, for comodules and their matrix coefficients.
-/

public section

open CategoryTheory TauCeti

namespace Module.Basis

universe u v w

variable {R : Type u} [CommRing R] {C : Type v} {ι : Type*} [Fintype ι] [DecidableEq ι]

section Coalgebra

variable [AddCommMonoid C] [Module R C] [Coalgebra R C] {M : FGComoduleCat.{u, v, w} R C}

/-- The matrix of an endomorphism of a comodule in a finite basis, as an algebra homomorphism. -/
noncomputable def endToMatrix (b : Basis ι R M) : CategoryTheory.End M →ₐ[R] Matrix ι ι R :=
  let F := forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)
  (LinearMap.toMatrixAlgEquiv b).toAlgHom.comp <|
    (AlgEquiv.ofCommutes (ModuleCat.endRingEquiv (F.obj M)) fun _ ↦ rfl).toAlgHom.comp <|
      F.mapEndAlgHom R M

/-- The matrix attached to an endomorphism is the matrix of the underlying linear map. -/
@[simp]
theorem endToMatrix_apply (b : Basis ι R M) (f : CategoryTheory.End M) :
    endToMatrix b f = LinearMap.toMatrix b b f.asHom.hom.toLinearMap :=
  -- `ModuleCat.endRingEquiv` and the forgetful functor take underlying linear maps by definition
  congrArg (fun g ↦ LinearMap.toMatrix b b (ModuleCat.Hom.hom g))
    ((forget₂ (FGComoduleCat.{u, v, w} R C) (ModuleCat.{w} R)).mapEndAlgHom_asHom R M f)

/-- An endomorphism of a comodule is determined by its matrix. -/
theorem endToMatrix_injective (b : Basis ι R M) : Function.Injective (endToMatrix b) :=
  fun f g h ↦ by
    rw [endToMatrix_apply, endToMatrix_apply] at h
    exact CategoryTheory.End.ext
      (FGComoduleCat.hom_ext_toLinearMap ((LinearMap.toMatrix b b).injective h))

end Coalgebra

variable [Semiring C] [Algebra R C] [Coalgebra R C] {M : FGComoduleCat.{u, v, w} R C}

/-- A matrix over `R` is the matrix of an endomorphism of a comodule exactly when its entrywise
image under `algebraMap R C` commutes with the coefficient matrix. -/
theorem mem_range_endToMatrix_iff (b : Basis ι R M) {X : Matrix ι ι R} :
    X ∈ (endToMatrix b).range ↔
      Commute (Comodule.coefficientMatrix (C := C) b) (X.map (algebraMap R C)) := by
  rw [AlgHom.mem_range, commute_iff_eq]
  refine ⟨?_, fun h ↦ ⟨.of (ObjectProperty.homMk (Comodule.Hom.ofMatrix b b X h)), ?_⟩⟩
  · rintro ⟨f, rfl⟩
    rw [endToMatrix_apply]
    exact Comodule.Hom.coefficientMatrix_mul_toMatrix f.asHom.hom b b
  · -- `End.asHom` and `End.of` are inverse to each other by definition
    have hf : (CategoryTheory.End.of (ObjectProperty.homMk (Comodule.Hom.ofMatrix b b X h)) :
        CategoryTheory.End M).asHom.hom = Comodule.Hom.ofMatrix b b X h := rfl
    rw [endToMatrix_apply, hf, Comodule.Hom.toLinearMap_ofMatrix, LinearMap.toMatrix_toLin]

/-- The matrices of the endomorphisms of a comodule are the matrices over `R` whose entrywise images
under `algebraMap R C` commute with the coefficient matrix. -/
theorem range_endToMatrix (b : Basis ι R M) :
    (endToMatrix b).range =
      (Subalgebra.centralizer R {Comodule.coefficientMatrix (C := C) b}).comap
        (Algebra.ofId R C).mapMatrix := by
  have h : ⇑(Algebra.ofId R C) = algebraMap R C := funext (Algebra.ofId_apply C)
  ext X
  rw [mem_range_endToMatrix_iff, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff,
    AlgHom.mapMatrix_apply, h, commute_iff_eq]
  simp only [Set.mem_singleton_iff, forall_eq]

end Module.Basis
