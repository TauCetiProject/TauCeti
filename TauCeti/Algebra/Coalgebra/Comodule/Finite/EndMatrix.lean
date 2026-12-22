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

/-!
# The endomorphism algebra of a comodule as an algebra of matrices

Let `M` be a finitely generated right comodule over an `R`-algebra `C` with a coalgebra structure,
and `b` a finite basis of `M`. The matrix of an endomorphism of `M` in the basis `b` is an algebra
homomorphism `TauCeti.FGComoduleCat.endToMatrix` from `CategoryTheory.End M` to the scalar matrices.
It is injective, and its image consists of the matrices that commute with the coefficient matrix of
`b` (`TauCeti.FGComoduleCat.range_endToMatrix`). So the endomorphism algebra of a comodule is the
commutant of one matrix with entries in `C`.

## Main definitions

* `TauCeti.FGComoduleCat.endToMatrix`: the matrices of the endomorphisms of a comodule.

## Main results

* `TauCeti.FGComoduleCat.endToMatrix_injective`: an endomorphism is determined by its matrix.
* `TauCeti.FGComoduleCat.mem_range_endToMatrix_iff` and
  `TauCeti.FGComoduleCat.range_endToMatrix`: the image is the commutant of the coefficient matrix.

## References

* M. E. Sweedler, *Hopf Algebras*, Chapter 2, for comodules and their matrix coefficients.
-/

public section

open CategoryTheory Module

namespace TauCeti.FGComoduleCat

universe u v w

variable {R : Type u} [CommRing R] {C : Type v} {ι : Type*} [Fintype ι] [DecidableEq ι]

section Coalgebra

variable [AddCommMonoid C] [Module R C] [Coalgebra R C] {M : FGComoduleCat.{u, v, w} R C}

/-- The matrix of an endomorphism of a comodule in a finite basis, as an algebra homomorphism. -/
noncomputable def endToMatrix (b : Basis ι R M) : End M →ₐ[R] Matrix ι ι R :=
  AlgHom.ofLinearMap
    { toFun := fun f ↦ LinearMap.toMatrix b b f.asHom.hom.toLinearMap
      map_add' := fun f g ↦ map_add (LinearMap.toMatrix b b) f.asHom.hom.toLinearMap
        g.asHom.hom.toLinearMap
      map_smul' := fun r f ↦ map_smul (LinearMap.toMatrix b b) r f.asHom.hom.toLinearMap }
    (LinearMap.toMatrix_id b)
    fun f g ↦ LinearMap.toMatrix_comp b b b f.asHom.hom.toLinearMap g.asHom.hom.toLinearMap

/-- The matrix attached to an endomorphism is the matrix of the underlying linear map. -/
@[simp]
theorem endToMatrix_apply (b : Basis ι R M) (f : End M) :
    endToMatrix b f = LinearMap.toMatrix b b f.asHom.hom.toLinearMap := (rfl)

/-- An endomorphism of a comodule is determined by its matrix. -/
theorem endToMatrix_injective (b : Basis ι R M) : Function.Injective (endToMatrix b) :=
  fun _ _ h ↦ End.ext (hom_ext_toLinearMap ((LinearMap.toMatrix b b).injective h))

end Coalgebra

variable [Semiring C] [Algebra R C] [Coalgebra R C] {M : FGComoduleCat.{u, v, w} R C}

/-- A scalar matrix is the matrix of an endomorphism of a comodule exactly when it commutes with
the coefficient matrix. -/
theorem mem_range_endToMatrix_iff (b : Basis ι R M) {X : Matrix ι ι R} :
    X ∈ (endToMatrix b).range ↔
      Commute (Comodule.coefficientMatrix (C := C) b) (X.map (algebraMap R C)) := by
  rw [AlgHom.mem_range, commute_iff_eq]
  refine ⟨?_, fun h ↦ ⟨.of (ObjectProperty.homMk (Comodule.Hom.ofMatrix b b X h)), ?_⟩⟩
  · rintro ⟨f, rfl⟩
    rw [endToMatrix_apply]
    exact Comodule.Hom.coefficientMatrix_mul_toMatrix f.asHom.hom b b
  · -- `End.asHom` and `End.of` are inverse to each other by definition
    have hf : (End.of (ObjectProperty.homMk (Comodule.Hom.ofMatrix b b X h)) : End M).asHom.hom =
        Comodule.Hom.ofMatrix b b X h := rfl
    rw [endToMatrix_apply, hf, Comodule.Hom.toLinearMap_ofMatrix, LinearMap.toMatrix_toLin]

/-- The endomorphism algebra of a comodule is the commutant of its coefficient matrix in the
algebra of scalar matrices. -/
theorem range_endToMatrix (b : Basis ι R M) :
    (endToMatrix b).range =
      (Subalgebra.centralizer R {Comodule.coefficientMatrix (C := C) b}).comap
        (Algebra.ofId R C).mapMatrix := by
  have h : ⇑(Algebra.ofId R C) = algebraMap R C := funext (Algebra.ofId_apply C)
  ext X
  rw [mem_range_endToMatrix_iff, Subalgebra.mem_comap, Subalgebra.mem_centralizer_iff,
    AlgHom.mapMatrix_apply, h, commute_iff_eq]
  simp only [Set.mem_singleton_iff, forall_eq]

end TauCeti.FGComoduleCat
