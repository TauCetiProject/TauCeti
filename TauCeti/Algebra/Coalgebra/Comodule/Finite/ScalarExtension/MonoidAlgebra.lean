/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.WeightSupport
import Mathlib.LinearAlgebra.TensorProduct.Projective

/-!
# Scalar extension of finite comodules over a monoid algebra

Let `A` be a commutative algebra over a commutative semiring `R`, and let `G` be a commutative
monoid. Scalar extension of finite comodules (`TauCeti.FGComoduleCat.baseChange`) sends comodules
over `R[G]` to comodules over `A ⊗[R] R[G]`. This file reads the result over `A[G]`, through
`A ⊗[R] R[G] ≃ A[G]`. When `G` is a commutative group, this is the scalar extension of finite
representations of the diagonalizable group `D(G)`.

## Main definitions

* `TauCeti.FGComoduleCat.monoidAlgebraBaseChange`: scalar extension from finite comodules over
  `R[G]` to finite comodules over `A[G]`, as a functor.

## Main results

* `TauCeti.FGComoduleCat.monoidAlgebraBaseChange_obj`: the scalar extension of `M` is `A ⊗[R] M`
  with the comodule structure `TauCeti.Comodule.monoidAlgebraBaseChange`.
* `TauCeti.FGComoduleCat.projective_monoidAlgebraBaseChange_obj`: scalar extension preserves
  projectivity of the underlying module.
* `TauCeti.Comodule.HasSplitWeight.monoidAlgebraBaseChange_obj` and
  `TauCeti.Comodule.HasWeightsIn.monoidAlgebraBaseChange_obj`: scalar extension preserves split
  weights, and it does not introduce new weights.
-/

public section

open CategoryTheory
open scoped TensorProduct

universe u v w x

namespace TauCeti.FGComoduleCat

/-- Base change of the coefficients, as a functor from finitely generated comodules over `R[G]` to
finitely generated comodules over `A[G]`. The underlying module of the image of `M` is `A ⊗[R] M`,
with the coaction `TauCeti.Comodule.monoidAlgebraBaseChange`. -/
noncomputable abbrev monoidAlgebraBaseChange (R : Type u) [CommSemiring R] (G : Type v)
    [CommMonoid G] (A : Type x) [CommSemiring A] [Algebra R A] :
    FGComoduleCat.{u, max u v, w} R (MonoidAlgebra R G) ⥤
      FGComoduleCat.{x, max x v, max x w} A (MonoidAlgebra A G) :=
  baseChange R (MonoidAlgebra R G) A ⋙
    corestrict (MonoidAlgebra.scalarTensorBialgEquiv R A (G := G)).toCoalgEquiv.toCoalgHom

/-- The scalar extension of `M` is the module `A ⊗[R] M` with the comodule structure
`TauCeti.Comodule.monoidAlgebraBaseChange`. -/
theorem monoidAlgebraBaseChange_obj {R : Type u} [CommSemiring R] {G : Type v} [CommMonoid G]
    (A : Type x) [CommSemiring A] [Algebra R A]
    (M : FGComoduleCat.{u, max u v, w} R (MonoidAlgebra R G)) :
    (monoidAlgebraBaseChange R G A).obj M =
      (letI := Comodule.monoidAlgebraBaseChange A (inferInstance : Comodule R (MonoidAlgebra R G) M)
       of (A ⊗[R] M)) := by
  rw [Comodule.monoidAlgebraBaseChange_def]
  rfl

/-- The underlying type of the scalar extension of `M` is `A ⊗[R] M`. -/
theorem monoidAlgebraBaseChange_obj_coe {R : Type u} [CommSemiring R] {G : Type v} [CommMonoid G]
    (A : Type x) [CommSemiring A] [Algebra R A]
    (M : FGComoduleCat.{u, max u v, w} R (MonoidAlgebra R G)) :
    ((monoidAlgebraBaseChange R G A).obj M : Type (max x w)) = (A ⊗[R] M) :=
  rfl

/-- Scalar extension preserves projectivity of the underlying module. -/
instance projective_monoidAlgebraBaseChange_obj {R : Type u} [CommSemiring R] {G : Type v}
    [CommMonoid G] (A : Type x) [CommSemiring A] [Algebra R A]
    (M : FGComoduleCat.{u, max u v, w} R (MonoidAlgebra R G)) [Module.Projective R M] :
    Module.Projective A ((monoidAlgebraBaseChange R G A).obj M) := by
  rw [monoidAlgebraBaseChange_obj]
  infer_instance

end TauCeti.FGComoduleCat

namespace TauCeti.Comodule

/-- Scalar extension of finite comodules over a monoid algebra preserves split weights. -/
theorem HasSplitWeight.monoidAlgebraBaseChange_obj {R : Type u} [CommSemiring R] {G : Type v}
    [CommMonoid G] {M : FGComoduleCat.{u, max u v, w} R (MonoidAlgebra R G)} {g : G}
    (h : HasSplitWeight R G M g) (A : Type x) [CommSemiring A] [Algebra R A] :
    HasSplitWeight A G ((FGComoduleCat.monoidAlgebraBaseChange R G A).obj M) g := by
  rw [FGComoduleCat.monoidAlgebraBaseChange_obj]
  exact h.monoidAlgebraBaseChange A

/-- Scalar extension of finite comodules over a monoid algebra does not introduce new weights. -/
theorem HasWeightsIn.monoidAlgebraBaseChange_obj {R : Type u} [CommRing R] {G : Type v}
    [CommMonoid G] {M : FGComoduleCat.{u, max u v, w} R (MonoidAlgebra R G)} {S : Set G}
    (h : HasWeightsIn R G M S) (A : Type x) [CommRing A] [Algebra R A] :
    HasWeightsIn A G ((FGComoduleCat.monoidAlgebraBaseChange R G A).obj M) S := by
  rw [FGComoduleCat.monoidAlgebraBaseChange_obj]
  exact h.monoidAlgebraBaseChange A

end TauCeti.Comodule
