/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.Finite.Corestrict.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Finite.ScalarExtension.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Descent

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
-/

public section

open CategoryTheory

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

end TauCeti.FGComoduleCat
