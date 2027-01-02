/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfModule

/-!
# Scalar extension of the representation carried by an `A[G]`-module

Let `X` be an `A[G]`-module and `L` a commutative `A`-algebra. There are two forms of the scalar
extension of `X` to `L`. The `A[G]`-module `X ⊗[A] L` has `A[G]` acting on the left factor, and the
representation `Representation.baseChange L (Representation.ofModule' X)` has `G` acting on the
right factor of `L ⊗[A] X`. The two actions of `G` correspond under the symmetry of the tensor
product.

## Main results

* `TauCeti.Representation.baseChange_ofModule'_comm`: `TensorProduct.comm` intertwines the two
  actions.
-/

public section

open scoped TensorProduct MonoidAlgebra

namespace TauCeti.Representation

variable {A G L X : Type*} [CommSemiring A] [Monoid G] [CommSemiring L] [Algebra A L]
  [AddCommMonoid X] [Module A X] [Module A[G] X] [IsScalarTower A A[G] X]

/-- On `L ⊗[A] X`, a group element acts as on the `A[G]`-module `X ⊗[A] L`. -/
theorem baseChange_ofModule'_comm (g : G) (y : X ⊗[A] L) :
    _root_.Representation.baseChange L (_root_.Representation.ofModule' (k := A) (G := G) X) g
        (TensorProduct.comm A X L y) =
      TensorProduct.comm A X L (MonoidAlgebra.single g (1 : A) • y) := by
  induction y with
  | add y z hy hz => simp only [map_add, smul_add, hy, hz]
  | tmul x a => simp [TensorProduct.smul_tmul', _root_.Representation.baseChange_apply]

end TauCeti.Representation
