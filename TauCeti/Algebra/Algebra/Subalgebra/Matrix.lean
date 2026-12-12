/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Matrix

/-!
# Matrix subalgebras

This file complements the `Subalgebra.matrix` API of `Mathlib.Algebra.Algebra.Subalgebra.Matrix`.

## Main results

* `Subalgebra.mem_matrix`: membership in the matrix subalgebra `S.matrix` is entrywise membership.
* `Subring.mem_matrix`: the same for the matrix subring `S.matrix` of a subring `S`.
-/

public section

namespace Subalgebra

/-- A matrix lies in the matrix subalgebra `S.matrix` exactly when all its entries lie in `S`. -/
@[simp]
theorem mem_matrix {n R A : Type*} [Fintype n] [DecidableEq n] [CommSemiring R] [Semiring A]
    [Algebra R A] {S : Subalgebra R A} {M : Matrix n n A} : M ∈ S.matrix ↔ ∀ i j, M i j ∈ S :=
  .rfl

end Subalgebra

namespace Subring

/-- A matrix lies in the matrix subring `S.matrix` exactly when all its entries lie in `S`. -/
@[simp]
theorem mem_matrix {n R : Type*} [Fintype n] [DecidableEq n] [NonAssocRing R] {S : Subring R}
    {M : Matrix n n R} : M ∈ S.matrix ↔ ∀ i j, M i j ∈ S :=
  .rfl

end Subring
