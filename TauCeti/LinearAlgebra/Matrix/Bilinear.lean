/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.GroupTheory.GroupAction.Ring

/-!
# Biadditive matrix operations

Matrix multiplication as a pairing of additive monoids for use in convolution.
-/

public section

namespace Matrix

/-- Matrix multiplication as a biadditive map. -/
def mulAddMonoidHom {R m n l : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype n] :
    Matrix m n R →+ Matrix n l R →+ Matrix m l R :=
  LinearMap.toAddMonoidHom'.comp
    (mulLinearMap ℕ).toAddMonoidHom

@[simp] theorem mulAddMonoidHom_apply {R m n l : Type*}
    [NonUnitalNonAssocSemiring R] [Fintype n]
    (A : Matrix m n R) (B : Matrix n l R) : mulAddMonoidHom A B = A * B := (rfl)

end Matrix
