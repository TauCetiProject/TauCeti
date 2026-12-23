/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Action

/-!
# Faithfulness of the matrix action on coordinate vectors

Square matrices act on column vectors by `Matrix.mulVec` (`Mathlib.LinearAlgebra.Matrix.Action`).
This file packages `Matrix.ext_iff_smul` as the `FaithfulSMul` instance
`Matrix.instFaithfulSMul`: two square matrices that agree on every column vector are equal.
Combined with `Units.instFaithfulSMul` and `Units.nonZeroSubMul.faithfulSMul`, this yields
faithfulness of `GL n R` on both `n → R` and `Units.nonZeroSubMul (Matrix n n R) (n → R)`.
-/

public section

namespace Matrix

/-- Square matrices act faithfully on column vectors by `Matrix.mulVec`. -/
instance instFaithfulSMul {n R : Type*} [Fintype n] [DecidableEq n] [Semiring R] :
    FaithfulSMul (Matrix n n R) (n → R) :=
  ⟨Matrix.ext_iff_smul.2⟩

end Matrix
