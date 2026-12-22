/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.JordanChevalley.Matrix
public import TauCeti.RingTheory.Nilpotent.Log

/-!
# Finite logarithms and the multiplicative Jordan decomposition

Over a field of characteristic zero the semisimple factor commutes with the finite
logarithm of the unipotent factor.
-/

public section

namespace Matrix.GeneralLinearGroup

variable {K n : Type*} [Field K] [Fintype n] [DecidableEq n]

/-- The semisimple factor commutes with the logarithm of the unipotent factor. -/
theorem commute_semisimplePart_log_unipotentPart [CharZero K] (C : GL n K) :
    Commute (semisimplePart C : Matrix n n K)
      (IsNilpotent.log (unipotentPart C : Matrix n n K)) :=
  ((commute_semisimplePart_unipotentPart C).map (Units.coeHom _)).nilpotentLog_right

end Matrix.GeneralLinearGroup
