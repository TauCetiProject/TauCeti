/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Basis.LinearEquiv
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The number of bases of a module

A basis `b` of a module `V` indexed by `ι` identifies the linear automorphisms of `V` with the bases
of `V` indexed by `ι` (`Module.Basis.linearEquivEquiv`). For `ι` finite, this shows that `V` has as
many bases indexed by `ι` as there are invertible `ι × ι` matrices.

## Main results

* `Module.Basis.natCard_eq_natCard_GL`: a module with a basis indexed by a finite type `ι` has as
  many bases indexed by `ι` as there are invertible `ι × ι` matrices.
-/

public section

namespace Module.Basis

/-- A module with a basis indexed by `ι` has as many bases indexed by `ι` as there are invertible
`ι × ι` matrices. Both numbers are `0` when they are infinite. -/
theorem natCard_eq_natCard_GL {k V ι : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    [Fintype ι] [DecidableEq ι] (b : Basis ι k V) :
    Nat.card (Basis ι k V) = Nat.card (GL ι k) :=
  Nat.card_congr (b.linearEquivEquiv.symm.trans (LinearEquiv.toMatrixGLEquiv b b))

end Module.Basis
