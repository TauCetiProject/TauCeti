/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis

/-!
# The number of bases of a module

A linear equivalence from a module `V` with a basis `b` indexed by `ι` is determined by the image of
`b`, which can be any basis indexed by `ι` of the target. So `b` identifies the linear equivalences
`V ≃ₗ[k] V'` with the bases of `V'` indexed by `ι`. For `V' = V` and `ι` finite, this shows that `V`
has as many bases indexed by `ι` as there are invertible `ι × ι` matrices.

## Main definitions and results

* `Module.Basis.linearEquivEquiv`: the bijection `(V ≃ₗ[k] V') ≃ Module.Basis ι k V'` sending `e` to
  the image `b.map e` of the given basis `b` of `V`.
* `Module.Basis.natCard_eq_natCard_GL`: a module with a basis indexed by a finite type `ι` has as
  many bases indexed by `ι` as there are invertible `ι × ι` matrices.
-/

public section

namespace Module.Basis

section Semiring

variable {k V V' ι : Type*} [Semiring k] [AddCommMonoid V] [Module k V] [AddCommMonoid V']
  [Module k V']

/-- Given a basis `b` of `V` indexed by `ι`, every basis of `V'` indexed by `ι` is the image of `b`
under exactly one linear equivalence from `V` to `V'`. -/
noncomputable def linearEquivEquiv (b : Basis ι k V) : (V ≃ₗ[k] V') ≃ Basis ι k V' where
  toFun e := b.map e
  invFun b' := b.equiv b' (Equiv.refl ι)
  left_inv e := b.ext' fun i ↦ by simp
  right_inv b' := by ext i; simp

@[simp]
theorem linearEquivEquiv_apply (b : Basis ι k V) (e : V ≃ₗ[k] V') :
    b.linearEquivEquiv e = b.map e := (rfl)

@[simp]
theorem linearEquivEquiv_symm_apply (b : Basis ι k V) (b' : Basis ι k V') :
    b.linearEquivEquiv.symm b' = b.equiv b' (Equiv.refl ι) := (rfl)

end Semiring

/-- A module with a basis indexed by `ι` has as many bases indexed by `ι` as there are invertible
`ι × ι` matrices. Both numbers are `0` when they are infinite. -/
theorem natCard_eq_natCard_GL {k V ι : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    [Fintype ι] [DecidableEq ι] (b : Basis ι k V) :
    Nat.card (Basis ι k V) = Nat.card (GL ι k) :=
  Nat.card_congr (b.linearEquivEquiv.symm.trans (LinearEquiv.toMatrixGLEquiv b b))

end Module.Basis
