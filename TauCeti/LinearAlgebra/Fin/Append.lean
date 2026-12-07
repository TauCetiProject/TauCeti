/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Appending coordinate vectors linearly

Mathlib's `Fin.appendEquiv` identifies `(Fin m → α) × (Fin n → α)` with `Fin (m + n) → α` by
appending the two tuples; its inverse splits a tuple into its first `m` and its last `n`
coordinates. For a module `M` this identification is linear.

## Main definitions

* `Fin.appendLinearEquiv R M m n`: `Fin.appendEquiv` as an `R`-linear equivalence
  `(Fin m → M) × (Fin n → M) ≃ₗ[R] (Fin (m + n) → M)`.
-/

@[expose] public section

namespace Fin

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- `Fin.appendEquiv` as a linear equivalence: appending `(x, y)` to `Fin.append x y`, with
inverse splitting a tuple into its first `m` and its last `n` coordinates. -/
@[simps apply symm_apply_fst symm_apply_snd]
def appendLinearEquiv (m n : ℕ) : ((Fin m → M) × (Fin n → M)) ≃ₗ[R] (Fin (m + n) → M) where
  toFun x := Fin.append x.1 x.2
  invFun y := (fun i ↦ y (castAdd n i), fun i ↦ y (natAdd m i))
  left_inv := (appendEquiv m n).left_inv
  right_inv := (appendEquiv m n).right_inv
  map_add' x y := funext <| Fin.addCases (by simp) (by simp)
  map_smul' c x := funext <| Fin.addCases (by simp) (by simp)

/-- The underlying equivalence of `Fin.appendLinearEquiv` is `Fin.appendEquiv`. -/
@[simp]
theorem toEquiv_appendLinearEquiv (m n : ℕ) :
    (appendLinearEquiv R M m n).toEquiv = appendEquiv m n :=
  rfl

end Fin
