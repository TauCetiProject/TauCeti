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

public section

namespace Fin

variable (R M : Type*) [Semiring R] [AddCommMonoid M] [Module R M]

/-- `Fin.appendEquiv` as a linear equivalence: appending `(x, y)` to `Fin.append x y`, with
inverse splitting a tuple into its first `m` and its last `n` coordinates. -/
def appendLinearEquiv (m n : ℕ) : ((Fin m → M) × (Fin n → M)) ≃ₗ[R] (Fin (m + n) → M) :=
  { appendEquiv m n with
    map_add' x y := funext <| Fin.addCases (by simp) (by simp)
    map_smul' c x := funext <| Fin.addCases (by simp) (by simp) }

variable {R M}

/-- `Fin.appendLinearEquiv` appends the two tuples. -/
@[simp]
theorem appendLinearEquiv_apply {m n : ℕ} (x : (Fin m → M) × (Fin n → M)) :
    appendLinearEquiv R M m n x = Fin.append x.1 x.2 :=
  (rfl)

/-- The first component of the inverse of `Fin.appendLinearEquiv` keeps the first `m`
coordinates. -/
@[simp]
theorem appendLinearEquiv_symm_apply_fst {m n : ℕ} (y : Fin (m + n) → M) (i : Fin m) :
    ((appendLinearEquiv R M m n).symm y).1 i = y (castAdd n i) :=
  (rfl)

/-- The second component of the inverse of `Fin.appendLinearEquiv` keeps the last `n`
coordinates. -/
@[simp]
theorem appendLinearEquiv_symm_apply_snd {m n : ℕ} (y : Fin (m + n) → M) (i : Fin n) :
    ((appendLinearEquiv R M m n).symm y).2 i = y (natAdd m i) :=
  (rfl)

variable (R M) in
/-- The underlying equivalence of `Fin.appendLinearEquiv` is `Fin.appendEquiv`. -/
@[simp]
theorem toEquiv_appendLinearEquiv (m n : ℕ) :
    (appendLinearEquiv R M m n).toEquiv = appendEquiv m n :=
  (rfl)

end Fin
