/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Skeleton
public import TauCeti.CategoryTheory.Monoidal.TensorPow.Basic

/-!
# Tensor powers in the skeleton of a monoidal category

In the skeleton of a monoidal category `C`, the monoidal product is multiplication and the monoidal
unit is `1`. Consequently, passing to the skeleton sends `TauCeti.tensorPow X n` to the `n`-th
power `toSkeleton X ^ n` (`TauCeti.toSkeleton_tensorPow`).

## Main results

* `TauCeti.toSkeleton_tensorPow`: `toSkeleton (tensorPow X n) = toSkeleton X ^ n`.
* `CategoryTheory.Skeleton.unitOfTensorIso_pow_eq_one_iff`: the `n`-th power of the class of an
  invertible object is trivial if and only if its `n`-th tensor power is isomorphic to the unit.
-/

public section

open CategoryTheory MonoidalCategory

universe v u

namespace TauCeti

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Passing to the skeleton sends the `n`-th tensor power of an object to its `n`-th power in the
skeleton monoid. -/
@[simp]
theorem toSkeleton_tensorPow (X : C) (n : ℕ) :
    toSkeleton (tensorPow X n) = toSkeleton X ^ n := by
  induction n with
  | zero => exact Skeleton.one_eq.symm
  | succ n ih => rw [tensorPow_succ, Skeleton.toSkeleton_tensorObj, ih, pow_succ']

end TauCeti

/-- The `n`-th power of the unit of `Skeleton C` given by `X ⊗ Y ≅ 𝟙_ C` is trivial if and only if
the `n`-th tensor power of `X` is isomorphic to `𝟙_ C`. -/
theorem CategoryTheory.Skeleton.unitOfTensorIso_pow_eq_one_iff {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [BraidedCategory C] {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) (n : ℕ) :
    unitOfTensorIso e ^ n = 1 ↔ Nonempty (TauCeti.tensorPow X n ≅ 𝟙_ C) := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, val_unitOfTensorIso, ← TauCeti.toSkeleton_tensorPow,
    Units.val_one, one_eq, toSkeleton_eq_toSkeleton_iff]
