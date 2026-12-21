/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Int.TypeTags
public import Mathlib.Algebra.Ring.Action.Group
public import Mathlib.GroupTheory.GroupAction.Hom
import TauCeti.Algebra.Group.Action.Pow

/-!
# Equivariant homomorphisms for integer actions on rings

A ring homomorphism that commutes with the action of the generator of `Multiplicative ℤ`
intertwines the action of every integer.
-/

public section

namespace RingHom

/-- A ring homomorphism intertwining the shift generators is equivariant for the action of
the multiplicative integers. Its underlying ring homomorphism is definitionally the original
map. -/
@[expose] def toMulSemiringActionHomOfComp {K L : Type*} [Semiring K] [Semiring L]
    [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+* L)
    (hf : f.comp (MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (.ofAdd 1)) =
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (.ofAdd 1) : L →+* L).comp f) :
    K →+*[Multiplicative ℤ] L where
  toRingHom := f
  map_smul' j x := by
    exact TauCeti.apply_smul_of_apply_ofAdd_one_smul (DFunLike.congr_fun hf) j x

/-- The equivariant homomorphism acts by the original ring homomorphism. -/
@[simp] theorem toMulSemiringActionHomOfComp_apply {K L : Type*} [Semiring K] [Semiring L]
    [MulSemiringAction (Multiplicative ℤ) K] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+* L) (hf) (x : K) :
    toMulSemiringActionHomOfComp f hf x = f x := (rfl)

end RingHom
