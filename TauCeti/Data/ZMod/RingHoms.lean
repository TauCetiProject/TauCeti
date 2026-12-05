/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Data.ZMod.Basic

/-!
# Ring homomorphisms and equivalences involving `ZMod`

The canonical map from `ℤ` to `ZMod n` is surjective, including at modulus zero.
The instance makes semilinear submodule images along integer reduction available.
For any ring equivalence `e : k ≃+* ZMod m`, `(m : ℤ)` casts to `0` in `k`
(`RingEquiv.intCast_eq_zero_of_zmod`).
-/

public section

namespace ZMod

/-- Integer reduction is surjective for every modulus. -/
instance (n : ℕ) : RingHomSurjective (Int.castRingHom (ZMod n)) :=
  ⟨intCast_surjective⟩

end ZMod

namespace RingEquiv

/-- If a ring `k` is isomorphic to `ZMod m` via `e`, then `(m : ℤ)` casts to `0` in `k`. -/
theorem intCast_eq_zero_of_zmod {k : Type*} [NonAssocRing k] {m : ℕ} (e : k ≃+* ZMod m) :
    ((m : ℤ) : k) = 0 :=
  e.injective (by rw [map_intCast, Int.cast_natCast, ZMod.natCast_self, map_zero])

end RingEquiv
