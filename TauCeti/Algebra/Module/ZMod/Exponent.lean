/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod
public import Mathlib.GroupTheory.Exponent

/-!
# The exponent of a commutative monoid whose additive copy is a `ℤ/nℤ`-module

Scalars from `ZMod n` act on a `ZMod n`-module, so `n` kills it. Written multiplicatively, a
commutative monoid whose additive copy carries a `ZMod n`-module structure therefore has exponent
dividing `n`; for a prime `n` it is elementary abelian. This is the converse of
`AddCommMonoid.zmodModule` and `AddCommGroup.zmodModule`, which build the module structure out of
that divisibility, and it is what recovers the group-theoretic hypothesis from a module structure
that some other construction supplied. The additive form is the same statement, through
`AddMonoid.exponent_additive`.

In the other direction, the multiplicative copy of a `ZMod n`-module has exponent dividing `n`:
the `n`-th power of each of its elements is trivial.

## Main results

* `TauCeti.exponent_dvd_of_module_zmod`: a commutative monoid whose additive copy is a
  `ZMod n`-module has exponent dividing `n`.
* `Multiplicative.pow_eq_one_of_module_zmod`: the `n`-th power of an element of the multiplicative
  copy of a `ZMod n`-module is trivial.
-/

public section

namespace TauCeti

/-- A commutative monoid whose additive copy is a `ZMod n`-module has exponent dividing `n`, since
`n` kills every `ZMod n`-module. -/
theorem exponent_dvd_of_module_zmod {n : ℕ} {W : Type*} [CommMonoid W]
    [Module (ZMod n) (Additive W)] : Monoid.exponent W ∣ n :=
  Monoid.exponent_dvd_of_forall_pow_eq_one fun w ↦ Additive.ofMul.injective <| by
    rw [ofMul_pow, ofMul_one, ← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_self, zero_smul]

end TauCeti

/-- The `n`-th power of an element of the multiplicative copy of a `ZMod n`-module is trivial,
since `n` kills every `ZMod n`-module (`ZModModule.char_nsmul_eq_zero`). -/
theorem Multiplicative.pow_eq_one_of_module_zmod {n : ℕ} {G : Type*} [AddCommGroup G]
    [Module (ZMod n) G] (x : Multiplicative G) : x ^ n = 1 :=
  Multiplicative.toAdd.injective <| by
    rw [toAdd_pow, ZModModule.char_nsmul_eq_zero n, toAdd_one]
