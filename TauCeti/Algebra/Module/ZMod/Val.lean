/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.ZMod

/-!
# Scaling an `N`-torsion group by representatives of residues modulo `N`

For positive `N`, a residue acts on a `ZMod N`-module by its least natural representative.

In an additive group `X` killed by `N`, the natural-number multiple `a.val • x` by the
representative `a.val` of a residue `a : ZMod N` is the action of `a` in the module structure
`AddCommGroup.zmodModule`. These lemmas record the resulting multiplicativity without choosing that
module structure, so they apply to groups, such as cohomology groups, that carry their own scalar
actions.

## Main results

* `ZMod.smul_eq_val_nsmul`: on a module, a residue acts by its natural representative.
* `ZMod.val_nsmul_val_nsmul`: `a.val • b.val • x = (a * b).val • x`.
* `ZMod.val_one_nsmul`: `(1 : ZMod N).val • x = x`.
-/

public section

namespace ZMod

variable {N : ℕ} [NeZero N] {X : Type*}

/-- A residue modulo a positive integer acts on a module by its least natural representative. -/
theorem smul_eq_val_nsmul [AddCommMonoid X] [Module (ZMod N) X] (a : ZMod N) (x : X) :
    a • x = a.val • x := by
  rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val]

variable [AddCommGroup X]

/-- In a group killed by `N`, scaling by representatives of `a` and `b` in `ℤ/N` is scaling by a
representative of `a b`. -/
theorem val_nsmul_val_nsmul (hX : ∀ x : X, N • x = 0) (a b : ZMod N) (x : X) :
    a.val • b.val • x = (a * b).val • x := by
  let := AddCommGroup.zmodModule hX
  simp only [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val, mul_smul]

/-- In a group killed by `N`, scaling by the representative of `1` in `ℤ/N` is the identity. -/
theorem val_one_nsmul (hX : ∀ x : X, N • x = 0) (x : X) : (1 : ZMod N).val • x = x := by
  let := AddCommGroup.zmodModule hX
  rw [← Nat.cast_smul_eq_nsmul (ZMod N), ZMod.natCast_zmod_val, one_smul]

end ZMod
