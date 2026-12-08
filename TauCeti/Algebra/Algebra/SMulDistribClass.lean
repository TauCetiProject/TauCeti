/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Basic

/-!
# Semilinear actions are linear over the fixed scalars

Let `G` act on an `A`-algebra `B` by `A`-algebra automorphisms. A *semilinear* action of `G` on a
`B`-module `N` is a distributive action with `g • (b • n) = (g • b) • (g • n)` (Mathlib's
`SMulDistribClass G B N`). Since `G` fixes the image of `A` in `B`, such an action commutes with
the action of `A`, so the invariants of `N` form an `A`-submodule.

The statement only needs scalars `A` acting on `B` and `N` compatibly (`IsScalarTower A B N`) and
fixed by `G` (`SMulCommClass G A B`), so it also applies when `A` is not commutative or `B` is
not an `A`-algebra, for example to the action of a submonoid of `G`.

## Main results

* `TauCeti.MulSemiringAction.smulCommClass_of_smulDistribClass`: a `B`-semilinear action is
  `A`-linear.
-/

public section

namespace TauCeti.MulSemiringAction

variable (A B G : Type*) [Monoid B] [Monoid G] [MulDistribMulAction G B] [SMul A B]
  [SMulCommClass G A B]

/-- A `B`-semilinear action of `G` on `N` is `A`-linear, since `G` fixes the scalars `A`. Thus
the invariants of `N` form an `A`-submodule. -/
theorem smulCommClass_of_smulDistribClass (N : Type*) [MulAction B N] [SMul A N]
    [IsScalarTower A B N] [SMul G N] [SMulDistribClass G B N] :
    SMulCommClass G A N where
  smul_comm g a n := by
    calc g • a • n = g • (a • (1 : B)) • n := by rw [smul_one_smul]
      _ = (g • a • (1 : B)) • g • n := smul_distrib_smul g _ n
      _ = (a • (1 : B)) • g • n := by rw [smul_comm g a (1 : B), smul_one]
      _ = a • g • n := smul_one_smul B a (g • n)

end TauCeti.MulSemiringAction
