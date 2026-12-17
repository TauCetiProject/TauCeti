/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Action.Pi

/-!
# Commuting and distributing pointwise actions on Pi types

Mathlib's `Pi.smulCommClass'` makes a constant scalar `M` and a family `∀ i, α i` acting pointwise
on `∀ i, β i` commute, in that order. This file adds the mirrored instance, with the family acting
first, so that for instance the torus `ι → Circle` and the complex scalars commute on `ι → ℂ`.
It also adds the pointwise instance of `SMulDistribClass`, so that a monoid acting on a ring `A`
by ring endomorphisms acts semilinearly, coordinate by coordinate, on the free module `ι → A`.

## Main results

* `Pi.smulCommClass'''`: pointwise actions of `∀ i, α i` and `M` on `∀ i, β i` commute when they
  commute on each factor.
* `Pi.smulDistribClass`: a pointwise action of `M` on `∀ i, β i` distributes over a pointwise
  action of `R` when it does on each factor.
-/

public section

namespace Pi

variable {ι M : Type*} {α β : ι → Type*}

/-- Pointwise actions of a family `∀ i, α i` and of a constant `M` on `∀ i, β i` commute when they
commute on each factor. This is the mirror of `Pi.smulCommClass'`. -/
@[to_additive /-- Pointwise additive actions of a family `∀ i, α i` and of a constant `M` on
`∀ i, β i` commute when they commute on each factor. This is the mirror of
`Pi.vaddCommClass'`. -/]
instance smulCommClass''' [∀ i, SMul M (β i)] [∀ i, SMul (α i) (β i)]
    [∀ i, SMulCommClass (α i) M (β i)] : SMulCommClass (∀ i, α i) M (∀ i, β i) where
  smul_comm x y z := funext fun i ↦ smul_comm (x i) y (z i)

/-- A pointwise action of `M` on `∀ i, β i` distributes over a pointwise action of `R` when it
does on each factor: `g • (r • x) = (g • r) • (g • x)`. -/
instance smulDistribClass {R : Type*} [SMul M R] [∀ i, SMul M (β i)] [∀ i, SMul R (β i)]
    [∀ i, SMulDistribClass M R (β i)] : SMulDistribClass M R (∀ i, β i) where
  smul_distrib_smul g r x := funext fun i ↦ smul_distrib_smul g r (x i)

end Pi
