/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Ideal

/-!
# A Lie subalgebra acts on an ideal by derivations

A Lie subalgebra `H` of `L` acts on a Lie ideal `S` of `L`, and on every `L`-module, by restricting
the actions of `L`. These actions are compatible: `H` acts on every `L`-module through derivations
of the action of `S`, and in particular acts on `S` by derivations. Mathlib records the analogous
towers `IsLieTower L I M` and `IsLieTower I L M` for an ideal `I`, and `IsLieTower L' L M` for a
Lie subalgebra `L'`, but not this one.

## Main results

* `LieIdeal.instIsLieTower`: `H` acts on an `L`-module through derivations of the action of `S`.
* `LieIdeal.instIsLieTowerSelf`: `H` acts on `S` by derivations.
-/

public section

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (S : LieIdeal R L) (H : LieSubalgebra R L)

/-- A Lie subalgebra `H` acts on an `L`-module through derivations of the action of an ideal `S`,
both actions being restricted from that of `L`. -/
instance instIsLieTower {M : Type*} [AddCommGroup M] [LieRingModule L M] : IsLieTower H S M where
  leibniz_lie y x m := leibniz_lie (y : L) (x : L) m

/-- A Lie subalgebra `H` acts on an ideal `S` by derivations. -/
instance instIsLieTowerSelf : IsLieTower H S S where
  leibniz_lie y x z := Subtype.ext (leibniz_lie (y : L) (x : L) (z : L))

end LieIdeal
