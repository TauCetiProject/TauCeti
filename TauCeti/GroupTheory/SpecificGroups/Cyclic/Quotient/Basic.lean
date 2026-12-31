/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import TauCeti.GroupTheory.SpecificGroups.Cyclic.Index

/-!
# The quotient of a cyclic group by its `n`-th powers

Let `G` be a cyclic commutative group and `n` a natural number. The quotient `G ⧸ Gⁿ` of `G` by the
subgroup of `n`-th powers is again cyclic, and it has `gcd(n, #G)` elements, where `#G = 0` when `G`
is infinite. So it is isomorphic to `ZMod (gcd(n, #G))`, and to `ZMod n` when `n` divides `#G`.
This is how a finite cyclic group of order divisible by `n`, such as the unit group of a finite
field with `q ≡ 1 (mod n)`, is reduced modulo `n`. The isomorphism is not canonical: it depends on
a choice of generator.

## Main results

* `IsCyclic.modRangePowMonoidHomMulEquiv`: for a cyclic group `G` and `gcd(n, #G) = m`, an
  isomorphism `G ⧸ Gⁿ ≃* Multiplicative (ZMod m)`.
-/

public section

namespace IsCyclic

/-- Every quotient of a cyclic group is cyclic. -/
instance quotient {G : Type*} [Group G] [IsCyclic G] (H : Subgroup G) [H.Normal] :
    IsCyclic (G ⧸ H) :=
  isCyclic_of_surjective (QuotientGroup.mk' H) (QuotientGroup.mk'_surjective H)

variable {G : Type*} [CommGroup G] [IsCyclic G]

/-- **The quotient of a cyclic group by its `n`-th powers.** For a cyclic group `G` and
`m = gcd(n, #G)` (with `#G = 0` for infinite `G`), `G ⧸ Gⁿ` is isomorphic to `ZMod m`. In
particular `G ⧸ Gⁿ ≃* Multiplicative (ZMod n)` when `n` divides `#G` (take `Nat.gcd_eq_left`).
The isomorphism is the one of Mathlib's `mulEquivOfCyclicCardEq`, so it depends on a choice of
generators. -/
noncomputable def modRangePowMonoidHomMulEquiv {n m : ℕ} (h : n.gcd (Nat.card G) = m) :
    G ⧸ (powMonoidHom n : G →* G).range ≃* Multiplicative (ZMod m) :=
  mulEquivOfCyclicCardEq <| by
    simp [← Subgroup.index_eq_card, index_powMonoidHom_range_eq_gcd, h,
      Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod m) ≃ ZMod m)]

end IsCyclic
