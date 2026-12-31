/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Generation
import TauCeti.GroupTheory.GroupAction.TwoTransitive.DoubleCoset

/-!
# The order of the Suzuki groups

Let `q = 2^(2m+1)` and let `Sz(q)` be `TauCeti.suzukiGroup m`, with its unipotent subgroup `U` of
the elements `u(a, b)` and its Borel subgroup `B` of the products `h(κ) u(a, b)`. The parameters are
unique, so `U` has order `q²` and `B` has order `q² (q - 1)`.

For `m ≠ 0`, the Bruhat decomposition is `Sz(q) = B ∪ U w B`, with `w` the Weyl element, and the
factor `u` of a product `u w b` is unique. So `B` has `q² + 1` cosets.

## Main results

* `TauCeti.Suzuki.natCard_suzukiGroup_quotient_borelSubgroupOf`,
  `TauCeti.Suzuki.natCard_suzukiGroup`: the group `B` has `q² + 1` cosets and `Sz(q)` has order
  `q² (q² + 1) (q - 1)`, for `m ≠ 0`.

## References

* P. J. Cameron, *Notes on classical groups*, §7.2, Theorem 7.4 and the remarks after it, p. 80.
* M. Suzuki, *On a class of doubly transitive groups*, Annals of Mathematics **75** (1962),
  105--145.
-/

public section

namespace TauCeti.Suzuki

/-- **The Borel subgroup of `Sz(q)` has `q² + 1` cosets**, for `q = 2^(2m+1)` and `m ≠ 0`. -/
theorem natCard_suzukiGroup_quotient_borelSubgroupOf {m : ℕ} (hm : m ≠ 0) :
    Nat.card (suzukiGroup m ⧸ borelSubgroupOf m) = (2 ^ (2 * m + 1)) ^ 2 + 1 := by
  rw [Subgroup.natCard_quotient_eq_one_add_natCard_of_mem_or_mem_doubleCoset
    (unipotentSubgroupOf_le_borelSubgroupOf m) (weylOf_notMem_borelSubgroupOf m)
    (mem_borelSubgroupOf_or_mem_doubleCoset_unipotentSubgroupOf hm)
    fun _ hu _ hu' _ hb _ hb' ↦ eq_of_mul_weylOf_mul_eq hu hu' hb hb',
    natCard_unipotentSubgroupOf, add_comm]

/-- **The Suzuki group `Sz(q)` has order `q² (q² + 1) (q - 1)`**, for `q = 2^(2m+1)`, `m ≠ 0`. -/
theorem natCard_suzukiGroup {m : ℕ} (hm : m ≠ 0) :
    Nat.card (suzukiGroup m) =
      (2 ^ (2 * m + 1)) ^ 2 * ((2 ^ (2 * m + 1)) ^ 2 + 1) * (2 ^ (2 * m + 1) - 1) := by
  rw [(borelSubgroupOf m).card_eq_card_quotient_mul_card_subgroup,
    natCard_suzukiGroup_quotient_borelSubgroupOf hm, natCard_borelSubgroupOf]
  ring

/-- The Borel subgroup of `Sz(8)` has `65` cosets, and `Sz(8)` has order `29120 = 64 · 65 · 7`. -/
example : Nat.card (suzukiGroup 1 ⧸ borelSubgroupOf 1) = 65 ∧ Nat.card (suzukiGroup 1) = 29120 := by
  norm_num [natCard_suzukiGroup_quotient_borelSubgroupOf, natCard_suzukiGroup]

end TauCeti.Suzuki
