/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Torsion
import TauCeti.GroupTheory.OrderOfElement.Basic

/-!
# Orders of elements in quotient groups

The quotient `G ⧸ N` of a group by a normal subgroup is torsion exactly when some positive power
of every element of `G` lies in `N` (`QuotientGroup.isMulTorsion_iff_exists_pow_mem`).

An injective homomorphism `φ : G →* H` preserves orders modulo normal subgroups: `φ g` has the same
order modulo `φ(N)` as `g` has modulo `N` (`QuotientGroup.orderOf_mk_map_of_injective`).
-/

public section

namespace QuotientGroup

variable {G : Type*} [Group G] {N : Subgroup G} [N.Normal]

/-- **A quotient group is torsion exactly when every element has a positive power in the
subgroup.** -/
@[to_additive /-- **A quotient additive group is torsion exactly when every element has a positive
multiple in the subgroup.** -/]
theorem isMulTorsion_iff_exists_pow_mem :
    IsMulTorsion (G ⧸ N) ↔ ∀ g : G, ∃ n : ℕ, 0 < n ∧ g ^ n ∈ N := by
  refine ⟨fun ht g ↦ ?_, fun h q ↦ ?_⟩
  · obtain ⟨n, hn, hg⟩ := isOfFinOrder_iff_pow_eq_one.1 (ht (g : G ⧸ N))
    rw [← mk_pow, eq_one_iff] at hg
    exact ⟨n, hn, hg⟩
  · induction q using induction_on with
    | H g =>
      obtain ⟨n, hn, hg⟩ := h g
      exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, by rw [← mk_pow, eq_one_iff]; exact hg⟩

/-- An injective homomorphism `φ` which carries the normal subgroup `N` onto the normal subgroup
`N'` preserves the orders of elements modulo `N` and `N'`. -/
@[to_additive /-- An injective homomorphism `φ` which carries the normal subgroup `N` onto the
normal subgroup `N'` preserves the additive orders of elements modulo `N` and `N'`. -/]
theorem orderOf_mk_map_of_injective {H : Type*} [Group H] {φ : G →* H}
    (hφ : Function.Injective φ) {N' : Subgroup H} [N'.Normal] (hN : N.map φ = N') (g : G) :
    orderOf (φ g : H ⧸ N') = orderOf (g : G ⧸ N) := by
  refine Nat.dvd_right_iff_eq.mp fun n ↦ ?_
  rw [orderOf_mk_dvd_iff_pow_mem, orderOf_mk_dvd_iff_pow_mem, ← map_pow, ← hN,
    Subgroup.mem_map_iff_mem hφ]

end QuotientGroup
