/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Northcott
public import Mathlib.Topology.Order.OrderClosed

/-!
# Gaps and right-constancy for Northcott functions

The values of a Northcott function `f` into a linear order leave a gap above every point that is not
a maximum (`Northcott.exists_gt_forall_lt_imp_le`). Hence, in a linearly ordered topological space
with closed upper rays (`ClosedIciTopology`), the sublevel sets `{i | f i ≤ t}` are eventually
constant as `t → r⁺` (`Northcott.eventuallyEq_setOf_le_nhdsGE`).
-/

public section

namespace Northcott

open Filter
open scoped Topology

/-- **A gap above every value.** The values of a Northcott function `f` into a linear order are
discrete from above: above every `r` that is not a maximum there is `r' > r` such that no value
`f i` lies in the open interval `(r, r')`. If some value lies above `r`, then the least such value,
given by Mathlib's `Northcott.exists_min_image`, is a possible `r'`. -/
theorem exists_gt_forall_lt_imp_le {ι α : Type*} [LinearOrder α] (f : ι → α) [Northcott f] {r : α}
    (hr : ∃ R, r < R) : ∃ r' > r, ∀ i, r < f i → r' ≤ f i := by
  rcases ({i | r < f i} : Set ι).eq_empty_or_nonempty with hs | hs
  · obtain ⟨r', hr'⟩ := hr
    exact ⟨r', hr', fun i hi ↦ absurd (hs ▸ hi : i ∈ (∅ : Set ι)) (Set.notMem_empty i)⟩
  · obtain ⟨a, ha, hmin⟩ := exists_min_image f _ hs
    exact ⟨f a, ha, hmin⟩

/-- For a Northcott function into a linearly ordered topological space with closed upper rays, the
sublevel sets `{i | f i ≤ t}` are eventually equal to `{i | f i ≤ r}` as `t → r⁺`. If `r` is not a
maximum, this holds for `t` in the gap above `r` from `Northcott.exists_gt_forall_lt_imp_le`, which
rests on Mathlib's `Northcott.exists_min_image`. -/
theorem eventuallyEq_setOf_le_nhdsGE {ι α : Type*} [LinearOrder α] [TopologicalSpace α]
    [ClosedIciTopology α] (f : ι → α) [Northcott f] (r : α) :
    (fun t ↦ {i : ι | f i ≤ t}) =ᶠ[𝓝[≥] r] fun _ ↦ {i : ι | f i ≤ r} := by
  by_cases hr : ∃ R, r < R
  · obtain ⟨r', hr', hgap⟩ := exists_gt_forall_lt_imp_le f hr
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hr')] with t hrt ht
    ext i
    exact ⟨fun h ↦ le_of_not_gt fun hi ↦ (ht.trans_le (hgap i hi)).not_ge h, fun h ↦ h.trans hrt⟩
  · filter_upwards [self_mem_nhdsWithin] with t hrt
    rw [le_antisymm (le_of_not_gt fun h ↦ hr ⟨t, h⟩) hrt]

end Northcott
