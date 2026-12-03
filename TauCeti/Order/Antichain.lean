/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Antichain

import Mathlib.Order.Zorn

/-!
# Maximal antichain insertion and extension

This file provides Zorn-based extension results for Mathlib's `IsAntichain` and `IsMaxAntichain`
with respect to an arbitrary relation `r`, together with a maximality insertion criterion when `r`
is symmetric.

## Main results

* `IsAntichain.mem_of_maximal_of_forall_not`: if `A` is maximal among `r`-antichains contained
  in `D` for a symmetric relation `r`, then any `d ∈ D` unrelated to all members of `A` belongs
  to `A`.
* `IsAntichain.exists_maximal_isAntichain_subset_of_subset`: every `r`-antichain contained in `D`
  extends to an `r`-antichain maximal among `r`-antichains contained in `D`.
* `IsAntichain.exists_isMaxAntichain_superset`: every `r`-antichain extends to a maximal
  `r`-antichain.
-/

public section

open Set

namespace IsAntichain

section

variable {α : Type*} {r : α → α → Prop}

/-- If `A` is maximal among `r`-antichains contained in `D` for a symmetric relation `r`, then
any `d ∈ D` that is `r`-unrelated to every member of `A` already belongs to `A`. -/
theorem mem_of_maximal_of_forall_not [Std.Symm r] {D A : Set α} {d : α}
    (hA : IsAntichain r A) (hAD : A ⊆ D)
    (hmax : ∀ ⦃B⦄, B ⊆ D → IsAntichain r B → A ⊆ B → A = B)
    (hdD : d ∈ D) (hnot : ∀ q ∈ A, ¬ r d q) : d ∈ A := by
  have hins : IsAntichain r (insert d A) :=
    hA.insert_of_symm fun q hq _ ↦ hnot q hq
  exact hmax (insert_subset hdD hAD) hins (subset_insert d A) ▸ mem_insert d A

/-- Any `r`-antichain contained in `D` extends to an `r`-antichain contained in `D` that is
maximal among `r`-antichains contained in `D`. -/
theorem exists_maximal_isAntichain_subset_of_subset {D A₀ : Set α}
    (hA₀ : IsAntichain r A₀) (hA₀sub : A₀ ⊆ D) :
    ∃ A, A₀ ⊆ A ∧ A ⊆ D ∧ IsAntichain r A ∧
      ∀ ⦃B⦄, B ⊆ D → IsAntichain r B → A ⊆ B → A = B := by
  let S : Set (Set α) := {A | A₀ ⊆ A ∧ A ⊆ D ∧ IsAntichain r A}
  have hzorn : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ ub ∈ S, ∀ s ∈ c, s ⊆ ub := by
    intro c hcS hc ⟨s₀, hs₀⟩
    refine ⟨⋃₀ c, ⟨fun x hx ↦ mem_sUnion_of_mem ((hcS hs₀).1 hx) hs₀,
      sUnion_subset fun s hs ↦ (hcS hs).2.1, ?_⟩, fun s hs ↦ subset_sUnion_of_mem hs⟩
    rintro x ⟨s₁, hs₁, hxs₁⟩ y ⟨s₂, hs₂, hys₂⟩ hne
    rcases hc.total hs₁ hs₂ with h₁₂ | h₂₁
    · exact (hcS hs₂).2.2 (h₁₂ hxs₁) hys₂ hne
    · exact (hcS hs₁).2.2 hxs₁ (h₂₁ hys₂) hne
  obtain ⟨A, hA₀A, hAmax⟩ := zorn_subset_nonempty S hzorn A₀ ⟨Subset.rfl, hA₀sub, hA₀⟩
  exact ⟨A, hA₀A, hAmax.prop.2.1, hAmax.prop.2.2,
    fun B hBD hB hAB ↦ hAmax.eq_of_subset ⟨hA₀A.trans hAB, hBD, hB⟩ hAB⟩

/-- Every `r`-antichain extends to a maximal `r`-antichain. -/
theorem exists_isMaxAntichain_superset {A₀ : Set α} (hA₀ : IsAntichain r A₀) :
    ∃ A, A₀ ⊆ A ∧ IsMaxAntichain r A := by
  obtain ⟨A, hA₀A, _, hA, hmax⟩ := hA₀.exists_maximal_isAntichain_subset_of_subset (subset_univ A₀)
  exact ⟨A, hA₀A, hA, fun B hB hAB ↦ hmax (subset_univ B) hB hAB⟩

end

end IsAntichain
