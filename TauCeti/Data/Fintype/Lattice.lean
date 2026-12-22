/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Lattice

/-!
# Positive lower bounds of finite families

A finite family `f : ι → α` in a linear order with no maximal element has a positive lower bound
for its positive values (`TauCeti.Finite.exists_pos_forall_le_of_pos`): the least positive value
`f i`, or any positive element of `α` if there is none. Applied to `|aᵢ|` it gives a positive
lower bound for the moduli of the nonzero (or of the negative) members of a finite real family.
-/

public section

namespace TauCeti

/-- The positive values of a finite family in a linear order with no maximal element have a
positive lower bound. -/
theorem Finite.exists_pos_forall_le_of_pos {ι α : Type*} [Finite ι] [LinearOrder α] [Zero α]
    [NoMaxOrder α] (f : ι → α) : ∃ c > 0, ∀ i, 0 < f i → c ≤ f i := by
  have := Fintype.ofFinite ι
  obtain hs | hs := (Finset.univ.filter fun i ↦ 0 < f i).eq_empty_or_nonempty
  · obtain ⟨c, hc⟩ := exists_gt (0 : α)
    rw [Finset.filter_eq_empty_iff] at hs
    exact ⟨c, hc, fun i hi ↦ absurd hi (hs (Finset.mem_univ i))⟩
  · obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image _ f hs
    exact ⟨f j, (Finset.mem_filter.1 hj).2, fun i hi ↦ hmin i (by simpa using hi)⟩

end TauCeti
