/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Setoid.Basic
import Mathlib.Data.Fintype.EquivFin

/-!
# Enumerating a union of classes of an equivalence relation, class by class

Let `r` be an equivalence relation on a finite type and `s` a union of classes of `r`. An ordered
product over `s` in a noncommutative group is often computed class by class, with a prescribed
order inside each class. This needs an enumeration of `s` without repetitions that is a
concatenation of enumerations of the classes.

## Main results

* `Setoid.exists_nodup_flatten_forall_mem_iff`: if `enum a` enumerates the class of `a` without
  repetitions for every `a ∈ s`, then `s` is enumerated without repetitions by the concatenation
  of a list of lists `enum a`, one for each class in `s`.
-/

public section

namespace Setoid

variable {α : Type*} [Finite α]

/-- **Enumeration of a union of classes, class by class.** Let `r` be an equivalence relation on a
finite type, `s` a set containing the class of each of its elements, and `enum a`, for `a ∈ s`, a
list enumerating the class of `a` without repetitions. There is a list of lists `L` whose
concatenation enumerates the elements of `s` without repetitions and each of whose members is
`enum a` for some `a ∈ s`. The lists `enum a` and `enum b` of two related elements may differ:
one of them is used for the whole class. -/
theorem exists_nodup_flatten_forall_mem_iff (r : Setoid α) {s : Set α}
    (hs : ∀ a ∈ s, ∀ b, r a b → b ∈ s) {enum : α → List α} (hnodup : ∀ a ∈ s, (enum a).Nodup)
    (hmem : ∀ a ∈ s, ∀ b, b ∈ enum a ↔ r a b) :
    ∃ L : List (List α), L.flatten.Nodup ∧ (∀ a, a ∈ L.flatten ↔ a ∈ s) ∧
      ∀ l ∈ L, ∃ a ∈ s, enum a = l := by
  classical
  cases nonempty_fintype α
  -- The classes that meet `s`; each is enumerated from its chosen representative `c.out`.
  let C : Finset (Quotient r) := (Finset.univ.filter (· ∈ s)).image (Quotient.mk r)
  have hC (a : α) : Quotient.mk r a ∈ C ↔ a ∈ s := by
    simp only [C, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb, hba⟩ => hs b hb a (Quotient.exact hba), fun ha => ⟨a, ha, rfl⟩⟩
  have hout {c : Quotient r} (hc : c ∈ C) : c.out ∈ s := (hC c.out).mp (by rwa [Quotient.out_eq])
  have hblk {c : Quotient r} (hc : c ∈ C) (b : α) : b ∈ enum c.out ↔ Quotient.mk r b = c := by
    rw [hmem _ (hout hc), ← Quotient.eq (r := r), Quotient.out_eq, eq_comm]
  refine ⟨C.toList.map fun c => enum c.out, ?_, fun a => ?_, fun l hl => ?_⟩
  · refine List.nodup_flatten.mpr ⟨fun l hl => ?_, ?_⟩
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
      exact hnodup _ (hout (Finset.mem_toList.mp hc))
    · refine List.pairwise_map.mpr ((Finset.nodup_toList C).imp_of_mem fun {c d} hc hd hcd => ?_)
      exact List.disjoint_left.mpr fun b hb hb' => hcd <|
        ((hblk (Finset.mem_toList.mp hc) b).mp hb).symm.trans
          ((hblk (Finset.mem_toList.mp hd) b).mp hb')
  · simp only [List.mem_flatten, List.mem_map, Finset.mem_toList]
    constructor
    · rintro ⟨_, ⟨c, hc, rfl⟩, ha⟩
      exact (hC a).mp (by rwa [(hblk hc a).mp ha])
    · exact fun ha => ⟨_, ⟨_, (hC a).mpr ha, rfl⟩, (hblk ((hC a).mpr ha) a).mpr rfl⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hl
    exact ⟨c.out, hout (Finset.mem_toList.mp hc), rfl⟩

end Setoid
