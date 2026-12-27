/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Multiset.MapFold
import Mathlib.Data.Multiset.Basic

/-!
# Multisets fixed by an involution

Suppose `f` is involutive on the entries of a multiset `s`. Then `s` is stable under `f`
(`s.map f = s`) if and only if `s = t + p + p.map f`, where every entry of `t` is fixed
by `f` and no entry of `p` is fixed by `f`.

For a formal sum of simple Arthur parameters, take `f` to be duality or conjugate duality.
Each occurrence in `p` contributes one copy of a non-self-dual constituent and one of its dual,
so the two have equal multiplicity.
-/

public section

namespace Multiset

/-- If `f` is involutive on the entries of `s`, then mapping `f` preserves `s` if and only if
`s` splits into fixed entries `t` and a sum `p + p.map f` in which `p` selects one occurrence
from each pair of non-fixed occurrences. -/
theorem map_eq_self_iff_exists_eq_add_add_map {α : Type*} {f : α → α} {s : Multiset α}
    (hf : ∀ a ∈ s, f (f a) = a) :
    s.map f = s ↔ ∃ t p : Multiset α, (∀ a ∈ t, f a = a) ∧
      (∀ a ∈ p, f a ≠ a) ∧ s = t + p + p.map f := by
  constructor
  · induction s using Multiset.strongInductionOn with
    | _ s ih =>
      intro hs
      by_cases h : ∀ a ∈ s, f a = a
      · exact ⟨s, 0, h, by simp, by simp⟩
      push Not at h
      obtain ⟨a, ha, hn⟩ := h
      have hfa := hf a ha
      have hm := mem_map_of_mem f ha
      rw [hs] at hm
      obtain ⟨u, rfl⟩ := exists_cons_of_mem ha
      obtain ⟨v, rfl⟩ := exists_cons_of_mem ((mem_cons.mp hm).resolve_left hn)
      rw [map_cons, map_cons, hfa, cons_swap (f a) a, cons_inj_right, cons_inj_right] at hs
      have hv : v < a ::ₘ f a ::ₘ v := lt_trans (lt_cons_self _ _) (lt_cons_self _ _)
      obtain ⟨t, p, ht, hp, rfl⟩ := ih v hv (fun x hx => hf x (mem_of_le hv.le hx)) hs
      refine ⟨t, a ::ₘ p, ht, ?_, ?_⟩
      · simpa only [forall_mem_cons] using And.intro hn hp
      · simp only [map_cons, cons_add, add_cons]
        exact cons_swap _ _ _
  · rintro ⟨t, p, ht, _, rfl⟩
    have h₁ : t.map f = t := (map_congr rfl ht).trans (map_id' t)
    have h₂ : (p.map f).map f = p := by
      rw [map_map]
      refine (map_congr rfl ?_).trans (map_id' p)
      intro a ha
      simp only [Function.comp_apply]
      exact hf a (by simp [ha])
    simp only [map_add, h₁, h₂, Multiset.add_assoc]
    exact congrArg (t + ·) (Multiset.add_comm _ _)

end Multiset
