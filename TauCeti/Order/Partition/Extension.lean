/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Partition.Equipartition
import Mathlib.Data.Finset.Max
import TauCeti.Order.Partition.Cover
import TauCeti.Order.Partition.Padding

/-!
# Extending an equipartition to a larger set

An equipartition of a nonempty finite set `s` extends to every finite set `t` containing `s`,
without changing the number of parts: distribute the elements of `t \ s` over the parts, always
adding to a smallest one. Every part of the new partition meets `s` in a part of the old one, so
the old parts are neither split nor merged. This is how the leftover elements of a construction
that produces parts of equal size are absorbed at the end.

When the `k` old parts all have the same size, a new part receives at most `⌈#(t \ s) / k⌉` elements
of `t \ s`.

## Main statements

* `Finpartition.IsEquipartition.exists_isEquipartition_inter_mem_parts`: the extension.
* `Finpartition.IsEquipartition.card_parts_mul_card_sdiff_lt`: the bound on the number of elements
  a part of an equipartition of `t` has outside `s`.
-/

public section

open Finset

namespace Finpartition

variable {α : Type*} [DecidableEq α] {s t : Finset α}

/-- One element `a` can be added to an equipartition of a nonempty set, by putting it into a
smallest part. -/
private theorem IsEquipartition.exists_insert {P : Finpartition s} (hP : P.IsEquipartition)
    (hs : s.Nonempty) {a : α} (ha : a ∉ s) :
    ∃ Q : Finpartition (insert a s), Q.IsEquipartition ∧ #Q.parts = #P.parts ∧
      ∀ Y ∈ Q.parts, Y.erase a ∈ P.parts := by
  obtain ⟨X, hX, hmin⟩ := exists_min_image P.parts card (P.parts_nonempty hs.ne_empty)
  have haP {Y : Finset α} (hY : Y ∈ P.parts) : a ∉ Y := fun h => ha (P.subset hY h)
  -- add the part `{a}`, then merge it with `X`
  let R : Finpartition (insert a s) :=
    P.extend (b := {a}) (singleton_nonempty a).ne_empty (disjoint_singleton_right.2 ha)
      (by rw [union_comm, ← insert_eq])
  have hR : R.parts = insert {a} P.parts := P.extend_parts ..
  have hXR : X ∈ R.parts := hR ▸ mem_insert_of_mem hX
  have haR : {a} ∈ R.parts := hR ▸ mem_insert_self _ _
  have hne : X ≠ {a} := fun h => haP hX (h ▸ mem_singleton_self a)
  have hparts {Y : Finset α} (hY : Y ∈ (R.mergeParts hXR haR).parts) :
      Y = insert a X ∨ Y ∈ P.parts := by
    simp only [parts_mergeParts, hR, mem_insert, mem_erase] at hY
    rcases hY with rfl | ⟨hYa, -, hY⟩
    · exact .inl (by rw [union_comm, ← insert_eq])
    · exact .inr (hY.resolve_left hYa)
  refine ⟨R.mergeParts hXR haR, ?_, ?_, fun Y hY => ?_⟩
  · intro Y Z hY hZ
    have hXa : #(insert a X) = #X + 1 := card_insert_of_notMem (haP hX)
    rcases hparts hY with rfl | hY <;> rcases hparts hZ with rfl | hZ
    · omega
    · have := hmin Z hZ
      omega
    · have := hP hY hX
      omega
    · exact hP hY hZ
  · have h₁ := R.card_parts_mergeParts_add_one hXR haR hne
    have h₂ : #R.parts = #P.parts + 1 := P.card_extend _ _
    omega
  · rcases hparts hY with rfl | hY
    · rwa [erase_insert (haP hX)]
    · rwa [erase_eq_of_notMem (haP hY)]

/-- An equipartition of a nonempty finite set `s` extends to an equipartition of any finite set
`t` containing `s` with the same number of parts, each of which meets `s` in a part of the given
one. -/
theorem IsEquipartition.exists_isEquipartition_inter_mem_parts {P : Finpartition s}
    (hP : P.IsEquipartition) (hs : s.Nonempty) (hst : s ⊆ t) :
    ∃ Q : Finpartition t, Q.IsEquipartition ∧ #Q.parts = #P.parts ∧
      ∀ Y ∈ Q.parts, Y ∩ s ∈ P.parts := by
  induction t using Finset.strongInduction with
  | H t ih =>
    obtain rfl | hlt := hst.eq_or_ssubset
    · exact ⟨P, hP, rfl, fun Y hY => by rwa [inter_eq_left.2 (P.subset hY)]⟩
    obtain ⟨a, hat, has⟩ := exists_of_ssubset hlt
    obtain ⟨Q, hQ, hcard, hQP⟩ := ih (t.erase a) (erase_ssubset hat) (subset_erase.2 ⟨hst, has⟩)
    obtain ⟨Q', hQ', hcard', hQQ⟩ :=
      hQ.exists_insert (hs.mono (subset_erase.2 ⟨hst, has⟩)) (notMem_erase a t)
    refine ⟨Q'.copy (insert_erase hat), hQ', hcard'.trans hcard, fun Y hY => ?_⟩
    have hYs : Y ∩ s = Y.erase a ∩ s := by
      rw [erase_inter, erase_eq_of_notMem fun h => has (mem_of_mem_inter_right h)]
    exact hYs ▸ hQP _ (hQQ Y hY)

/-- Let `Q` be an equipartition of `t` into `k` parts, and let `s ⊆ t` have `k * m` elements. A part
`Y` of `Q` that meets `s` in `m` elements has at most `⌈#(t \ s) / k⌉` elements outside `s`, stated
without division as `k * #(Y \ s) < #(t \ s) + k`. -/
theorem IsEquipartition.card_parts_mul_card_sdiff_lt {Q : Finpartition t}
    (hQ : Q.IsEquipartition) (hst : s ⊆ t) {m : ℕ} (hs : #s = #Q.parts * m) {Y : Finset α}
    (hY : Y ∈ Q.parts) (hYs : #(Y ∩ s) = m) :
    #Q.parts * #(Y \ s) < #(t \ s) + #Q.parts := by
  have ht : t.Nonempty := (Q.nonempty_of_mem_parts hY).mono (Q.subset hY)
  have h₁ : #Q.parts * #Y < #t + #Q.parts :=
    (Nat.mul_le_mul_left _ (le_sup (f := card) hY)).trans_lt (hQ.card_parts_mul_sup_card_lt ht)
  have h₂ := card_sdiff_add_card_eq_card hst
  rw [← card_sdiff_add_card_inter Y s, hYs, mul_add] at h₁
  omega

end Finpartition
