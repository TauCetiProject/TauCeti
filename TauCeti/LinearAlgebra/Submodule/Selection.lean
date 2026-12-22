/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Algebra.Module.Submodule.Basic
import Mathlib.Data.Finset.Dedup

/-!
# Testing containment in a family of submodules

Suppose that each family indexed by scalars has a member equal to the intersection of
its joins with all the other members. A single vector then tests containment of a finitely
generated submodule in any member of the original family.

For each scalar `t`, select a submodule that contains `v + t • w`. Each pair of distinct
parameters puts `w` in the corresponding join. The intersection condition puts `w` in one
selected submodule, which must then contain `v` as well.
-/

public section

namespace Submodule

variable {F R : Type*} [DivisionRing F] [AddCommGroup R] [Module F R] {ι : Type*}
  {K : ι → Submodule F R}

/-- For a cover with the pairwise intersection property below, one member
of the cover contains any specified finite list of vectors. -/
theorem exists_forall_list_mem_of_forall_exists_mem (E : Submodule F R)
    (hK : ∀ f : F → ι, ∃ i : F, ∀ v : R, (∀ j : F, j ≠ i →
      v ∈ K (f i) ⊔ K (f j)) → v ∈ K (f i))
    (hc : ∀ v ∈ E, ∃ i, v ∈ K i) (l : List R) (hl : ∀ v ∈ l, v ∈ E) :
    ∃ i, ∀ v ∈ l, v ∈ K i := by
  match l with
  | [] =>
    obtain ⟨i, _⟩ := hc 0 E.zero_mem
    exact ⟨i, by simp⟩
  | [v] => simpa using hc v (hl v (by simp))
  | v :: w :: l =>
    simp only [List.forall_mem_cons] at hl ⊢
    have h (t : F) : ∃ i, v + t • w ∈ K i ∧ ∀ x ∈ l, x ∈ K i := by
      simpa only [List.forall_mem_cons] using
        exists_forall_list_mem_of_forall_exists_mem E hK hc ((v + t • w) :: l) (by
          rw [List.forall_mem_cons]
          exact ⟨E.add_mem hl.1 (E.smul_mem t hl.2.1), hl.2.2⟩)
    choose f hf using h
    obtain ⟨i, hi⟩ := hK f
    have hw : w ∈ K (f i) := by
      apply hi
      intro j hj
      let S := K (f i) ⊔ K (f j)
      apply (S.smul_mem_iff (sub_ne_zero.mpr hj)).mp
      simpa only [sub_smul, add_sub_add_left_eq_sub] using S.sub_mem
        ((le_sup_right : K (f j) ≤ S) (hf j).1) ((le_sup_left : K (f i) ≤ S) (hf i).1)
    refine ⟨f i, ?_, hw, (hf i).2⟩
    simpa using (K (f i)).sub_mem (hf i).1 ((K (f i)).smul_mem i hw)
termination_by l.length

/-- A single vector tests containment of a finitely generated submodule
in any member of a family with the pairwise intersection property. -/
theorem exists_direction_forall_le
    (hK : ∀ f : F → ι, ∃ i : F, ∀ v : R, (∀ j : F, j ≠ i →
      v ∈ K (f i) ⊔ K (f j)) → v ∈ K (f i))
    (E : Submodule F R) (hE : E.FG) :
    ∃ v ∈ E, ∀ i, v ∈ K i → E ≤ K i := by
  by_contra! h
  let S := {i | ¬ E ≤ K i}
  let J (i : S) := K i.val
  have hc (v : R) (hv : v ∈ E) : ∃ i : S, v ∈ J i := by
    obtain ⟨i, hi, hne⟩ := h v hv
    exact ⟨⟨i, hne⟩, hi⟩
  obtain ⟨s, hs⟩ := hE
  have hsub : ∀ v ∈ s, v ∈ E := by
    rw [← hs]
    exact fun v hv ↦ Submodule.subset_span hv
  obtain ⟨i, hi⟩ := E.exists_forall_list_mem_of_forall_exists_mem (K := J)
    (fun f ↦ hK fun t ↦ (f t).val) hc s.toList (by simpa only [Finset.mem_toList] using hsub)
  apply i.property
  rw [← hs, Submodule.span_le]
  exact fun x hx ↦ hi x (Finset.mem_toList.mpr hx)

end Submodule
