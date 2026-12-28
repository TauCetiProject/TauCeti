/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Prod

/-!
# Boxes of singletons

For a family `x` and a set `s` of indices, the box `s.pi fun i ↦ {x i}` consists of the families
that agree with `x` on `s`. Agreement on `s` is symmetric, and two families that agree on `s`
have the same box over `s`.

A property of sequences that depends only on the first `n` terms is the preimage of a set of
`n`-tuples under restriction to `Fin n`.

A property of arbitrary functions can be checked on functions factoring through a fixed map
and functions with a value outside that map's range.

## Main statements

* `Set.mem_pi_singleton_comm`: `y` agrees with `x` on `s` exactly when `x` agrees with `y` on `s`.
* `Set.pi_singleton_eq_of_mem`: if `y` agrees with `x` on `s`, the boxes of `x` and `y` over `s`
  coincide.
* `Set.eq_univ_of_pi_singleton_subset`: in a product of nontrivial types, a box contained in
  a singleton must constrain every coordinate.
* `Set.pi_compl_singleton_eq_range_update`: the families that agree with `x` off an index `i`
  are the updates of `x` at `i`.
* `Set.setOf_eq_preimage_restrict`: a property of sequences determined by the first `n` terms is
  the preimage of a set of `n`-tuples.
-/

public section

namespace Set

/-- Precomposition preserves membership in a constant product of sets. -/
theorem comp_mem_univ_pi_const {α β γ : Type*} {s : Set γ} {x : α → γ}
    (hx : x ∈ univ.pi fun _ ↦ s) (f : β → α) : x ∘ f ∈ univ.pi fun _ ↦ s :=
  mem_univ_pi.2 fun k ↦ mem_univ_pi.1 hx (f k)

variable {ι : Type*} {α : ι → Type*} {s : Set ι} {x y : ∀ i, α i}

/-- Agreement with `x` off `i` is the box of singletons over the complement of `{i}`. -/
theorem setOf_forall_ne_eq_pi_compl_singleton (i : ι) (x : ∀ j, α j) :
    {y | ∀ j, j ≠ i → y j = x j} = ({i}ᶜ : Set ι).pi fun j ↦ {x j} := by
  ext y
  simp [mem_pi]

/-- A family `y` agrees with `x` on `s` exactly when `x` agrees with `y` on `s`. -/
theorem mem_pi_singleton_comm : (y ∈ s.pi fun i ↦ {x i}) ↔ x ∈ s.pi fun i ↦ {y i} := by
  simp only [mem_pi, mem_singleton_iff]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- If `y` agrees with `x` on `s`, then the families agreeing with `y` on `s` are exactly those
agreeing with `x` on `s`. -/
theorem pi_singleton_eq_of_mem (h : y ∈ s.pi fun i ↦ {x i}) :
    (s.pi fun i ↦ {y i}) = s.pi fun i ↦ {x i} :=
  pi_congr rfl fun i hi ↦ by rw [mem_singleton_iff.1 (h i hi)]

/-- In a product of nontrivial types, agreement with `x` on `s` determines `x` uniquely only
if `s` contains every index. -/
theorem eq_univ_of_pi_singleton_subset [∀ i, Nontrivial (α i)]
    (h : (s.pi fun i ↦ {x i}) ⊆ {x}) : s = univ := by
  classical
  have heq : (s.pi fun i ↦ {x i}) = {x} :=
    Subset.antisymm h (singleton_subset_iff.2 fun i _ ↦ mem_singleton (x i))
  rw [← pi_univ_ite, univ_pi_eq_singleton_iff] at heq
  refine eq_univ_of_forall fun i ↦ ?_
  by_contra hi
  exact singleton_ne_univ (x i) (by simpa only [ite_eq_right hi] using (heq i).symm)

/-- The families that agree with `x` off the index `i` are exactly the families obtained from `x`
by changing its value at `i`. -/
theorem pi_compl_singleton_eq_range_update [DecidableEq ι] (x : ∀ i, α i) (i : ι) :
    (({i}ᶜ : Set ι).pi fun j ↦ {x j}) = range (Function.update x i) := by
  ext y
  simp only [mem_pi, mem_compl_iff, mem_singleton_iff, mem_range, Function.update_eq_iff,
    exists_eq_left, ne_eq]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- A property of sequences that depends only on the first `n` terms is the preimage, under
restriction to the first `n` terms, of the set of `n`-tuples extending to a sequence with the
property. -/
theorem setOf_eq_preimage_restrict {β : Type*} {n : ℕ} {p : (ℕ → β) → Prop}
    (hp : ∀ x y, (∀ i < n, x i = y i) → p x → p y) :
    {x | p x} = (fun x (i : Fin n) ↦ x i) ⁻¹' {v | ∃ x, (∀ i : Fin n, x i = v i) ∧ p x} := by
  ext y
  exact ⟨fun h ↦ ⟨y, fun _ ↦ rfl, h⟩, fun ⟨x, hx, hpx⟩ ↦ hp x y (fun i hi ↦ hx ⟨i, hi⟩) hpx⟩

end Set

namespace Function

/-- To prove a property of every function, it suffices to treat functions factoring through
`f` and functions with a value outside the range of `f`. -/
theorem forall_of_comp_of_exists_notMem_range {ι α β : Type*} (f : α → β)
    {p : (ι → β) → Prop} (hcomp : ∀ j, p (f ∘ j))
    (hnot : ∀ i, (∃ r, i r ∉ Set.range f) → p i) (i : ι → β) : p i := by
  by_cases hi : ∃ r, i r ∉ Set.range f
  · exact hnot i hi
  · obtain ⟨j, rfl⟩ := Set.range_subset_range_iff_exists_comp.mp
      (Set.range_subset_iff.mpr (not_exists_not.mp hi))
    exact hcomp j

end Function
