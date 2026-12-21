/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Prod
public import Mathlib.Basic.Finite.Defs
import Mathlib.Data.Fintype.EquivFin

/-!
# Boxes and coordinatewise replacement

For a family `x` and a set `s` of indices, the box `s.pi fun i ↦ {x i}` consists of the families
that agree with `x` on `s`. Agreement on `s` is symmetric, and two families that agree on `s`
have the same box over `s`.

A property of sequences that depends only on the first `n` terms is the preimage of a set of
`n`-tuples under restriction to `Fin n`.

A property of arbitrary functions can be checked on functions factoring through a fixed map
and functions with a value outside that map's range.

For finite products, a set containing a box also contains any coordinatewise enlargement whose
sections preserve containment (`Set.pi_subset_of_forall_update`).

## Main statements

* `Set.mem_pi_singleton_comm`: `y` agrees with `x` on `s` exactly when `x` agrees with `y` on `s`.
* `Set.pi_singleton_eq_of_mem`: if `y` agrees with `x` on `s`, the boxes of `x` and `y` over `s`
  coincide.
* `Set.pi_compl_singleton_eq_range_update`: the families that agree with `x` off an index `i`
  are the updates of `x` at `i`.
* `Set.setOf_eq_preimage_restrict`: a property of sequences determined by the first `n` terms is
  the preimage of a set of `n`-tuples.
-/

public section

namespace Set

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

/-- The families that agree with `x` off the index `i` are exactly the families obtained from `x`
by changing its value at `i`. -/
theorem pi_compl_singleton_eq_range_update [DecidableEq ι] (x : ∀ i, α i) (i : ι) :
    (({i}ᶜ : Set ι).pi fun j ↦ {x j}) = range (Function.update x i) := by
  ext y
  simp only [mem_pi, mem_compl_iff, mem_singleton_iff, mem_range, Function.update_eq_iff,
    exists_eq_left, ne_eq]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- A set containing a finite box contains a coordinatewise enlargement if every section
containing the original coordinate set also contains the enlarged coordinate set. -/
theorem pi_subset_of_forall_update [Finite ι] [DecidableEq ι]
    {A B : ∀ i, Set (α i)} {s : Set (∀ i, α i)} (hA : univ.pi A ⊆ s)
    (hB : ∀ y i, A i ⊆ (Function.update y i) ⁻¹' s →
      B i ⊆ (Function.update y i) ⁻¹' s) : univ.pi B ⊆ s := by
  let := Fintype.ofFinite ι
  suffices key : ∀ (t : Finset ι) (y : ∀ i, α i),
      (∀ i ∈ t, y i ∈ B i) → (∀ i ∉ t, y i ∈ A i) → y ∈ s from
    fun y hy ↦ key Finset.univ y (fun i _ ↦ hy i (mem_univ i)) (by simp)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro y _ hy
    exact hA (fun i _ ↦ hy i (Finset.notMem_empty i))
  | insert j t hj ih =>
    intro y hH hrest
    have hsub : A j ⊆ (Function.update y j) ⁻¹' s := by
      intro z hz
      refine ih _ (fun i hi ↦ ?_) (fun i hi ↦ ?_)
      · rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hj)]
        exact hH i (Finset.mem_insert_of_mem hi)
      · rcases eq_or_ne i j with rfl | hij
        · simpa using hz
        · rw [Function.update_of_ne hij]
          exact hrest i (by simp [hij, hi])
    simpa using hB y j hsub (hH j (Finset.mem_insert_self j t))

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
