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
have the same box over `s`. The families of the form `f ∘ g` are exactly those whose values all lie
in the range of `f`.

## Main statements

* `Set.mem_pi_singleton_comm`: `y` agrees with `x` on `s` exactly when `x` agrees with `y` on `s`.
* `Set.pi_singleton_eq_of_mem`: if `y` agrees with `x` on `s`, the boxes of `x` and `y` over `s`
  coincide.
* `Set.range_comp_left`: the range of postcomposition with `f` is the box of the range of `f`.
* `Set.pi_compl_singleton_eq_range_update`: the families that agree with `x` off an index `i`
  are the updates of `x` at `i`.
-/

public section

namespace Set

variable {ι : Type*} {α : ι → Type*} {s : Set ι} {x y : ∀ i, α i}

/-- A family `y` agrees with `x` on `s` exactly when `x` agrees with `y` on `s`. -/
theorem mem_pi_singleton_comm : (y ∈ s.pi fun i ↦ {x i}) ↔ x ∈ s.pi fun i ↦ {y i} := by
  simp only [mem_pi, mem_singleton_iff]
  exact forall₂_congr fun _ _ ↦ eq_comm

/-- If `y` agrees with `x` on `s`, then the families agreeing with `y` on `s` are exactly those
agreeing with `x` on `s`. -/
theorem pi_singleton_eq_of_mem (h : y ∈ s.pi fun i ↦ {x i}) :
    (s.pi fun i ↦ {y i}) = s.pi fun i ↦ {x i} :=
  pi_congr rfl fun i hi ↦ by rw [mem_singleton_iff.1 (h i hi)]

/-- The families of the form `f ∘ g` are exactly the families whose values all lie in the range
of `f`. -/
@[simp]
theorem range_comp_left {ι β γ : Type*} (f : β → γ) :
    range (fun g : ι → β ↦ f ∘ g) = univ.pi fun _ ↦ range f := by
  rw [← range_piMap]
  -- `Pi.map` of the constant family `fun _ ↦ f` is postcomposition with `f` by definition.
  rfl

/-- The families that agree with `x` off the index `i` are exactly the families obtained from `x`
by changing its value at `i`. -/
theorem pi_compl_singleton_eq_range_update [DecidableEq ι] (x : ∀ i, α i) (i : ι) :
    (({i}ᶜ : Set ι).pi fun j ↦ {x j}) = range (Function.update x i) := by
  ext y
  simp only [mem_pi, mem_compl_iff, mem_singleton_iff, mem_range, Function.update_eq_iff,
    exists_eq_left, ne_eq]
  exact forall₂_congr fun _ _ ↦ eq_comm

end Set
