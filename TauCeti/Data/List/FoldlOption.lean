/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Data.Option.Iterate

/-!
# Words of partial maps

For partial maps `g i : α → Option α` indexed by `ι`, a list `w` over `ι` acts on `α` by applying
the maps of its letters from left to right, with value `none` as soon as one of them is undefined.
This is the monadic fold `w.foldlM (fun x i ↦ g i x)`. Concatenation of words is
`List.foldlM_append`.

## Main results

* `List.foldlM_replicate_eq_iterate`: a constant word acts by iteration.
* `List.bind_foldlM_eq_bind_foldlM`: a partial map that intertwines the maps of the letters
  intertwines the action of words.
-/

public section

namespace List

variable {ι α β : Type*}

/-- A constant word of partial maps acts by iteration. -/
theorem foldlM_replicate_eq_iterate (g : ι → α → Option α) (n : ℕ) (i : ι) (x : α) :
    (replicate n i).foldlM (fun x i ↦ g i x) x = Option.iterate (g i) n x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [replicate_succ, foldlM_cons, Option.iterate_succ]
    exact Option.bind_congr fun y _ ↦ ih y

/-- If a partial map `ψ` intertwines the partial maps `g i` and `g' i` for every letter `i`, then it
intertwines their actions along words. -/
theorem bind_foldlM_eq_bind_foldlM {g : ι → α → Option α} {g' : ι → β → Option β}
    {ψ : α → Option β} (h : ∀ i x, (g i x).bind ψ = (ψ x).bind (g' i)) (w : List ι) (x : α) :
    (w.foldlM (fun x i ↦ g i x) x).bind ψ = (ψ x).bind (w.foldlM fun y i ↦ g' i y) := by
  induction w generalizing x with
  | nil => exact (Option.bind_fun_some (ψ x)).symm
  | cons i w ih =>
    change ((g i x).bind _).bind ψ = (ψ x).bind fun y ↦ (g' i y).bind _
    rw [Option.bind_assoc]
    simp only [ih]
    rw [← Option.bind_assoc, h, Option.bind_assoc]

end List
