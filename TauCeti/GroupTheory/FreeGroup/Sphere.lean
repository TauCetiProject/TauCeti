/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Fintype.Vector
public import TauCeti.GroupTheory.FreeGroup.Reduce
import TauCeti.GroupTheory.FreeGroup.StartsWith

/-!
# Spheres in a free group

For a finite type `α`, the sphere `FreeGroup.sphere m` is the finite set of elements of
`FreeGroup α` whose reduced word has length `m`, that is, of word length `FreeGroup.norm g = m`
for the free generators. These are the spheres about `1` in the Cayley graph of `FreeGroup α`,
the `2 |α|`-regular tree.

The basic step of every computation with them is the effect of left multiplication by a letter
`x : α × Bool` (the element `mk [x]`): it shortens `g` by one when the reduced word of `g` starts
with the inverse letter `(x.1, !x.2)`, and lengthens it by one otherwise
(`FreeGroup.norm_mk_singleton_mul`). A nontrivial element starts with exactly one letter, so
exactly one of the `2 |α|` letters shortens it, and none shortens `1`
(`FreeGroup.card_filter_toWord_head?_eq`). Counting the letters that carry `g` into a given sphere
gives the three-term recursion of the sphere sums in the group algebra of the free group.

## Main definitions

* `FreeGroup.sphere m`: the elements of `FreeGroup α` of word length `m`.

## Main results

* `FreeGroup.mem_sphere`: `g ∈ sphere m ↔ norm g = m`.
* `FreeGroup.sphere_one`: the sphere of radius one consists of the `2 |α|` letters `mk [x]`.
* `FreeGroup.card_filter_toWord_head?_eq`: the number of letters whose inverse starts `g`.

## References

* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press, 2016,
  §6.3 (the spheres of the regular tree and the recursion (6.21)).
-/

public section

open Finset

namespace FreeGroup

variable {α : Type*} [DecidableEq α]

/-- **Exactly one letter cancels.** The reduced word of a nontrivial `g` starts with the inverse
`(x.1, !x.2)` of exactly one letter `x`, and that of `1` with none. -/
theorem card_filter_toWord_head?_eq [Fintype α] (g : FreeGroup α) :
    #{x : α × Bool | g.toWord.head? = some (x.1, !x.2)} = if g = 1 then 0 else 1 := by
  split_ifs with hg
  · subst hg
    simp
  · obtain ⟨w, hw⟩ := exists_mem_startsWith_of_ne_one hg
    refine card_eq_one.2 ⟨(w.1, !w.2), ?_⟩
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_singleton, ← mem_startsWith_iff_head?_eq]
    refine ⟨fun hx ↦ ?_, fun hx ↦ by simpa [hx] using hw⟩
    have h := not_imp_comm.1 startsWith.disjoint_iff_ne.2 (Set.not_disjoint_iff.2 ⟨g, hx, hw⟩)
    simp [← h]

variable [Fintype α]

/-- The sphere of radius `m` in the free group on a finite type: the finite set of elements whose
reduced word has length `m`. -/
def sphere (m : ℕ) : Finset (FreeGroup α) :=
  {g ∈ (univ : Finset (List.Vector (α × Bool) m)).image (fun v ↦ mk v.toList) | norm g = m}

/-- An element lies in the sphere of radius `m` exactly when its word length is `m`. -/
@[simp]
theorem mem_sphere {m : ℕ} {g : FreeGroup α} : g ∈ sphere m ↔ norm g = m := by
  simp only [sphere, mem_filter, mem_image, mem_univ, true_and, and_iff_right_iff_imp]
  rintro rfl
  exact ⟨⟨g.toWord, rfl⟩, mk_toWord⟩

/-- The sphere of radius zero is `{1}`. -/
@[simp]
theorem sphere_zero : sphere 0 = ({1} : Finset (FreeGroup α)) := by
  ext
  simp

/-- The sphere of radius one consists of the `2 |α|` letters `mk [x]`, that is, the free
generators and their inverses. -/
theorem sphere_one : sphere 1 = univ.map ⟨fun x : α × Bool ↦ mk [x], mk_singleton_injective⟩ := by
  ext g
  simp only [mem_sphere, mem_map, mem_univ, true_and, Function.Embedding.coeFn_mk]
  constructor
  · intro hg
    obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 hg
    exact ⟨x, by rw [← hx, mk_toWord]⟩
  · rintro ⟨x, rfl⟩
    simp [norm]

/-- The sphere of radius one has `2 |α|` elements. -/
theorem card_sphere_one : #(sphere 1 : Finset (FreeGroup α)) = 2 * Fintype.card α := by
  rw [sphere_one, card_map, card_univ, Fintype.card_prod, Fintype.card_bool, mul_comm]

end FreeGroup
