/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Computability.Language
public import TauCeti.Algebra.FreeMonoid.ToFreeGroup
import TauCeti.GroupTheory.FreeGroup.Red

/-!
# The identity language of a free group

A word over the alphabet `A ⊕ A` is read in the free group on `A`: the letter `inl a` is the
generator `a`, and `inr a` is its inverse. The words whose value is `1` form the *identity language*
`TauCeti.freeGroupIdentityLanguage A`, also called the two-sided Dyck language. The letter inverse
to `x` is `x.swap`.

The language is closed under concatenation and under cancelling a factor that belongs to it. A word
`x l` with first letter `x` belongs to it if and only if `l = u x.swap v` for words `u` and `v` of
the language (`TauCeti.cons_mem_freeGroupIdentityLanguage_iff`). In general there are several such
decompositions. In the Cayley graph of the free group, which is a tree, they are the traversals of
the edge from `x` to `1` by the closed walk of the word.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 2*, Cambridge University Press, 1999,
  Example 6.6.8, pp. 205-206.
* J. Berstel, *Transductions and Context-Free Languages*, Teubner, 1979, Section II.3.
* C. Defant, https://github.com/AxiomMath/EnumerativeCombinatorics, commit
  21382f1a5df31de0b713e59fd2bd0f8318cd6bfa (Apache-2.0). The definition is adapted from
  `EnumerativeCombinatorics.freeGroupIdentityLanguage` in
  `EnumerativeCombinatorics/Definitions.lean`, and the closure properties from
  `EnumerativeCombinatorics.append_mem_freeGroupIdentityLanguage` and
  `EnumerativeCombinatorics.mem_freeGroupIdentityLanguage_of_append_left` in
  `EnumerativeCombinatorics/NoncommutativeSeries/FreeGroupIdentityLanguage.lean`.
-/

public section

namespace TauCeti

open FreeMonoid (ofList toFreeGroup)

variable {A : Type*} {u v l : List (A ⊕ A)}

variable (A) in
/-- The identity language of the free group on `A`: the words in the letters `inl a`, read as the
generator `a`, and `inr a`, read as `a⁻¹`, whose value in the free group is `1`. -/
def freeGroupIdentityLanguage : Language (A ⊕ A) :=
  {l : List (A ⊕ A) | toFreeGroup (ofList l) = 1}

@[simp] theorem mem_freeGroupIdentityLanguage :
    l ∈ freeGroupIdentityLanguage A ↔ toFreeGroup (ofList l) = 1 := .rfl

/-- The empty word belongs to the identity language. -/
theorem nil_mem_freeGroupIdentityLanguage : [] ∈ freeGroupIdentityLanguage A := by simp

/-- A prefix in the identity language can be cancelled. -/
theorem append_mem_freeGroupIdentityLanguage_cancel_left (hu : u ∈ freeGroupIdentityLanguage A) :
    u ++ v ∈ freeGroupIdentityLanguage A ↔ v ∈ freeGroupIdentityLanguage A := by
  simp_all

/-- A suffix in the identity language can be cancelled. -/
theorem append_mem_freeGroupIdentityLanguage_cancel_right (hv : v ∈ freeGroupIdentityLanguage A) :
    u ++ v ∈ freeGroupIdentityLanguage A ↔ u ∈ freeGroupIdentityLanguage A := by
  simp_all

/-- The identity language is closed under concatenation. -/
theorem append_mem_freeGroupIdentityLanguage (hu : u ∈ freeGroupIdentityLanguage A)
    (hv : v ∈ freeGroupIdentityLanguage A) : u ++ v ∈ freeGroupIdentityLanguage A :=
  (append_mem_freeGroupIdentityLanguage_cancel_left hu).2 hv

/-- If `u` belongs to the identity language, then so does `x u x.swap`, and this prefix can be
cancelled. -/
theorem cons_append_swap_cons_mem_freeGroupIdentityLanguage_iff {x : A ⊕ A}
    (hu : u ∈ freeGroupIdentityLanguage A) :
    x :: (u ++ x.swap :: v) ∈ freeGroupIdentityLanguage A ↔ v ∈ freeGroupIdentityLanguage A := by
  simp_all

/-- A word belongs to the identity language if and only if the corresponding signed word reduces to
the empty word. -/
private theorem mem_freeGroupIdentityLanguage_iff_red : l ∈ freeGroupIdentityLanguage A ↔
    FreeGroup.Red (l.map (Sum.elim (·, true) (·, false))) [] := by
  rw [mem_freeGroupIdentityLanguage, FreeMonoid.toFreeGroup_eq_mk, FreeGroup.mk_eq_one_iff,
    FreeMonoid.toList_ofList]

/-- A word `x l` belongs to the identity language if and only if `l` is the concatenation of a word
of the language, the letter inverse to `x`, and a second word of the language. -/
theorem cons_mem_freeGroupIdentityLanguage_iff {x : A ⊕ A} :
    x :: l ∈ freeGroupIdentityLanguage A ↔ ∃ u ∈ freeGroupIdentityLanguage A,
      ∃ v ∈ freeGroupIdentityLanguage A, l = u ++ x.swap :: v := by
  simp only [mem_freeGroupIdentityLanguage_iff_red, List.map_cons, FreeGroup.Red.cons_nil_iff]
  constructor
  · rintro ⟨L₁, L₂, h, h₁, h₂⟩
    obtain ⟨u, l, rfl, rfl, hl⟩ := List.map_eq_append_iff.1 h
    obtain ⟨y, v, rfl, hy, rfl⟩ := List.map_eq_cons_iff.1 hl
    obtain rfl : y = x.swap := by cases x <;> cases y <;> simp_all
    exact ⟨u, h₁, v, h₂, rfl⟩
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨_, _, by cases x <;> simp, hu, hv⟩

end TauCeti
