/-
Copyright (c) 2026 Richard Eager. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Eager, The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Disjoint
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Sum.Basic

/-!
# Shuffles of two ordered families

`TauCeti.IsShuffle e f` says that the strictly increasing maps `e` and `f` partition the target
into their two ranges. For example, a refinement of a flag interleaves the retained and inserted
indices in this way.

When both source types are linearly ordered, `Sum.elim e f` is a bijection
(`TauCeti.IsShuffle.sumElim_bijective`), so a family on `α` and a family on `β` combine into a
dependent family on the target by `Function.Bijective.sumElimCases`. The equivalence
`Equiv.ofBijective _ s.sumElim_bijective` restricts to `e` and `f` on the two summands, which is
the form taken by `Equiv.Perm.koszulSign_shuffle`. Conversely, an equivalence `α ⊕ β ≃ γ` that is
increasing on both summands gives a shuffle (`TauCeti.IsShuffle.of_equiv`).

## Source

Adapted from the interleaving of retained and inserted steps in Richard Eager's unpublished
Lean formalization of Grassmannians (`Grassmannians.Refinement.GapShape`).
-/

public section

namespace TauCeti

/-- Two strictly increasing maps with disjoint ranges covering the target. -/
structure IsShuffle {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]
    (e : α → γ) (f : β → γ) : Prop where
  /-- The map `e` is strictly monotone. -/
  left_strictMono : StrictMono e
  /-- The map `f` is strictly monotone. -/
  right_strictMono : StrictMono f
  /-- The ranges of `e` and `f` are complementary. -/
  isCompl : IsCompl (Set.range e) (Set.range f)

namespace IsShuffle

/-- An equivalence `α ⊕ β ≃ γ` that is strictly increasing on both summands is a shuffle of its
two restrictions. -/
theorem of_equiv {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ] (σ : α ⊕ β ≃ γ)
    (hl : StrictMono (σ ∘ Sum.inl)) (hr : StrictMono (σ ∘ Sum.inr)) :
    IsShuffle (σ ∘ Sum.inl) (σ ∘ Sum.inr) where
  left_strictMono := hl
  right_strictMono := hr
  isCompl := ⟨Set.disjoint_range_iff.mpr fun _ _ h ↦ Sum.inl_ne_inr (σ.injective h),
    codisjoint_iff.mpr <| Set.eq_univ_of_forall fun k ↦ by
      obtain ⟨i | j, rfl⟩ := σ.surjective k
      exacts [.inl ⟨i, rfl⟩, .inr ⟨j, rfl⟩]⟩

section Preorder

variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ] {e : α → γ} {f : β → γ}

/-- Every element of the target lies in the range of `e` or in the range of `f`. -/
theorem mem_range_or_mem_range (s : IsShuffle e f) (k : γ) :
    k ∈ Set.range e ∨ k ∈ Set.range f :=
  Set.mem_union _ _ _ |>.mp <| s.isCompl.sup_eq_top ▸ Set.mem_univ k

/-- No value of `e` is a value of `f`. -/
theorem apply_ne (s : IsShuffle e f) (i : α) (j : β) : e i ≠ f j :=
  Set.disjoint_range_iff.mp s.isCompl.disjoint i j

end Preorder

variable {α β γ : Type*} [LinearOrder α] [LinearOrder β] [Preorder γ] {e : α → γ} {f : β → γ}

/-- For linearly ordered sources, `Sum.elim e f` is a bijection from `α ⊕ β` to `γ`. -/
theorem sumElim_bijective (s : IsShuffle e f) : Function.Bijective (Sum.elim e f) := by
  refine ⟨s.left_strictMono.injective.sumElim s.right_strictMono.injective
    s.apply_ne, ?_⟩
  intro k
  rw [Sum.exists]
  simp only [Sum.elim_inl, Sum.elim_inr, ← Set.mem_range]
  exact s.mem_range_or_mem_range k

end IsShuffle

end TauCeti
