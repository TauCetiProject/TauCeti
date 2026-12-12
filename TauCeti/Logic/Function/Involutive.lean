/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Disjoint
import Mathlib.Data.Quot

/-!
# Transversals of an involution

An involution `f` on `α` splits `α` into fixed points and two-element orbits `{a, f a}`. A set
`S` disjoint from its preimage `f ⁻¹' S` meets each two-element orbit at most once, and extends to
a set `T` that meets every two-element orbit exactly once
(`Function.Involutive.exists_superset_disjoint_preimage`).
-/

public section

namespace Function.Involutive

variable {α : Type*} {f : α → α}

/-- **Extending a partial transversal of an involution.** If `S` is disjoint from `f ⁻¹' S`, it
lies in a set `T` disjoint from `f ⁻¹' T` such that every point outside `T ∪ f ⁻¹' T` is fixed
by `f`; that is, `T` holds one point of every orbit `{a, f a}` with `f a ≠ a`. -/
theorem exists_superset_disjoint_preimage (hf : Involutive f) {S : Set α}
    (hS : Disjoint S (f ⁻¹' S)) :
    ∃ T, S ⊆ T ∧ Disjoint T (f ⁻¹' T) ∧ ∀ a ∉ T ∪ f ⁻¹' T, f a = a := by
  -- `r a` is a chosen representative of the orbit `{a, f a}`.
  let s : Setoid α := ⟨fun a b ↦ b = a ∨ b = f a, ⟨fun _ ↦ .inl rfl,
    fun {a b} h ↦ h.elim (fun h ↦ .inl h.symm) fun h ↦ .inr (by rw [h, hf]),
    fun {a b c} hab hbc ↦ by rcases hab with rfl | rfl <;> rcases hbc with rfl | rfl <;>
      simp [hf _]⟩⟩
  let r : α → α := fun a ↦ (Quotient.mk s a).out
  have hr (a : α) : r a = a ∨ r a = f a := (Quotient.mk_out (s := s) a).imp Eq.symm
    fun h ↦ ((congrArg f h).trans (hf _)).symm
  have hrf (a : α) : r (f a) = r a :=
    (congrArg Quotient.out (Quotient.sound (s := s) (Or.inr rfl : f a = a ∨ f a = f a))).symm
  have hS' (a : α) : a ∈ S → f a ∉ S := fun h h' ↦ Set.disjoint_left.mp hS h h'
  -- `a` is in `T` when it is in `S`, or when neither `a` nor `f a` is and `a` represents its orbit.
  refine ⟨{a | f a ≠ a ∧ (a ∈ S ∨ f a ∉ S ∧ r a = a)},
    fun a ha ↦ ⟨fun h ↦ hS' a ha (by rwa [h]), .inl ha⟩,
    Set.disjoint_left.mpr fun a ha hfa ↦ ?_, fun a ha ↦ ?_⟩
  · simp only [Set.mem_preimage, Set.mem_ofPred_eq, hf a] at ha hfa
    have := hrf a
    have := hS' a
    have := hS' (f a)
    rw [hf a] at this
    grind
  · by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, hf a] at ha
    have := hr a
    have := hrf a
    have := hS' a
    have := hS' (f a)
    rw [hf a] at this
    grind

end Function.Involutive
