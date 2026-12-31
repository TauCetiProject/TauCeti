/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Codex
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.Hom.Set

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic

/-!
# Factoring maps through monotone and antitone maps

Two monotone surjections from a linear order identifying the same pairs of points determine the same
ordered quotient up to unique order isomorphism. It suffices to compare pairs in increasing order.

A map `e` from a finite type to a nonempty lattice factors through a map `b` to a preorder by an
antitone map exactly when `e` is antitone along `b`.

## Main results

* `Monotone.existsUnique_orderIso_comp_eq`: monotone surjections with the same fibres differ by a
  unique order isomorphism.
* `TauCeti.exists_antitone_comp_eq_iff`: the maps of the form `a ∘ b` with `a` antitone.
-/

public section

open Function

/-- Monotone surjections with the same fibres differ by a unique order isomorphism. -/
theorem Monotone.existsUnique_orderIso_comp_eq {α β γ : Type*} [LinearOrder α] [PartialOrder β]
    [PartialOrder γ] {f : α → β} {g : α → γ} (hf : Monotone f) (hg : Monotone g)
    (sf : Surjective f) (sg : Surjective g)
    (h : ∀ x y, x < y → (f x = f y ↔ g x = g y)) :
    ∃! e : β ≃o γ, e ∘ f = g := by
  have hle (x y : α) : g x ≤ g y ↔ f x ≤ f y := by
    rcases le_or_gt x y with hxy | hyx
    · exact iff_of_true (hg hxy) (hf hxy)
    · rw [(hg hyx.le).ge_iff_eq, (hf hyx.le).ge_iff_eq, h y x hyx]
  obtain ⟨r, hr⟩ := sf.hasRightInverse
  have he : (g ∘ r) ∘ f = g := by
    funext x
    exact le_antisymm ((hle _ _).mpr (hr (f x)).le) ((hle _ _).mpr (hr (f x)).ge)
  have hm (x y : β) : (g ∘ r) x ≤ (g ∘ r) y ↔ x ≤ y := by
    rw [comp_apply, comp_apply, hle, hr x, hr y]
  have hs : Surjective (g ∘ r) := Surjective.of_comp (g := f) (he.symm ▸ sg)
  refine ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff _ hm) hs, he, ?_⟩
  intro e he'
  exact DFunLike.coe_injective (sf.injective_comp_right (he'.trans he.symm))

namespace TauCeti

/-- Let `b` be a map from a finite type to a preorder. A map `e` to a nonempty lattice is `a ∘ b`
for an antitone `a` exactly when `b i ≤ b j` implies `e j ≤ e i`. -/
theorem exists_antitone_comp_eq_iff {ι β γ : Type*} [Finite ι] [Preorder β] [Lattice γ]
    [Nonempty γ] {b : ι → β} {e : ι → γ} :
    (∃ a : β → γ, Antitone a ∧ a ∘ b = e) ↔ ∀ i j, b i ≤ b j → e j ≤ e i := by
  classical
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨a, ha, rfl⟩ i j hij
    exact ha hij
  cases nonempty_fintype ι
  cases isEmpty_or_nonempty ι
  · exact ⟨fun _ ↦ Classical.arbitrary γ, antitone_const, Subsingleton.elim _ _⟩
  -- Let `a x` be the infimum of the `e i` with `b i ≤ x`, or the supremum of `e` if there are none.
  let s (x : β) : Finset ι := {i | b i ≤ x}
  have hs {i : ι} {x : β} : i ∈ s x ↔ b i ≤ x := by simp [s]
  refine ⟨fun x ↦ if hx : (s x).Nonempty then (s x).inf' hx e else
    Finset.univ.sup' Finset.univ_nonempty e, fun x y hxy ↦ ?_, funext fun j ↦ ?_⟩
  · by_cases hx : (s x).Nonempty
    · have hsub : s x ⊆ s y := fun i hi ↦ hs.mpr ((hs.mp hi).trans hxy)
      simpa only [dite_eq_left hx, dite_eq_left (hx.mono hsub)] using Finset.inf'_mono e hsub hx
    · by_cases hy : (s y).Nonempty
      · obtain ⟨i, hi⟩ := id hy
        simpa only [dite_eq_right hx, dite_eq_left hy] using
          (Finset.inf'_le e hi).trans (Finset.le_sup' e (Finset.mem_univ i))
      · simp only [dite_eq_right hx, dite_eq_right hy, le_refl]
  · have hj : j ∈ s (b j) := hs.mpr le_rfl
    rw [Function.comp_apply, dite_eq_left ⟨j, hj⟩]
    exact (Finset.inf'_le e hj).antisymm (Finset.le_inf' _ _ fun i hi ↦ h i j (hs.mp hi))

end TauCeti
