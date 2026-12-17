/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card

/-!
# Restricting unions of integer residue classes

Restricting a union of integer residue classes to the natural numbers requires at most as many
classes. A class of modulus zero is a singleton.
-/

public section

namespace Set

/-- Restricting a union of integer residue classes to the natural numbers gives a union of at
most as many natural-number residue classes. A class of modulus zero represents a singleton. -/
theorem exists_preimage_natCast_biUnion_intModEq (s : Set (ℤ × ℕ)) :
    ∃ t : Set (ℕ × ℕ), t.encard ≤ s.encard ∧
      ((↑) : ℕ → ℤ) ⁻¹' (⋃ p ∈ s, {n : ℤ | n ≡ p.1 [ZMOD p.2]}) =
        ⋃ p ∈ t, {n : ℕ | n ≡ p.1 [MOD p.2]} := by
  let active := {p ∈ s | ∃ n : ℕ, (n : ℤ) ≡ p.1 [ZMOD p.2]}
  let representative (p : active) : ℕ := p.property.2.choose
  have hrep (p : active) : (representative p : ℤ) ≡ p.val.1 [ZMOD p.val.2] :=
    p.property.2.choose_spec
  let f (p : active) : ℕ × ℕ := (representative p, p.val.2)
  refine ⟨range f, ?_, ?_⟩
  · rw [← image_univ]
    refine (encard_image_le f univ).trans ?_
    rw [encard_univ]
    exact encard_le_encard (fun _ hp ↦ hp.1 : active ⊆ s)
  · ext n
    simp only [mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨p, hp, hn⟩
      let q : active := ⟨p, hp, n, hn⟩
      exact ⟨f q, mem_range_self q, Int.natCast_modEq_iff.mp (hn.trans (hrep q).symm)⟩
    · rintro ⟨_, ⟨q, rfl⟩, hn⟩
      exact ⟨q.val, q.property.1, (Int.natCast_modEq_iff.mpr hn).trans (hrep q)⟩

end Set
