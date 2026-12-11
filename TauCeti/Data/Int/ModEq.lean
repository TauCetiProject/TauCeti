/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Set.Card

/-!
# Unions of residue classes

Restricting a union of integer residue classes to the natural numbers requires at most as many
classes. If the resulting union is finite, every class in it is a singleton, so the same bound
counts its elements. In both statements a class of modulus zero is a singleton.
-/

public section

namespace Set

/-- If a union of natural-number residue classes is a finite set, it has at most as many elements
as representative-modulus pairs indexing it. -/
theorem Finite.encard_biUnion_natModEq_le {s : Set (ℕ × ℕ)}
    (hfin : (⋃ p ∈ s, {n : ℕ | n ≡ p.1 [MOD p.2]}).Finite) :
    (⋃ p ∈ s, {n : ℕ | n ≡ p.1 [MOD p.2]}).encard ≤ s.encard := by
  have hzero (p : ℕ × ℕ) (hp : p ∈ s) : p.2 = 0 := by
    by_contra hmod
    have hinj : Function.Injective (fun n : ℕ ↦ p.1 + n * p.2) :=
      (add_right_injective p.1).comp (mul_left_injective₀ hmod)
    refine (infinite_of_injective_forall_mem hinj fun n ↦ ?_) hfin
    exact mem_biUnion hp (Nat.modEq_add_mul_modulus_iff.mp Nat.ModEq.rfl)
  have hsub : (⋃ p ∈ s, {n : ℕ | n ≡ p.1 [MOD p.2]}) ⊆ Prod.fst '' s :=
    iUnion₂_subset fun p hp n hn ↦ ⟨p, hp, (Nat.modEq_zero_iff.mp ((hzero p hp) ▸ hn)).symm⟩
  exact (encard_le_encard hsub).trans (encard_image_le _ _)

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
