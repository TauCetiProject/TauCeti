/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Apollonian.Group

/-!
# Admissible residues for the unit disc Apollonian packing

For the root quadruple `(-1, 2, 2, 3)` we track the sum alongside the entries under swaps.
The sum controls the new entry modulo three and four, and the old entry controls the new sum.
Short swap sequences then witness every residue allowed by these constraints.
-/

public section

namespace TauCeti.Examples.NumberTheory.Apollonian

private theorem swap_invariant {a : Fin 4 → ℤ}
    (ha : a ∈ apollonianOrbit ![(-1 : ℤ), 2, 2, 3]) :
    (∑ j, a j) % 2 = 0 ∧ (∑ j, a j) % 3 ≠ 2 ∧
      ∀ i, a i % 3 ≠ 1 ∧ 2 ≤ a i % 4 := by
  induction ha using apollonianOrbit_induction with
  | self => decide
  | swap i b _ ih =>
    obtain ⟨he, hs, hb⟩ := ih
    have hi := hb i
    rw [sum_descartesSwap]
    refine ⟨by omega, by omega, fun j => ?_⟩
    by_cases h : j = i
    · subst j
      rw [descartesSwap_apply_self_eq]
      refine ⟨by omega, ?_⟩
      rw [show 2 * (∑ j, b j) - 3 * b i =
        b i + ((∑ j, b j) / 2 - b i) * 4 by omega, Int.add_mul_emod_self_right]
      exact hi.2
    · rw [descartesSwap_apply_of_ne h]
      exact hb j

/-- Exactly eight residues modulo 24 occur among the bends in the orbit of
`(-1, 2, 2, 3)`. The witnesses require at most three swaps. -/
theorem unitDisc_bend_residues :
    {r : ℤ | ∃ a ∈ apollonianOrbit ![(-1 : ℤ), 2, 2, 3], ∃ i, a i % 24 = r} =
      {2, 3, 6, 11, 14, 15, 18, 23} := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, i, rfl⟩
    have hi := (swap_invariant ha).2.2 i
    omega
  · let a := ![(-1 : ℤ), 2, 2, 3]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨a, by simp [a], 1, by decide⟩
    · exact ⟨a, by simp [a], 3, by decide⟩
    · exact ⟨descartesSwap 1 a, by simp [a], 1, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨descartesSwap 3 (descartesSwap 0 a), by simp [a], 3, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨descartesSwap 1 (descartesSwap 0 a), by simp [a], 1, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨descartesSwap 0 a, by simp [a], 0, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨descartesSwap 1 (descartesSwap 3 (descartesSwap 1 a)), by simp [a], 1, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨a, by simp [a], 0, by decide⟩

end TauCeti.Examples.NumberTheory.Apollonian
