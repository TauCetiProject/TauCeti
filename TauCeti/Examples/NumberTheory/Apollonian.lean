/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Apollonian.RootQuadruple

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FinCases

/-!
# Checks for Descartes quadruples and the Apollonian group

* `(-1, 2, 2, 3)` and the strip quadruple `(0, 0, 1, 1)` are root quadruples, while `(1, 1, 1, 1)`
  does not satisfy the Descartes equation and `(1, -2, -2, -3)` satisfies it with negative sum.
* The swaps carry `(-1, 2, 2, 3)` to `(15, 2, 2, 3)`, and to `(-1, 2, 6, 11)` in two steps. So
  `(-1, 2, 2, 3)` is the root quadruple of the orbit of `(-1, 2, 6, 11)`.
* The bends in this orbit have exactly the residues 2, 3, 6, 11, 14, 15, 18 and 23 modulo 24.
* The orbit of `(-3, 5, 8, 8)` gives exactly the residues 0, 5, 8, 12, 20 and 21 modulo 24.
* The orbits are orbits for swaps in place: the permuted quadruple `(2, -1, 2, 3)` is not in the
  orbit of `(-1, 2, 2, 3)`.
* The quadruple `(-2, 4, 4, 6)` is integral but not primitive, and nor is any quadruple in its
  orbit.
-/

public section

namespace TauCeti.Examples.NumberTheory.Apollonian

open TauCeti

/-- `(-1, 2, 2, 3)` is a root quadruple. -/
theorem isRootQuadruple_neg_one_two_two_three : IsRootQuadruple ![(-1 : ℤ), 2, 2, 3] := by decide

/-- `(0, 0, 1, 1)`, the quadruple of two parallel lines and two circles between them, is a root
quadruple. -/
example : IsRootQuadruple ![(0 : ℤ), 0, 1, 1] := by decide

example : IsRootQuadruple ![(-2 : ℤ), 3, 6, 7] := by decide

example : IsRootQuadruple ![(-3 : ℤ), 5, 8, 8] := by decide

/-- `(1, 1, 1, 1)` does not satisfy the Descartes equation. -/
example : ¬ IsDescartesQuadruple ![(1 : ℤ), 1, 1, 1] := by decide

/-- `(1, -2, -2, -3)` satisfies the Descartes equation, but its sum is negative. -/
example : descartesForm ![(1 : ℤ), -2, -2, -3] = 0 ∧
    ¬ IsDescartesQuadruple ![(1 : ℤ), -2, -2, -3] := by
  rw [descartesForm_def]
  decide

/-- Swapping the first entry of `(-1, 2, 2, 3)` gives `(15, 2, 2, 3)`. -/
example : descartesSwap 0 ![(-1 : ℤ), 2, 2, 3] = ![15, 2, 2, 3] := by
  ext j
  fin_cases j <;> simp [descartesSwap_apply_self_eq, Fin.sum_univ_four]

/-- Swapping the last entry of `(-1, 2, 2, 3)` changes nothing. -/
example : descartesSwap 3 ![(-1 : ℤ), 2, 2, 3] = ![-1, 2, 2, 3] :=
  descartesSwap_eq_self_iff.mpr (by decide)

/-- Two swaps carry `(-1, 2, 2, 3)` to `(-1, 2, 6, 11)`. -/
theorem neg_one_two_six_eleven_mem_apollonianOrbit :
    ![(-1 : ℤ), 2, 6, 11] ∈ apollonianOrbit ![(-1 : ℤ), 2, 2, 3] := by
  have h : descartesSwap 3 (descartesSwap 2 ![(-1 : ℤ), 2, 2, 3]) = ![-1, 2, 6, 11] := by
    ext j
    fin_cases j <;> simp [descartesSwap_apply_self_eq, Fin.sum_univ_four]
  rw [← h]
  simp

/-- The only root quadruple which up to the order of its entries lies in the orbit of
`(-1, 2, 6, 11)` is `(-1, 2, 2, 3)`. -/
example {r : Fin 4 → ℤ} (hr : IsRootQuadruple r) {σ : Equiv.Perm (Fin 4)}
    (h : r ∘ σ ∈ apollonianOrbit ![(-1 : ℤ), 2, 6, 11]) : r = ![-1, 2, 2, 3] :=
  hr.eq_of_comp_perm_mem_apollonianOrbit isRootQuadruple_neg_one_two_two_three (τ := 1) h
    (by simpa only [Equiv.Perm.coe_one, Function.comp_id] using
      MulAction.mem_orbit_symm.mp neg_one_two_six_eleven_mem_apollonianOrbit)

/-- The permuted quadruple `(2, -1, 2, 3)` is swap-reduced and different from `(-1, 2, 2, 3)`, so it
is not in the orbit of `(-1, 2, 2, 3)`. -/
example : ![(2 : ℤ), -1, 2, 3] ∉ apollonianOrbit ![(-1 : ℤ), 2, 2, 3] := fun h =>
  absurd (isRootQuadruple_neg_one_two_two_three.isSwapReduced.eq_of_mem_apollonianOrbit
    (by decide) h) (by decide)

/-- Every quadruple in the orbit of `(-2, 4, 4, 6)` has greatest common divisor `2`. -/
example {b : Fin 4 → ℤ} (hb : b ∈ apollonianOrbit ![(-2 : ℤ), 4, 4, 6]) :
    Finset.univ.gcd b = 2 := by
  rw [gcd_eq_of_mem_apollonianOrbit hb]
  decide

/-- Every quadruple in the real orbit of `(-1, 2, 2, 3)` has integer entries. -/
example {b : Fin 4 → ℝ} (hb : b ∈ apollonianOrbit (Int.cast ∘ ![(-1 : ℤ), 2, 2, 3])) (i : Fin 4) :
    ∃ n : ℤ, b i = n := by
  rw [apollonianOrbit_intCast_comp] at hb
  obtain ⟨c, -, rfl⟩ := hb
  exact ⟨c i, Function.comp_apply⟩

/-! ## Bend residues modulo 24 -/

-- Both roots have sum 2 modulo 4. The extra restriction on each bend differs by packing.
private theorem bend_invariant {a b : Fin 4 → ℤ} (ha : b ∈ apollonianOrbit a)
    (P : ℤ → Prop) (h₀ : (∑ j, a j) % 4 = 2 ∧ (∑ j, a j) % 3 ≠ 2 ∧
      ∀ i, a i % 3 ≠ 1 ∧ P (a i))
    (step : ∀ s x : ℤ, s % 4 = 2 → P x → P (2 * s - 3 * x)) :
    (∑ j, b j) % 4 = 2 ∧ (∑ j, b j) % 3 ≠ 2 ∧ ∀ i, b i % 3 ≠ 1 ∧ P (b i) := by
  induction ha using apollonianOrbit_induction with
  | self => exact h₀
  | swap i c _ ih =>
    obtain ⟨he, hs, hc⟩ := ih
    have hi := hc i
    rw [sum_descartesSwap]
    refine ⟨by omega, by omega, fun j => ?_⟩
    by_cases h : j = i
    · subst j
      rw [descartesSwap_apply_self_eq]
      exact ⟨by omega, step _ _ he hi.2⟩
    · rw [descartesSwap_apply_of_ne h]
      exact hc j

/-- For the unit disc packing with root quadruple `(-1, 2, 2, 3)`, the bends in its orbit
have exactly the residues 2, 3, 6, 11, 14, 15, 18 and 23 modulo 24. -/
theorem setOf_emod_twentyFour_apollonianOrbit_neg_one_two_two_three :
    {r : ℤ | ∃ a ∈ apollonianOrbit ![(-1 : ℤ), 2, 2, 3], ∃ i, a i % 24 = r} =
      {2, 3, 6, 11, 14, 15, 18, 23} := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, i, rfl⟩
    have hi := (bend_invariant ha (fun x => 2 ≤ x % 4) (by decide) (by
      intro s x hs hx
      rw [show 2 * s - 3 * x = x + (s / 2 - x) * 4 by omega, Int.add_mul_emod_self_right]
      exact hx)).2.2 i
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

/-- The bends of the packing with root quadruple `(-3, 5, 8, 8)` give exactly six
residues modulo 24. -/
theorem setOf_emod_twentyFour_apollonianOrbit_neg_three_five_eight_eight :
    {r : ℤ | ∃ a ∈ apollonianOrbit ![(-3 : ℤ), 5, 8, 8], ∃ i, a i % 24 = r} =
      {0, 5, 8, 12, 20, 21} := by
  ext r
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨a, ha, i, rfl⟩
    have hi := (bend_invariant ha (fun x => x % 4 = 0 ∨ x % 8 = 5) (by decide) (by
      intro s x hs hx
      omega)).2.2 i
    omega
  · let a := ![(-3 : ℤ), 5, 8, 8]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    · exact ⟨descartesSwap 2 (descartesSwap 0 (descartesSwap 2 a)), by simp [a], 2, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨a, by simp [a], 1, by decide⟩
    · exact ⟨a, by simp [a], 2, by decide⟩
    · exact ⟨descartesSwap 2 a, by simp [a], 2, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨descartesSwap 2 (descartesSwap 1 a), by simp [a], 2, by
        simp [a, descartesSwap_apply_self_eq, Fin.sum_univ_four]⟩
    · exact ⟨a, by simp [a], 0, by decide⟩

end TauCeti.Examples.NumberTheory.Apollonian
