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

end TauCeti.Examples.NumberTheory.Apollonian
