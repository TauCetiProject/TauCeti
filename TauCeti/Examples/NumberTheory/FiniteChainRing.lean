/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.NumberTheory.FiniteChainRing
import Mathlib.Tactic.NormNum

/-!
# Checks for the even-vanishing threshold

For `ℤ/4` (`p = 2`, `e = 1`, `n = 2`): `j = 2`, `[2]_2 = 3` and `B(2,1,2) = 12`, so the even
vanishing theorem of Antieau, Krause and Nikolaus applies from `i = 13`.

For `𝔽_2[z]/z³`, viewed as `O_K/ϖ³` with `e = 3`: `j = 1` and `B(2,3,3) = 4`. The bound
`p² [j]_p / (p - 1) = p² (p^j - 1) / (p - 1)² = 4` is attained here, since `e ∣ n`.

For `ℤ_2[√2]/(√2)³` (`e = 2`, `n = 3`): `j = 2` and `B(2,2,3) = 2 · (2 · 3 - 4 · (2 - 3/2)) = 8`,
strictly below the bound `12`, because `e ∤ n`.
-/

open TauCeti FiniteChainRing

example : evenVanishingThreshold 2 1 2 = 12 := by
  rw [evenVanishingThreshold_of_dvd (one_dvd 2)]
  norm_num [QCrys.qInteger_eq_sum, Finset.sum_range_succ]

example : evenVanishingThreshold 2 3 3 = 4 := by
  rw [evenVanishingThreshold_of_le le_rfl]
  norm_num

example : evenVanishingThreshold 2 2 3 = 8 := by
  have hj : 3 ⌈/⌉ 2 = 2 := (Nat.ceilDiv_eq_iff (by decide)).2 (by decide)
  rw [evenVanishingThreshold_def, hj]
  norm_num [QCrys.qInteger_eq_sum, Finset.sum_range_succ]

example : evenVanishingThreshold 2 2 3 < 2 ^ 2 * QCrys.qInteger (2 : ℚ) (3 ⌈/⌉ 2) / (2 - 1) := by
  have hj : 3 ⌈/⌉ 2 = 2 := (Nat.ceilDiv_eq_iff (by decide)).2 (by decide)
  rw [evenVanishingThreshold_def, hj]
  norm_num [QCrys.qInteger_eq_sum, Finset.sum_range_succ]
