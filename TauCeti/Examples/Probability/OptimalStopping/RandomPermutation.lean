/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Order.Interval.Finset.Basic
import TauCeti.Probability.OptimalStopping.Secretary.Permutation

/-!
# Relative ranks in the secretary problem

For three candidates the six arrival orders give all six possible vectors of ranks.
The first rank is always zero. An increasing pair shows why winning also requires
that no later candidate have rank zero.
-/

open Finset

namespace TauCeti.Examples

-- Each row gives the qualities in arrival order and the corresponding relative ranks.
example :
    (univ : Finset (Equiv.Perm (Fin 3))).image (fun σ ↦
      ((σ 0, σ 1, σ 2), fun i : Fin 3 ↦ countAbove (permQuality id) (range i) i σ)) =
      {((0, 1, 2), ![0, 0, 0]), ((0, 2, 1), ![0, 0, 1]), ((1, 0, 2), ![0, 1, 0]),
       ((1, 2, 0), ![0, 0, 2]), ((2, 0, 1), ![0, 1, 1]), ((2, 1, 0), ![0, 1, 2])} := by
  simp only [countAbove_permQuality, id_eq]
  decide

-- Rewarding every relative best would pay one immediately, whatever the arrival order.
example {n : ℕ} [NeZero n] (σ : Equiv.Perm (Fin n)) :
    {τ : Equiv.Perm (Fin n) |
      0 = countAbove (permQuality id) (range (0 : Fin n)) (0 : Fin n) τ}.indicator
      (fun _ ↦ (1 : ℝ)) σ = 1 := by
  simp

-- In increasing order, stopping at the first of two candidates loses.
example :
    secretaryReward 2 (fun i ↦ countAbove (permQuality id) (range i) i) 0
      (1 : Equiv.Perm (Fin 2)) ≠ 1 := by
  simpa only [Fin.val_zero] using (secretaryReward_permQuality_eq_one_iff
    (id : Equiv.Perm (Fin 2) → _) 0 1).not.mpr (by decide)

end TauCeti.Examples
