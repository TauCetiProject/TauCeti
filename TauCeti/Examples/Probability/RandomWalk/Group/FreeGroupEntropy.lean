/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomWalk.Group.FreeGroup.Entropy
import Mathlib.SetTheory.Cardinal.Free

/-!
# The entropy of the simple random walk on the free group of rank two

On the free group of rank two the step law of the simple random walk has entropy `log 4`, and
Kesten's spectral radius is `√3 / 2`, so the Avez entropy `h` satisfies

```text
log (4 / 3) ≤ h ≤ log 4.
```
-/

open MeasureTheory Measure

namespace TauCeti.Examples.RandomWalk

variable [MeasurableSpace (FreeGroup (Fin 2))] [MeasurableSingletonClass (FreeGroup (Fin 2))]

/-- In rank two Avez's lower bound `2 log (2 / √3)` is `log (4 / 3)`. -/
example : ENNReal.ofReal (Real.log (4 / 3)) ≤ (freeWalkStep (Fin 2)).avezEntropy := by
  have h := two_mul_log_div_sqrt_le_avezEntropy_freeWalkStep (α := Fin 2)
  rw [← Nat.cast_two, ← Real.log_pow, div_pow, Real.sq_sqrt (by norm_num)] at h
  norm_num at h ⊢
  exact h

/-- In rank two the Avez entropy is at most the entropy `log 4` of one step. -/
example : (freeWalkStep (Fin 2)).avezEntropy ≤ ENNReal.ofReal (Real.log 4) := by
  have h := avezEntropy_le_countablePartitionEntropy (freeWalkStep (Fin 2))
  norm_num at h
  exact h

end TauCeti.Examples.RandomWalk
