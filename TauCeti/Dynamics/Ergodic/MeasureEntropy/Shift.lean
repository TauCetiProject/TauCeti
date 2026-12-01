/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.MeasureEntropy.Basic
public import TauCeti.Probability.Process.PathLaw.Shift

/-!
# Itineraries of the one-sided shift

The itinerary of the coordinate-zero label records the corresponding finite prefix of a
sequence.
-/

public section

namespace TauCeti

open TauCeti.Probability

/-- The length-`n` itinerary of the coordinate-zero label under the one-sided shift reads the
first `n` coordinates. -/
theorem iteratedPartitionLabel_shift_eval_zero (S : Type*) (n : ℕ) :
    iteratedPartitionLabel (shift S) (fun x : ℕ → S ↦ x 0) n = fun x i ↦ x i.val := by
  funext x i
  simp

end TauCeti
