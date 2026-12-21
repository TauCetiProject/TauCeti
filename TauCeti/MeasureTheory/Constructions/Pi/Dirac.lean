/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.ProductMeasure

/-!
# Finite products of Dirac measures
-/

public section

namespace MeasureTheory.Measure

/-- A finite product of point masses is the point mass at the corresponding tuple. -/
@[simp] theorem pi_dirac {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] (f : ∀ i, X i) :
    Measure.pi (fun i ↦ dirac (f i)) = dirac f := by
  rw [← infinitePi_eq_pi, infinitePi_dirac]

end MeasureTheory.Measure
