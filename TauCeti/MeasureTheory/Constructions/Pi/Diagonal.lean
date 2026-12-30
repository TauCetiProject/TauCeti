/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Prod.Diagonal

/-!
# Coincidence of two coordinates is null under a finite product measure

Under a finite product of σ-finite measures on a common space, two distinct coordinates almost
surely differ as soon as the measure of one of them gives no mass to points. In particular, the
constant diagonal is null.

## Main results

* `MeasureTheory.Measure.ae_eval_ne_eval`: for `i ≠ j`, almost every `x` under `Measure.pi μ`
  has `x i ≠ x j` when `μ j` has null singletons.
-/

public section

namespace MeasureTheory.Measure

/-- Under a finite product of σ-finite measures on a common space, two distinct coordinates `i`
and `j` almost surely differ when `μ j` gives no mass to points. This compares two coordinates,
where Mathlib's `MeasureTheory.Measure.ae_eval_ne` compares one coordinate with a constant. -/
theorem ae_eval_ne_eval {ι α : Type*} [Fintype ι] [MeasurableSpace α] [MeasurableEq α]
    (μ : ι → Measure α) [∀ i, SigmaFinite (μ i)] {i j : ι} (hij : i ≠ j)
    [NullSingletonClass (μ j)] : ∀ᵐ x ∂Measure.pi μ, x i ≠ x j :=
  (quasiMeasurePreserving_eval_pair μ hij).ae (ae_fst_ne_snd_prod (μ i) (μ j))

end MeasureTheory.Measure
