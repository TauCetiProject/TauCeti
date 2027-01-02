/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# The Borel σ-algebra of the sequence spaces `ℓᵖ`

The space `lp E p` of `p`-summable families, for `1 ≤ p`, carries the Borel σ-algebra of its norm
topology. In particular probability measures on the separable Hilbert space `ℓ²(ℕ, ℝ)` are measures
for this σ-algebra.
-/

public noncomputable section

open scoped ENNReal

namespace lp

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- `lp E p` carries the Borel σ-algebra of its norm topology. -/
instance instMeasurableSpace : MeasurableSpace (lp E p) :=
  borel (lp E p)

instance instBorelSpace : BorelSpace (lp E p) :=
  ⟨rfl⟩

end lp
