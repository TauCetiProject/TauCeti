/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.MeasureTheory.Constructions.Polish.Graph

/-!
# Measurable inversion on standard Borel groups

Jointly measurable multiplication makes the graph of inversion measurable as the level set
of the identity. The Borel graph theorem then gives measurable inversion.
-/

public section

namespace TauCeti

/-- On a standard Borel group, jointly measurable multiplication implies measurable inversion. -/
@[to_additive measurableNeg_of_measurableAdd₂
/-- On a standard Borel additive group, jointly measurable addition implies measurable negation. -/]
theorem measurableInv_of_measurableMul₂ {G : Type*} [Group G] [MeasurableSpace G]
    [StandardBorelSpace G] [MeasurableMul₂ G] : MeasurableInv G := by
  refine ⟨measurableSet_graph_iff_measurable.mp ?_⟩
  convert measurable_mul (measurableSet_singleton (1 : G)) using 1
  ext ⟨x, y⟩
  simp [mul_eq_one_iff_inv_eq, eq_comm]

end TauCeti
