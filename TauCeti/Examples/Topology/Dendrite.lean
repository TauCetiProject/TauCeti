/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Dendrite.Basic

/-!
# Examples of dendrites

* The space with one point is a dendrite, and the empty space is not.
* The unit interval is a dendrite, so exactly one arc joins its ends.
* The circle is not a dendrite, since it is a simple closed curve itself.
-/

open Set

namespace TauCeti.Examples.Dendrite

example : DendriteSpace PUnit := inferInstance

example : ¬ DendriteSpace PEmpty := fun _ ↦ IsEmpty.false (Classical.arbitrary PEmpty)

example : ∃! σ : Set unitInterval, IsArcBetween 0 1 σ :=
  DendriteSpace.existsUnique_isArcBetween_iff.2 zero_ne_one

example : ¬ DendriteSpace Circle := fun _ ↦
  DendriteSpace.not_isJordanCurve univ (isJordanCurve_iff.2 ⟨Homeomorph.Set.univ Circle⟩)

end TauCeti.Examples.Dendrite
