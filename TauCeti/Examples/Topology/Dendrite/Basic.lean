/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.Dendrite.Separation
import TauCeti.Topology.Path.Basic

/-!
# Examples of dendrites

* The space with one point is a dendrite, and the empty space is not.
* The unit interval is a dendrite, so exactly one arc joins its ends.
* The circle is not a dendrite, since it is a simple closed curve itself.
* In the unit interval, the points that separate two distinct points `x` and `y`, together with `x`
  and `y`, form the closed interval between them, which is the arc from `x` to `y`.
* No point of the circle separates two others. So an arc in the circle has more points than its ends
  and the points that separate them: the description of the arcs of a dendrite fails in the circle.
-/

open Function Set

namespace TauCeti.Examples.Dendrite

example : DendriteSpace PUnit := inferInstance

example : ¬ DendriteSpace PEmpty := fun _ ↦ IsEmpty.false (Classical.arbitrary PEmpty)

example : ∃! σ : Set unitInterval, IsArcBetween 0 1 σ :=
  DendriteSpace.existsUnique_isArcBetween_iff.2 zero_ne_one

example : ¬ DendriteSpace Circle := fun _ ↦
  DendriteSpace.not_isJordanCurve univ (isJordanCurve_iff.2 ⟨Homeomorph.Set.univ Circle⟩)

/-- The unit interval contains the arc `[x, y]` between any two distinct points. -/
example {x y : unitInterval} (hxy : x ≠ y) :
    {z | z = x ∨ z = y ∨ ({z} : Set unitInterval).Separates x y} = uIcc x y := by
  have h := isArcBetween_range (Path.injective_subpath (γ := Path.id) injective_id hxy)
  rw [Path.range_subpath] at h
  simpa using h.eq_setOf_separates.symm

/-- No point of the circle separates two others, so an arc in the circle has more points than its
ends and the points that separate them. -/
example {x y : Circle} {σ : Set Circle} (hσ : IsArcBetween x y σ) :
    (∀ z, ¬ ({z} : Set Circle).Separates x y) ∧
      σ ≠ {z | z = x ∨ z = y ∨ ({z} : Set Circle).Separates x y} := by
  have hsep (z : Circle) : ¬ ({z} : Set Circle).Separates x y := fun h ↦
    not_isPreconnected_compl_iff_exists_separates.2 ⟨x, y, h⟩
      (Circle.isPathConnected_compl_singleton z).isConnected.isPreconnected
  refine ⟨hsep, fun h ↦ hσ.infinite ?_⟩
  simp only [hsep, or_false] at h
  exact h ▸ toFinite {x, y}

end TauCeti.Examples.Dendrite
