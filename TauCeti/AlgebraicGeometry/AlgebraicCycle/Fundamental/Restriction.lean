/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicCycle.Fundamental.Basic
public import TauCeti.AlgebraicGeometry.AlgebraicCycle.PreimmersionBaseChange
import TauCeti.Algebra.Module.Equiv.Length
import TauCeti.Topology.Sober

/-!
# Restriction of fundamental cycles

Open restriction preserves the fundamental cycle and commutes with its pushforward along a
closed immersion. In particular the cycle of a possibly nonreduced special fibre can be
computed on open charts.

Adapted from the GromovWitten contributors' [CycleGluing.lean](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/CycleGluing.lean#L185-L250)
and [the closed immersion comparison](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/IntersectionTheory/CycleGluing.lean#L310-L329)
under Apache 2.0.
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Order

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X]

/-- An open immersion preserves the fundamental cycle because it identifies generic points
and induces isomorphisms on their local rings. -/
@[simp]
theorem pullback_fundamentalCycle_of_isOpenImmersion (j : Y ⟶ X) [IsOpenImmersion j] :
    letI := isLocallyNoetherian_of_isOpenImmersion j
    AlgebraicCycle.pullback j (fundamentalCycle X) = fundamentalCycle Y := by
  have := isLocallyNoetherian_of_isOpenImmersion j
  rw [AlgebraicCycle.pullback_eq_comap_of_isOpenImmersion]
  ext y
  rw [Function.locallyFinsupp.comap_apply, fundamentalCycle_apply, fundamentalCycle_apply,
    j.isOpenEmbedding.mem_genericPoints_iff]
  split_ifs
  · rw [(asIso (j.stalkMap y)).commRingCatIsoToRingEquiv.length_self_eq]
  · rfl

/-- Restricting the fundamental cycle of a closed subscheme, pushed forward to the ambient
scheme, gives the pushforward of the fundamental cycle of its trace on the open. -/
theorem pullback_map_fundamentalCycle_of_isClosedImmersion (i : X ⟶ Y)
    [IsClosedImmersion i] (V : Y.Opens) [IsLocallyNoetherian V] :
    AlgebraicCycle.pullback V.ι (AlgebraicCycle.map i height height (fundamentalCycle X)) =
      AlgebraicCycle.map (i ∣_ V) height height (fundamentalCycle (i ⁻¹ᵁ V).toScheme) := by
  rw [← AlgebraicCycle.map_height_pullback_of_isClosedImmersion
    (isPullback_morphismRestrict i V), pullback_fundamentalCycle_of_isOpenImmersion]

end AlgebraicGeometry.Scheme.Hom
