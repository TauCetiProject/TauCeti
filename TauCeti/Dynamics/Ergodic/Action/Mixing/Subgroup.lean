/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import TauCeti.Dynamics.Ergodic.Action.Mixing
import TauCeti.Dynamics.Ergodic.Action.TimeMap

/-!
# Mixing actions restrict to infinite subgroups

Let a group `G` act on a probability space `(X, μ)`, preserving `μ`. If the action is mixing along
`cofinite`, that is, if the correlations `μ(A ∩ (g • ·)⁻¹' B)` tend to `μ(A) μ(B)` as `g` leaves
every finite subset of `G`, then so is the action of every subgroup `H`, because the inclusion
`H → G` is injective. Hence every infinite subgroup acts ergodically, and every element of infinite
order acts by an ergodic map. Ergodicity alone does not restrict in this way: `ℤ × ℤ` can act
ergodically with one factor acting trivially.

## Main results

* `TauCeti.MixingAlong.subgroup`: mixing along `cofinite` restricts to subgroups.
* `TauCeti.MixingAlong.ergodicSMul_subgroup`: infinite subgroups act ergodically.
* `TauCeti.MixingAlong.ergodic_smul`: elements of infinite order act ergodically.

Each has an additive version.
-/

public section

open Filter MeasureTheory

namespace TauCeti

variable {G X : Type*} [Group G] [MulAction G X] [MeasurableSpace X] {μ : Measure X}

/-- **Mixing restricts to subgroups.** If the action of `G` is mixing along `cofinite`, then so is
the action of every subgroup. -/
@[to_additive /-- **Mixing restricts to subgroups.** If the additive
action of `G` is mixing along `cofinite`, then so is the action of every additive subgroup. -/]
theorem MixingAlong.subgroup (h : MixingAlong G X μ cofinite) (H : Subgroup G) :
    MixingAlong H X μ cofinite :=
  (mixingAlong_map_iff (f := ((↑) : H → G)) fun g x ↦ (Subgroup.smul_def g x).symm).1
    (h.mono Subtype.val_injective.tendsto_cofinite)

variable [IsProbabilityMeasure μ] [SMulInvariantMeasure G X μ]

/-- **Infinite subgroups of a mixing action are ergodic.** If the action of `G` preserves a
probability measure and is mixing along `cofinite`, then every infinite subgroup acts
ergodically. -/
@[to_additive /-- **Infinite subgroups of a mixing action
are ergodic.** If the additive action of `G` preserves a probability measure and is mixing along
`cofinite`, then every infinite additive subgroup acts ergodically. -/]
theorem MixingAlong.ergodicSMul_subgroup (h : MixingAlong G X μ cofinite) (H : Subgroup G)
    [Infinite H] : ErgodicSMul H X μ :=
  (h.subgroup H).ergodicSMul

/-- **Elements of infinite order of a mixing action are ergodic.** If the measurable action of `G`
preserves a probability measure and is mixing along `cofinite`, then `x ↦ g • x` is ergodic for
every `g` of infinite order. -/
@[to_additive /-- **Elements of infinite order of a mixing action are
ergodic.** If the measurable additive action of `G` preserves a probability measure and is mixing
along `cofinite`, then `x ↦ g +ᵥ x` is ergodic for every `g` of infinite additive order. -/]
theorem MixingAlong.ergodic_smul [MeasurableConstSMul G X] (h : MixingAlong G X μ cofinite)
    {g : G} (hg : ¬IsOfFinOrder g) : Ergodic (g • · : X → X) μ :=
  have : Infinite (Subgroup.zpowers g) := infinite_zpowers.2 hg
  have := h.ergodicSMul_subgroup (Subgroup.zpowers g)
  ErgodicSMul.ergodic_of_zpowers (b := g)

end TauCeti
