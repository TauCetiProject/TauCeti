/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Adjoint.Conjugation

/-!
# The conjugation-action copy of a Lie group is a Lie group

`ConjAct G` is a copy of a group `G` acting on `G` by conjugation, `g • x = g * x * g⁻¹`. For a
Lie group `G`, `TauCeti.Geometry.Lie.Adjoint.Conjugation` gives `ConjAct G` the topology and the
charts of `G`, for which conjugation is a smooth action (`TauCeti.Lie.instContMDiffSMulConjAct`).
This file records that `ConjAct G`, with the group law of `G`, is then itself a Lie group, and is
compact when `G` is. These are the hypotheses under which the orbit spaces of conjugation actions,
such as the moduli of surface group representations modulo simultaneous conjugation, are treated
by the quotient manifold theorems for Lie group actions.

## Main results

* `TauCeti.Lie.instLieGroupConjAct`: `ConjAct G` is a Lie group.
* `TauCeti.Lie.instCompactSpaceConjAct`: `ConjAct G` is compact when `G` is.
-/

public section

namespace TauCeti.Lie

open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The conjugation-action copy of a Lie group, with the charts and the group law of `G`, is a Lie
group. -/
instance instLieGroupConjAct {n : ℕ∞ω} [LieGroup I n G] : LieGroup I n (ConjAct G) :=
  -- The topology, charts and group law of `ConjAct G` are by definition those of `G`.
  inferInstanceAs (LieGroup I n G)

/-- The conjugation-action copy of a compact group is compact. -/
instance instCompactSpaceConjAct [CompactSpace G] : CompactSpace (ConjAct G) :=
  inferInstanceAs (CompactSpace G)

end TauCeti.Lie
