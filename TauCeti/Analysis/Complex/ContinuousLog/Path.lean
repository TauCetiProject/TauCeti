/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.ContinuousLog.Basic
public import Mathlib.Topology.Path
import TauCeti.Topology.UnitInterval.Contractible
import TauCeti.Topology.UnitInterval.PathConnected

/-!
# Continuous logarithms on simple arcs

A zero-free continuous complex-valued function on a **simple arc** has a continuous logarithm.
Here an arc is presented as the range of a path `γ : Path x y` whose parametrization is an
embedding; the main theorem is `TauCeti.hasContinuousLogOn_range_of_isEmbedding_path`.

Since the unit interval is simply connected, this is a case of
`TauCeti.hasContinuousLogOn_range_of_isEmbedding`. The Borsuk-map specialization
`TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path` records the form used by plane
separation; there the embedding comes for free, an injective path from the compact unit interval
into a Hausdorff space being a closed embedding. No formalization is vendored.

## Arcs do not separate the plane

This file supplies the logarithm construction for the classical separation route: fed to Borsuk's
criterion, `TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path` shows that any two
points off a simple arc lie in the same component of its complement. That is
`Path.isConnected_compl_range_of_injective` in
`TauCeti/Analysis/Complex/PlaneSeparation/JordanCurve.lean`.

The main theorem is deliberately stated for paths in an arbitrary topological space, since neither
the lifting argument nor descent to the range uses planar geometry. The logarithm is still
complex-valued, as required by `TauCeti.HasContinuousLogOn` and by the Borsuk map.

## Main results

* `TauCeti.hasContinuousLogOn_range_of_isEmbedding_path` — every zero-free continuous function on
  the range of a path with embedded parametrization has a continuous logarithm.
* `TauCeti.hasContinuousLogOn_sub_div_sub_range_of_injective_path` — the Borsuk map of two points
  outside a simple complex arc has a continuous logarithm on that arc.

## References

* Z. Janiszewski, *O rozcinaniu płaszczyzny przez kontinua* (*Sur les coupures du plan faites par
  des continus*), Prace Mat.-Fiz. **26** (1913), Theorems A and B.
* J. R. Munkres, *Topology*, §61–63.
-/

public section

namespace TauCeti

open Set Topology

variable {X : Type*} [TopologicalSpace X] {x y : X} {g : X → ℂ}

/-- **A zero-free continuous function on a simple arc has a continuous logarithm.** Let `γ` be a
path whose parametrization is an embedding. If `g` is continuous and nonzero on `range γ`, then
there is a function continuous on `range γ` whose exponential is `g` there. -/
theorem hasContinuousLogOn_range_of_isEmbedding_path (γ : Path x y)
    (hγe : IsEmbedding γ) (hg : ContinuousOn g (range γ))
    (hzero : ∀ z ∈ range γ, g z ≠ 0) : HasContinuousLogOn g (range γ) :=
  hasContinuousLogOn_range_of_isEmbedding hγe hg hzero

/-- **The Borsuk map of two points off a simple complex arc has a continuous logarithm on the
arc.** The two nonmembership hypotheses say exactly that the numerator and the denominator of
`z ↦ (z - a) / (z - b)` do not vanish along the arc.

Together with Borsuk's converse criterion for bounded closed sets, this is the standard proof that
an arc does not separate the plane. -/
theorem hasContinuousLogOn_sub_div_sub_range_of_injective_path {p q a b : ℂ} (γ : Path p q)
    (hγ : Function.Injective γ) (ha : a ∉ range γ) (hb : b ∉ range γ) :
    HasContinuousLogOn (fun z => (z - a) / (z - b)) (range γ) := by
  refine hasContinuousLogOn_range_of_isEmbedding_path γ
    (γ.continuous.isClosedEmbedding hγ).isEmbedding
    ((continuousOn_id.sub continuousOn_const).div
      (continuousOn_id.sub continuousOn_const) fun z hz =>
        sub_ne_zero.mpr fun hzb => hb (hzb ▸ hz)) fun z hz => ?_
  exact div_ne_zero (sub_ne_zero.mpr fun hza => ha (hza ▸ hz))
    (sub_ne_zero.mpr fun hzb => hb (hzb ▸ hz))

end TauCeti
