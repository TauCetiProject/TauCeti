/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Continuity
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity

/-!
# Examples for continuous maps to and from the rooted Gromov–Hausdorff–Prokhorov space

The rooted classes of one compact carrier, with all roots and all probability measures, form a
compact set: the fibre of the map to the Gromov–Hausdorff space above the class of that carrier.
Moving the root continuously, with a fixed measure, moves the rooted class continuously.

Forgetting the root of a random rooted class gives a random class, and forgetting the measure as
well gives a random element of the Gromov–Hausdorff space. Convergence in law passes to both.
-/

open Filter MeasureTheory Set TauCeti
open scoped Topology

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The rooted classes whose carrier is isometric to `X` form a compact set. -/
example [Nonempty X] :
    IsCompact {p : RootedGHPSpace | p.forgetRoot.toGHSpace = GromovHausdorff.toGHSpace X} := by
  have h : {p : RootedGHPSpace | p.forgetRoot.toGHSpace = GromovHausdorff.toGHSpace X} =
      range fun z : X × ProbabilityMeasure X ↦ toRootedGHPSpace X z.1 z.2 := by
    ext p
    simp [RootedGHPSpace.toGHSpace_forgetRoot_eq_iff]
  exact h ▸ isCompact_range continuous_toRootedGHPSpace

/-- The rooted class depends continuously on the root, for a fixed measure. -/
example (μ : ProbabilityMeasure X) : Continuous fun x : X ↦ toRootedGHPSpace X x μ := by
  fun_prop

/-- The unrooted class of a random rooted class is a random class, and its carrier is a random
element of the Gromov–Hausdorff space. -/
example [MeasurableSpace GromovHausdorff.GHSpace] [BorelSpace GromovHausdorff.GHSpace]
    {Ω : Type*} [MeasurableSpace Ω] {R : Ω → RootedGHPSpace} (hR : Measurable R) :
    (Measurable fun ω ↦ (R ω).forgetRoot) ∧ Measurable fun ω ↦ (R ω).forgetRoot.toGHSpace :=
  ⟨by fun_prop, by fun_prop⟩

/-- Convergence in law of random rooted classes implies convergence in law of their unrooted classes
and of their carriers. -/
example [MeasurableSpace GromovHausdorff.GHSpace] [BorelSpace GromovHausdorff.GHSpace]
    {ι : Type*} {l : Filter ι} {P : ι → ProbabilityMeasure RootedGHPSpace}
    {P₀ : ProbabilityMeasure RootedGHPSpace} (h : Tendsto P l (𝓝 P₀)) :
    Tendsto (fun i ↦ (P i).map RootedGHPSpace.forgetRoot) l
        (𝓝 (P₀.map RootedGHPSpace.forgetRoot)) ∧
      Tendsto (fun i ↦ (P i).map fun p ↦ p.forgetRoot.toGHSpace) l
        (𝓝 (P₀.map fun p ↦ p.forgetRoot.toGHSpace)) :=
  ⟨ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (by fun_prop),
    ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (by fun_prop)⟩
