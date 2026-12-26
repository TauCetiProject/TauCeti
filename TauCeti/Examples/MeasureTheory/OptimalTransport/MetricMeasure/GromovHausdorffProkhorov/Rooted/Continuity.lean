/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.MetricMeasure.GromovHausdorffProkhorov.Rooted.Continuity

/-!
# Examples for continuous maps to the rooted Gromov–Hausdorff–Prokhorov space

The rooted classes of one compact carrier, with all roots and all probability measures, form a
compact set: the fibre of the map to the Gromov–Hausdorff space above the class of that carrier.
Moving the root continuously, with a fixed measure, moves the rooted class continuously.
-/

open MeasureTheory Set TauCeti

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
