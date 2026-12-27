/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import TauCeti.Combinatorics.SimpleGraph.Coloring.Edge.Basic

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.LineGraph.Cycle

/-!
# The chromatic index of a cycle

For a cycle on at least three vertices, the chromatic index equals the chromatic number.
Even cycles attain the maximum-degree lower bound of two, and odd cycles attain Vizing's
upper bound of three.
-/

public section

namespace TauCeti

open SimpleGraph

variable {n : ℕ}

/-- A cycle on at least three vertices requires the same number of colours for its edges as
for its vertices. -/
theorem chromaticIndex_cycleGraph_eq_chromaticNumber (hn : 3 ≤ n) :
    (cycleGraph n).chromaticIndex = (cycleGraph n).chromaticNumber := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  exact chromaticNumber_congr (cycleGraphIsoLineGraph m).symm

/-- An even cycle on at least four vertices has chromatic index two. -/
theorem chromaticIndex_cycleGraph_of_even (hn : 3 ≤ n) (he : Even n) :
    (cycleGraph n).chromaticIndex = 2 :=
  (chromaticIndex_cycleGraph_eq_chromaticNumber hn).trans
    (chromaticNumber_cycleGraph_of_even n (by omega) he)

/-- An odd cycle on at least three vertices has chromatic index three. -/
theorem chromaticIndex_cycleGraph_of_odd (hn : 3 ≤ n) (ho : Odd n) :
    (cycleGraph n).chromaticIndex = 3 :=
  (chromaticIndex_cycleGraph_eq_chromaticNumber hn).trans
    (chromaticNumber_cycleGraph_of_odd n (by omega) ho)

end TauCeti
