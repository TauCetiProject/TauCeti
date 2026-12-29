/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.AcyclicOrientation
import TauCeti.Combinatorics.SimpleGraph.Coloring.ChromaticPolynomial.Cycle

/-!
# Examples of counts of acyclic orientations

By Stanley's theorem `SimpleGraph.ncard_isAcyclic_orientation`, the triangle has `6 = 3!` acyclic
orientations: of its `8` orientations only the two cyclic ones are excluded. The complete graph on
four vertices has `24 = 4!`, and the four-cycle has `14 = 2⁴ - 2`.
-/

public section

open TauCeti.DoubledQuiver

namespace SimpleGraph

/-- The triangle has six acyclic orientations. -/
theorem ncard_isAcyclic_orientation_top_three :
    {o : Orientation (⊤ : SimpleGraph (Fin 3)) |
      TauCeti.Quiver.IsAcyclic (OrientedQuiver ⊤ o)}.ncard = 6 := by
  simp [ncard_isAcyclic_orientation_top, Nat.factorial]

/-- The complete graph on four vertices has twenty-four acyclic orientations. -/
theorem ncard_isAcyclic_orientation_top_four :
    {o : Orientation (⊤ : SimpleGraph (Fin 4)) |
      TauCeti.Quiver.IsAcyclic (OrientedQuiver ⊤ o)}.ncard = 24 := by
  simp [ncard_isAcyclic_orientation_top, Nat.factorial]

/-- The four-cycle has fourteen acyclic orientations. -/
theorem ncard_isAcyclic_orientation_cycleGraph_four :
    {o : Orientation (cycleGraph 4) |
      TauCeti.Quiver.IsAcyclic (OrientedQuiver (cycleGraph 4) o)}.ncard = 14 := by
  have h := (cycleGraph 4).ncard_isAcyclic_orientation
  rw [chromaticPolynomial_cycleGraph (by simp)] at h
  norm_num at h
  exact_mod_cast h

end SimpleGraph
