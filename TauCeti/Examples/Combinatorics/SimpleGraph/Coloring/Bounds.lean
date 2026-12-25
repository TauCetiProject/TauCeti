/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import TauCeti.Combinatorics.SimpleGraph.Coloring.ChvatalGraph
import TauCeti.Combinatorics.SimpleGraph.StronglyRegular.Uniqueness

/-!
# Examples of bounds on the chromatic number

For `n ≥ 3`, Chvátal's graph `chvatalGraph 1 n` consists of a clique on the `n - 1` nonzero
vertices and a leaf at zero joined to the last vertex. Its chromatic number is `n - 1` and
its degeneracy is `n - 2`. For `n = 5` its minimum degree is one, its maximum degree is four
and its independence number is two. Using only the minimum degree of the whole graph in
the Szekeres–Wilf bound would predict that two colours suffice, but the four-clique needs four.

The pentagon is isomorphic to its complement and attains the Nordhaus–Gaddum upper bound
on the sum of the two chromatic numbers.

## References

* Szekeres and Wilf (1968) for the degeneracy bound.
* Nordhaus and Gaddum, *On complementary graphs* (1956), for the sum bound.
* Bondy–Murty, *Graph Theory with Applications*, Exercises 8.1.4 (b) and 8.1.5, p. 121.
-/

public section

open Finset SimpleGraph

namespace TauCeti.ColoringExample

/-! ### A four-clique with a leaf -/

example : (chvatalGraph 1 5).minDegree = 1 := by simp

example : (chvatalGraph 1 5).maxDegree = 4 := by simp

example : (chvatalGraph 1 5).indepNum = 2 := by simp

example : (chvatalGraph 1 5).chromaticNumber = 4 := by simp

example : IsLeast {k : ℕ | ∀ s : Finset (Fin 5), s.Nonempty →
    ∃ x ∈ s, #{y ∈ s | (chvatalGraph 1 5).Adj x y} ≤ k} 3 :=
  isLeast_forall_exists_card_le_chvatalGraph (by decide)

/-! ### The pentagon -/

/-- The pentagon and its complement attain the Nordhaus–Gaddum sum bound of six. -/
theorem chromaticNumber_add_chromaticNumber_compl_cycleGraph_five :
    (cycleGraph 5).chromaticNumber + (cycleGraph 5)ᶜ.chromaticNumber = 5 + 1 := by
  obtain ⟨e⟩ := nonempty_iso_compl_cycleGraph_five
  rw [← chromaticNumber_congr e, chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)]
  norm_num

end TauCeti.ColoringExample
