/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.BoltzmannWeight
public import TauCeti.Combinatorics.CombinatorialMap.Quadrangulation
public import TauCeti.Examples.Combinatorics.CombinatorialMap.Bipartite

/-!
# Examples of Boltzmann weights of combinatorial maps

For any face weights `q : ℕ → ℝ≥0∞`:

* The single edge has one face of degree `2`, so its Boltzmann weight is `q 1`.
* The loop has two faces of degree `1`, so its Boltzmann weight is `0`.
* The quadrangulation of the single edge has one face of degree `4`, so its Boltzmann weight is
  `q 2`.
-/

open scoped ENNReal

public section

namespace TauCeti.Examples.BoltzmannWeight

open Equiv TauCeti.CombinatorialMap TauCeti.Examples.BipartiteMap TauCeti.Examples.SmallMaps

/-- The single edge has one face of degree `2`, so its Boltzmann weight is `q 1`. -/
theorem boltzmannWeight_singleEdge (q : ℕ → ℝ≥0∞) :
    boltzmannWeight q singleEdge = q 1 := by
  have hE := edgeCount_fin (n := 1) singleEdge
  have hF := mul_faceCount_eq_two_mul_edgeCount faceDegree_singleEdge
  have h1 : singleEdge.faceCount = 1 := by omega
  have h2 : ∀ d, singleEdge.faceDegree d = 2 * 1 := by
    intro d
    rw [faceDegree_singleEdge]
  rw [boltzmannWeight_eq_pow_faceCount (k := 1) h2, h1, pow_one]

/-- The loop has two faces of degree `1`, so its Boltzmann weight is `0`. -/
theorem boltzmannWeight_loop (q : ℕ → ℝ≥0∞) :
    boltzmannWeight q loop = 0 := by
  rw [boltzmannWeight_eq_zero_iff]
  exact ⟨0, Or.inl (by rw [faceDegree_loop]; decide)⟩

/-- The quadrangulation of the single edge has one face of degree `4`, so its Boltzmann weight
is `q 2`. -/
theorem boltzmannWeight_quadrangulation_singleEdge (q : ℕ → ℝ≥0∞) :
    boltzmannWeight q singleEdge.quadrangulation = q 2 := by
  have hQ : singleEdge.quadrangulation.IsQuadrangulation :=
    isQuadrangulation_iff.2 fun x ↦ faceDegree_quadrangulation singleEdge x
  rw [hQ.boltzmannWeight_eq, faceCount_quadrangulation, edgeCount_fin (n := 1), pow_one]

end TauCeti.Examples.BoltzmannWeight
