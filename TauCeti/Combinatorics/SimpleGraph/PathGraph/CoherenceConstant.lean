/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Trigonometric.CoherenceConstant
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum

/-!
# The coherence constant at the golden-ratio step of the path graph

The squared coherence constant `TauCeti.Coherence.coherenceConstantSq d` is expressed through the
largest adjacency eigenvalue `λ₁(P_d) = (SimpleGraph.pathGraph d).largestEigenvalue = 2 cos θ_d`
(`SimpleGraph.largestEigenvalue_pathGraph`), and evaluated at `d = 4`, where `λ₁(P_4) = φ`
(`SimpleGraph.largestEigenvalue_pathGraph_four`).

## Main results

- `TauCeti.Coherence.coherenceConstantSq_eq_largestEigenvalue_pathGraph` : `C_N(d)²` as an explicit
  rational function of `d` and the index `λ₁(P_d)` of the path graph.
- `TauCeti.Coherence.coherenceConstantSq_four_eq` : `C_N(4)² = (99 - 42 √5) / 5`. The value at
  `d = 4` is not in the physlib file cited in the module doc of
  `TauCeti.Analysis.SpecialFunctions.Trigonometric.CoherenceConstant`.
-/

public noncomputable section

open Real

namespace TauCeti.Coherence

/-- `C_N(d)²` as an explicit rational function of `d` and the index `λ₁(P_d)` of the path graph,
for `1 ≤ d`. -/
theorem coherenceConstantSq_eq_largestEigenvalue_pathGraph {d : ℕ} [Nonempty (Fin d)] :
    coherenceConstantSq d =
      2 * ((d : ℝ) - 1) /
          (((d : ℝ) + 1) * ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) *
        (((((d : ℝ) + 1) ^ 2 + 2) / 6) *
          (1 - ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) - 1) := by
  have hc : Real.cos (theta d) = (SimpleGraph.pathGraph d).largestEigenvalue / 2 := by
    rw [SimpleGraph.largestEigenvalue_pathGraph, theta_def]
    ring
  have hs : Real.sin (theta d) ^ 2 = 1 - Real.cos (theta d) ^ 2 := Real.sin_sq (theta d)
  rw [coherenceConstantSq_def, hs, hc]

/-- `C_N(4)² = (99 - 42 √5) / 5`: the squared coherence constant at the step where `λ₁(P_4) = φ`. -/
theorem coherenceConstantSq_four_eq :
    coherenceConstantSq 4 = (99 - 42 * √5) / 5 := by
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  have hc : (Real.goldenRatio / 2) ^ 2 = (3 + √5) / 8 := by
    rw [Real.goldenRatio]
    linear_combination (1 / 16) * h5
  have hs : 1 - (3 + √5) / 8 = (5 - √5) / 8 := by ring
  rw [coherenceConstantSq_eq_largestEigenvalue_pathGraph,
    SimpleGraph.largestEigenvalue_pathGraph_four, hc, hs]
  simp only [Nat.cast_ofNat]
  field_simp
  linear_combination 1260 * h5

end TauCeti.Coherence
