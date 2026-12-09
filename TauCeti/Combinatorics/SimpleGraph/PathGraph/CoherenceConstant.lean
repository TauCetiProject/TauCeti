/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
/-!
# The coherence constant at the golden-ratio step of the path graph

The coherence constant `C_N(d)²` expressed through the largest adjacency eigenvalue
`λ₁(P_d) = (SimpleGraph.pathGraph d).largestEigenvalue = 2 cos (π / (d + 1))`
(`SimpleGraph.largestEigenvalue_pathGraph`), evaluated at `d = 4`, where
`λ₁(P_4) = φ` (`SimpleGraph.largestEigenvalue_pathGraph_four`).

## Main results

- `TauCeti.Coherence.CoherenceConstantSq_eq_largestEigenvalue` : `C_N(d)²` through the index
  `λ₁(P_d)` of the path graph.
- `TauCeti.Coherence.CoherenceConstantSq_four_eq_goldenRatio` : at `d = 4`, `λ₁(P_4) = φ` and
  `C_N(4)² = (141 - 84 φ) / 5`.
-/

@[expose] public noncomputable section

open Real

namespace TauCeti.Coherence

/-- `N = d + 1` as a real number. -/
noncomputable def Nreal (d : ℕ) : ℝ := (d : ℝ) + 1

/-- The fundamental angle `θ_d = π/(d+1)`. -/
noncomputable def theta (d : ℕ) : ℝ := π / Nreal d

/-- `C_N(d)²` in closed form, with `θ_d = π / (d + 1)`. -/
noncomputable def CoherenceConstantSq (d : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / (Nreal d * Real.cos (theta d) ^ 2) *
    (((Nreal d ^ 2 + 2) / 6) * Real.sin (theta d) ^ 2 - 1)

/-- `C_N(d)²` through the index `λ₁(P_d)` of the path graph
(`SimpleGraph.largestEigenvalue_pathGraph`): with `λ₁ = 2 cos θ_d`, `sin² θ_d = 1 - (λ₁ / 2)²`. -/
theorem CoherenceConstantSq_eq_largestEigenvalue {d : ℕ} [Nonempty (Fin d)] :
    CoherenceConstantSq d =
      2 * ((d : ℝ) - 1) / (Nreal d * ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) *
        (((Nreal d ^ 2 + 2) / 6) *
          (1 - ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) - 1) := by
  rw [SimpleGraph.largestEigenvalue_pathGraph, CoherenceConstantSq, theta, Nreal,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.sin_sq]

/-- **The golden-ratio step.** At `d = 4` the index of the path is `λ₁(P_4) = φ`
(`SimpleGraph.largestEigenvalue_pathGraph_four`) and `C_N(4)² = (141 - 84 φ) / 5`. -/
theorem CoherenceConstantSq_four_eq_goldenRatio :
    CoherenceConstantSq 4 = (141 - 84 * Real.goldenRatio) / 5 := by
  rw [CoherenceConstantSq_eq_largestEigenvalue, SimpleGraph.largestEigenvalue_pathGraph_four]
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  simp only [Nreal, Nat.cast_ofNat]
  field_simp
  linear_combination 2520 * (√5 - 1) * h5

end TauCeti.Coherence
