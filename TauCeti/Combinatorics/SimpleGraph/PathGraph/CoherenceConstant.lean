/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
/-!
# The coherence constant at the golden-ratio step of the path graph

For `d` sites, the squared coherence constant `C_N(d)²` is the explicit expression
`coherenceConstantSq d` in `θ_d = π / (d + 1)`. For `2 ≤ d` it is the squared uncertainty ratio
of the maximal-current state of the open tight-binding chain `-t A(P_d)` on the path graph `P_d`
(the closed form is the prior formalization `uncertaintyRatio_sq_eq` in physlib, see References).
The label `N` in `C_N` is a label, not a parameter: the argument is `d`.

Here the constant is expressed through the largest adjacency eigenvalue
`λ₁(P_d) = (SimpleGraph.pathGraph d).largestEigenvalue = 2 cos θ_d`
(`SimpleGraph.largestEigenvalue_pathGraph`), and evaluated at `d = 4`, where
`λ₁(P_4) = φ` (`SimpleGraph.largestEigenvalue_pathGraph_four`).

## Main results

- `TauCeti.Coherence.coherenceConstantSq_eq_largestEigenvalue_pathGraph` : `C_N(d)²` as an explicit
  rational function of `d` and the index `λ₁(P_d)` of the path graph.
- `TauCeti.Coherence.coherenceConstantSq_four_eq` : `C_N(4)² = (99 - 42 √5) / 5`.

## References

* `leanprover-community/physlib`, commit `7e0bd142f6`,
  `PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/Variances.lean`
  (`uncertaintyRatio_sq_eq`): prior formalization of the closed form of `C_N(d)²` as the squared
  uncertainty ratio of the maximal-current state. The value at `d = 4` is not in that file.
-/

public noncomputable section

open Real

namespace TauCeti.Coherence

/-- The fundamental angle `θ_d = π / (d + 1)`. -/
def theta (d : ℕ) : ℝ := π / ((d : ℝ) + 1)

/-- The explicit expression `2 (d - 1) / ((d + 1) cos² θ_d) * (((d + 1)² + 2) / 6 * sin² θ_d - 1)`
with `θ_d = π / (d + 1)`, which is the closed form of `C_N(d)²`, the squared uncertainty ratio of
the maximal-current state of the open tight-binding chain on `d` sites (physlib
`uncertaintyRatio_sq_eq`, for `2 ≤ d`). -/
def coherenceConstantSq (d : ℕ) : ℝ :=
  2 * ((d : ℝ) - 1) / (((d : ℝ) + 1) * Real.cos (theta d) ^ 2) *
    (((((d : ℝ) + 1) ^ 2 + 2) / 6) * Real.sin (theta d) ^ 2 - 1)

theorem theta_def (d : ℕ) : theta d = π / ((d : ℝ) + 1) := (rfl)

theorem coherenceConstantSq_def (d : ℕ) :
    coherenceConstantSq d =
      2 * ((d : ℝ) - 1) / (((d : ℝ) + 1) * Real.cos (theta d) ^ 2) *
        (((((d : ℝ) + 1) ^ 2 + 2) / 6) * Real.sin (theta d) ^ 2 - 1) := (rfl)

theorem theta_pos (d : ℕ) : 0 < theta d := by
  rw [theta_def]
  positivity

theorem cos_theta_pos {d : ℕ} (hd : 2 ≤ d) : 0 < Real.cos (theta d) := by
  have hd' : (3 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hd
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · linarith [theta_pos d, Real.pi_pos]
  · rw [theta_def, div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

/-- `C_N(d)²` as an explicit rational function of `d` and the index `λ₁(P_d)` of the path graph,
for `1 ≤ d`. -/
theorem coherenceConstantSq_eq_largestEigenvalue_pathGraph {d : ℕ} [Nonempty (Fin d)] :
    coherenceConstantSq d =
      2 * ((d : ℝ) - 1) /
          (((d : ℝ) + 1) * ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) *
        (((((d : ℝ) + 1) ^ 2 + 2) / 6) *
          (1 - ((SimpleGraph.pathGraph d).largestEigenvalue / 2) ^ 2) - 1) := by
  rw [SimpleGraph.largestEigenvalue_pathGraph, coherenceConstantSq_def, theta_def,
    mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0), ← Real.sin_sq]

/-- `C_N(4)² = (99 - 42 √5) / 5`: the squared coherence constant at the step where `λ₁(P_4) = φ`. -/
theorem coherenceConstantSq_four_eq :
    coherenceConstantSq 4 = (99 - 42 * √5) / 5 := by
  have h5 : √5 ^ 2 = (5 : ℝ) := Real.sq_sqrt (by norm_num)
  -- `(φ / 2)² = (3 + √5) / 8` and `1 - (3 + √5) / 8 = (5 - √5) / 8`
  have hc : (Real.goldenRatio / 2) ^ 2 = (3 + √5) / 8 := by
    rw [Real.goldenRatio]
    linear_combination (1 / 16) * h5
  have hs : 1 - (3 + √5) / 8 = (5 - √5) / 8 := by ring
  rw [coherenceConstantSq_eq_largestEigenvalue_pathGraph,
    SimpleGraph.largestEigenvalue_pathGraph_four, hc, hs]
  simp only [Nat.cast_ofNat]
  field_simp
  nlinarith [h5]

end TauCeti.Coherence
