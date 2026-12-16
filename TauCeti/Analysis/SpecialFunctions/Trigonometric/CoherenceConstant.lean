/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# The squared coherence constant as a trigonometric expression in `θ_d = π / (d + 1)`

For `d` sites, the squared coherence constant `C_N(d)²` is the explicit expression
`coherenceConstantSq d` in `θ_d = π / (d + 1)`. For `2 ≤ d` it is the squared uncertainty ratio
of the maximal-current state of the open tight-binding chain on `d` sites (the closed form is the
prior formalization `uncertaintyRatio_sq_eq` in physlib, see References).
The label `N` in `C_N` is a label, not a parameter: the argument is `d`.

## Main definitions

- `TauCeti.Coherence.theta` : the fundamental angle `θ_d = π / (d + 1)`.
- `TauCeti.Coherence.coherenceConstantSq` : the explicit expression for `C_N(d)²`.

## References

* `leanprover-community/physlib`, commit `7e0bd142f6`,
  `PhyslibAlpha/CondensedMatter/TightBindingChain/MaxCurrentState/Variances.lean`
  (`uncertaintyRatio_sq_eq`): prior formalization of the closed form of `C_N(d)²` as the squared
  uncertainty ratio of the maximal-current state.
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

end TauCeti.Coherence
