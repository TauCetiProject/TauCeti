/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.RadicalElem

/-!
# Operator-norm bound for radical elements

For matrices over `ℝ` or `ℂ` with the operator norm, this file bounds the distance of
`Matrix.radicalElem D T = 1 + 2 (T - Tᴴ - Tᴴ D T) D` from `1` in terms of `‖T‖`, when `‖D‖ ≤ 1`.

## Main results

* `Matrix.norm_radicalElem_sub_one_le`: if `‖D‖ ≤ 1` and `‖T‖ ≤ t`, then
  `‖radicalElem D T - 1‖ ≤ 2 (2 t + t²)`.

## Attribution

Part of the adaptation of `New.Space.CuspFrame.radicalCovered` in
`src/Lib/Adelic/AutomorphicForms/Cuspidality.lean` of leanprover-community/riemann-hypothesis
(https://github.com/leanprover-community/riemann-hypothesis, commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), whose
archimedean estimate for radical elements this bound replaces.
-/

public section

namespace Matrix

open scoped Matrix.Norms.L2Operator

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- If `‖D‖ ≤ 1` and `‖T‖ ≤ t` in the operator norm, then
`‖radicalElem D T - 1‖ ≤ 2 (2 t + t²)`. -/
theorem norm_radicalElem_sub_one_le {D T : Matrix n n 𝕜} (hD : ‖D‖ ≤ 1) {t : ℝ}
    (hT : ‖T‖ ≤ t) : ‖radicalElem D T - 1‖ ≤ 2 * (2 * t + t ^ 2) := by
  have ht : 0 ≤ t := (norm_nonneg _).trans hT
  have hTs : ‖Tᴴ‖ ≤ t := by rwa [l2_opNorm_conjTranspose]
  have h_quad : ‖Tᴴ * D * T‖ ≤ t ^ 2 :=
    calc ‖Tᴴ * D * T‖ ≤ ‖Tᴴ‖ * ‖D‖ * ‖T‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ t * 1 * t := by gcongr
      _ = t ^ 2 := by ring
  have h_mul : ‖(T - Tᴴ - Tᴴ * D * T) * D‖ ≤ 2 * t + t ^ 2 :=
    calc _ ≤ ‖T - Tᴴ - Tᴴ * D * T‖ * ‖D‖ := norm_mul_le _ _
      _ ≤ ‖T - Tᴴ - Tᴴ * D * T‖ * 1 := by gcongr
      _ ≤ ‖T‖ + ‖Tᴴ‖ + ‖Tᴴ * D * T‖ := by
          rw [mul_one]
          exact (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ 2 * t + t ^ 2 := by linarith
  rw [radicalElem_def, add_sub_cancel_left, two_mul]
  calc _ ≤ ‖(T - Tᴴ - Tᴴ * D * T) * D‖ + ‖(T - Tᴴ - Tᴴ * D * T) * D‖ := norm_add_le _ _
    _ ≤ 2 * (2 * t + t ^ 2) := by linarith

end Matrix
