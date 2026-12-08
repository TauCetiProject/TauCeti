/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Soft-coupling attenuation and the dark-ring transfer matrix

For a dimensionless coupling `κ ≥ 0` the soft-coupling attenuation factor is
`softCoupling κ = 1 / (1 + κ) ∈ (0, 1]`, and the dark-ring transfer matrix on `Fin N` is the
rank-one matrix `softCoupling κ • vecMulVec v v`. It is positive semidefinite.

## Main results

* `TauCeti.softCoupling_bounds`: `0 < softCoupling κ ≤ 1` for `0 ≤ κ`.
* `TauCeti.darkRingTransfer_posSemidef`: `darkRingTransfer N κ v` is positive semidefinite
  for `0 ≤ κ`.
-/

@[expose] public section

namespace TauCeti

/-- Soft-coupling attenuation factor `1 / (1 + κ)` for a dimensionless coupling `κ`. -/
noncomputable def softCoupling (κ : ℝ) : ℝ := 1 / (1 + κ)

/-- For `0 ≤ κ`, the soft-coupling factor lies in `(0, 1]`. -/
theorem softCoupling_bounds {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < softCoupling κ ∧ softCoupling κ ≤ 1 := by
  unfold softCoupling
  exact ⟨by positivity, div_le_one_of_le₀ (by linarith) (by linarith)⟩

/-- The dark-ring transfer matrix `softCoupling κ • vecMulVec v v` on `Fin N`. -/
noncomputable def darkRingTransfer (N : ℕ) (κ : ℝ) (v : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  softCoupling κ • Matrix.vecMulVec v v

/-- For `0 ≤ κ`, the dark-ring transfer matrix is positive semidefinite: it is a nonnegative
multiple of the Gram matrix `vecMulVec v v` (`Matrix.posSemidef_vecMulVec_self_star`). -/
theorem darkRingTransfer_posSemidef (N : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (v : Fin N → ℝ) :
    (darkRingTransfer N κ v).PosSemidef := by
  have h := Matrix.posSemidef_vecMulVec_self_star v
  simp only [star_trivial] at h
  exact h.smul (softCoupling_bounds hκ).1.le

end TauCeti
