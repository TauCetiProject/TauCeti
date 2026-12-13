/-
Copyright (c) 2026 Eduardo Nava-Hernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eduardo Nava-Hernández, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-!
# Attenuated rank-one matrices `1 / (1 + κ) • vecMulVec v v`

For a nonnegative damping parameter `κ : ℝ`, the attenuation factor `1 / (1 + κ)` lies in `(0, 1]`,
and scaling the real symmetric rank-one matrix `Matrix.vecMulVec v v` by it preserves positive
semidefiniteness.

## Main definitions and results

- `TauCeti.Matrix.attenuation` : the factor `1 / (1 + κ)`.
- `TauCeti.Matrix.attenuation_bounds` : for `0 ≤ κ`, `0 < attenuation κ ∧ attenuation κ ≤ 1`.
- `TauCeti.Matrix.attenuatedVecMulVec` : `attenuation κ • Matrix.vecMulVec v v`.
- `TauCeti.Matrix.posSemidef_attenuatedVecMulVec` : for `0 ≤ κ`,
  `(attenuatedVecMulVec κ v).PosSemidef`.
-/

@[expose] public section

namespace TauCeti.Matrix

/-- The attenuation factor `1 / (1 + κ)`. -/
noncomputable def attenuation (κ : ℝ) : ℝ :=
  1 / (1 + κ)

/-- Unfolding lemma for `attenuation`. -/
theorem attenuation_def (κ : ℝ) : attenuation κ = 1 / (1 + κ) := rfl

/-- For `0 ≤ κ`, the attenuation factor satisfies `0 < 1 / (1 + κ) ≤ 1`. -/
theorem attenuation_bounds {κ : ℝ} (hκ : 0 ≤ κ) :
    0 < attenuation κ ∧ attenuation κ ≤ 1 := by
  have hpos : 0 < 1 + κ := by linarith
  refine ⟨by unfold attenuation; positivity, ?_⟩
  unfold attenuation
  exact (div_le_one hpos).2 (by linarith)

/-- The attenuated real rank-one matrix `(1 / (1 + κ)) • vecMulVec v v`. -/
noncomputable def attenuatedVecMulVec {ι : Type*} (κ : ℝ) (v : ι → ℝ) : Matrix ι ι ℝ :=
  attenuation κ • Matrix.vecMulVec v v

/-- Unfolding lemma for `attenuatedVecMulVec`. -/
theorem attenuatedVecMulVec_def {ι : Type*} (κ : ℝ) (v : ι → ℝ) :
    attenuatedVecMulVec κ v = attenuation κ • Matrix.vecMulVec v v := rfl

/-- Entrywise formula for `attenuatedVecMulVec`. -/
theorem attenuatedVecMulVec_apply {ι : Type*} (κ : ℝ) (v : ι → ℝ) (i j : ι) :
    attenuatedVecMulVec κ v i j = attenuation κ * (v i * v j) := rfl

/-- For `0 ≤ κ`, the attenuated rank-one matrix `attenuatedVecMulVec κ v` is positive
semidefinite. -/
theorem posSemidef_attenuatedVecMulVec {ι : Type*} {κ : ℝ} (hκ : 0 ≤ κ) (v : ι → ℝ) :
    (attenuatedVecMulVec κ v).PosSemidef := by
  have hpos : 0 ≤ attenuation κ := (attenuation_bounds hκ).1.le
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul hpos

end TauCeti.Matrix
