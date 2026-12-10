/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Group.Units

/-!
# Decay mass on indefinite unitary groups

For a complex sesquilinear form with unitary Gram matrix `J`, the mass of a power-decaying
majorant on `Matrix.unitaryGroupOf J` is bounded by the volume of the operator-norm unit ball
about the identity times an explicit constant. This includes the groups `U(p, q)`.

The majorant `D * (2 / ‖g‖) ^ A` follows the one-place factor in
`New.Exchange.integral_typeKernelMajorant_le`, used to undo smoothing in
`New.Exchange.norm_le_half_of_le_firstMinimum`. Both are in
[grh-lean, `New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean` at `72fead1`][reference]
(Apache 2.0, Copyright 2026 Anthropic, PBC). Here the Haar normalization is left explicit.

[reference]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Determinant/AuxiliaryForms/DeepLevelVanishing.lean
-/

public section

open MeasureTheory Module
open scoped Matrix.Norms.L2Operator NNReal

namespace Matrix.unitaryGroupOf

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On `unitaryGroupOf J` for a unitary matrix `J`, the majorant `D * (2 / ‖g‖) ^ A` is integrable
with respect to a left-invariant measure finite on compact sets when `A > 4 * (card n)^2`.
This threshold is twice the real matrix dimension. The integral is bounded by the mass of the
operator-norm unit ball about `1` times the stated constant. -/
theorem integrable_and_integral_div_norm_pow_le {J : Matrix n n ℂ}
    [MeasurableSpace (unitaryGroupOf J)] [BorelSpace (unitaryGroupOf J)]
    (μ : Measure (unitaryGroupOf J)) [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ]
    (hJ : J ∈ unitary (Matrix n n ℂ)) (D : ℝ≥0) {A : ℕ} (hA : 4 * (Fintype.card n) ^ 2 < A) :
    Integrable (fun g : unitaryGroupOf J ↦ (D : ℝ) * (2 / ‖((g : GL n ℂ) : Matrix n n ℂ)‖) ^ A) μ ∧
      ∫ g, (D : ℝ) * (2 / ‖((g : GL n ℂ) : Matrix n n ℂ)‖) ^ A ∂μ ≤
        (D : ℝ) * 2 ^ A * (3 ^ (2 * (Fintype.card n) ^ 2) * A /
          (A - 4 * (Fintype.card n : ℝ) ^ 2)) *
          μ.real {g | ‖((g : GL n ℂ) : Matrix n n ℂ) - 1‖ ≤ 1} := by
  have hd : finrank ℝ (Matrix n n ℂ) = 2 * (Fintype.card n) ^ 2 := by
    rw [Module.finrank_matrix, Complex.finrank_real_complex]
    ring
  have hA' : 2 * finrank ℝ (Matrix n n ℂ) < (A : ℝ) := by
    rw [hd]
    exact_mod_cast (show 2 * (2 * (Fintype.card n) ^ 2) < A by simpa [← mul_assoc] using hA)
  have he (r : ℝ) (hr : 0 ≤ r) : (D : ℝ) * (2 / r) ^ A = (D : ℝ) * 2 ^ A * r ^ (-(A : ℝ)) := by
    rw [div_pow, Real.rpow_neg hr, Real.rpow_natCast, div_eq_mul_inv, ← mul_assoc]
  simp_rw [he _ (norm_nonneg _)]
  have hball := (isCompact_setOf_norm_sub_le (Unitary.isUnit_coe (U := ⟨J, hJ⟩)) 1 1).measure_ne_top
    (μ := μ)
  have hnorm : Continuous fun g : unitaryGroupOf J ↦ ‖((g : GL n ℂ) : Matrix n n ℂ)‖ :=
    (Units.continuous_val.comp continuous_subtypeVal).norm
  have hmass := integrable_and_integral_norm_mul_rpow_neg_le μ hJ (.id _) 1
    (by simpa only [MonoidHom.id_apply, one_mul] using hnorm.aemeasurable (μ := μ)) hball hA'
  simp only [MonoidHom.id_apply, one_mul] at hmass
  refine ⟨hmass.1.const_mul _, ?_⟩
  have hdim : 2 * (finrank ℝ (Matrix n n ℂ) : ℝ) = 4 * (Fintype.card n : ℝ) ^ 2 := by
    rw [hd]
    push_cast
    ring
  rw [hdim, hd] at hmass
  rw [integral_const_mul, mul_assoc ((D : ℝ) * 2 ^ A)]
  exact mul_le_mul_of_nonneg_left hmass.2 (by positivity)

end Matrix.unitaryGroupOf
