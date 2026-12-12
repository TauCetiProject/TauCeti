/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Topology.ContinuousMap.Multiplier
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Continuous multipliers over p-adic scalars

Multiplication by the constant `p⁻¹` on `C(ℤ_p, ℚ_p)` has norm `p`, attained by the constant `1`,
and is not contractive; multiplication by `p` has norm `p⁻¹` and is contractive. The former
multiplier is contractive on the zero coefficient module, showing why the general module criterion
needs a vector of positive seminorm.

On the commutative ring `ℚ_p × ℚ_p`, whose sup norm has `‖1‖ = 1`, multiplication by the constant
`(p⁻¹, 1)` has norm `p`, attained by the constant `1`, but fixes the nonzero constant `(0, 1)`.
Thus norm-one identity suffices for the scalar-ring operator norm formula, while it does not give
the multiplicative identity `‖r • e‖ = ‖r‖ * ‖e‖` of `NormSMulClass`.
-/

open ContinuousMap

variable {p : ℕ} [hp : Fact p.Prime]

-- The constant `p⁻¹` has sup norm `p`.
example : ‖const ℤ_[p] (p : ℚ_[p])⁻¹‖ = (p : ℝ) := by
  simp [norm_eq_iSup_norm, norm_inv, Padic.norm_p]

-- The image of the constant `1` under multiplication by `p⁻¹` has norm `p`, attaining the
-- operator norm.
example : ‖(const ℤ_[p] (p : ℚ_[p])⁻¹).smulCLM (1 : C(ℤ_[p], ℚ_[p]))‖ = (p : ℝ) ∧
    ((const ℤ_[p] (p : ℚ_[p])⁻¹).smulCLM (E := ℚ_[p])).ringOpNorm = (p : ℝ) := by
  have hn : ‖const ℤ_[p] (p : ℚ_[p])⁻¹‖ = (p : ℝ) := by
    simp [norm_eq_iSup_norm, norm_inv, Padic.norm_p]
  rw [norm_smulCLM_apply_one, ringOpNorm_smulCLM_self, hn]
  exact ⟨rfl, rfl⟩

example : ¬ LipschitzWith 1 ((const ℤ_[p] (p : ℚ_[p])⁻¹).smulCLM (E := ℚ_[p])) := by
  have hn : ‖const ℤ_[p] (p : ℚ_[p])⁻¹‖ = (p : ℝ) := by
    simp [norm_eq_iSup_norm, norm_inv, Padic.norm_p]
  rw [lipschitzWith_smulCLM_self_iff, hn, NNReal.coe_one]
  exact not_le.mpr (by exact_mod_cast hp.out.one_lt)

example : ((const ℤ_[p] (p : ℚ_[p])).smulCLM (E := ℚ_[p])).ringOpNorm = (p : ℝ)⁻¹ := by
  simp [norm_eq_iSup_norm, Padic.norm_p]

example : LipschitzWith 1 ((const ℤ_[p] (p : ℚ_[p])).smulCLM (E := ℚ_[p])) := by
  rw [lipschitzWith_smulCLM_self_iff]
  simpa [norm_eq_iSup_norm, Padic.norm_p] using (Padic.norm_p_lt_one (p := p)).le

-- On the zero module, even the multiplier by `p⁻¹` is contractive: the module criterion needs a
-- vector of positive seminorm.
example : LipschitzWith 1
    ((const ℤ_[p] (p : ℚ_[p])⁻¹).smulCLM (E := Fin 0 → ℚ_[p])) := by
  have hzero : (const ℤ_[p] (p : ℚ_[p])⁻¹).smulCLM (E := Fin 0 → ℚ_[p]) = 0 :=
    Subsingleton.elim _ _
  rw [hzero]
  exact LipschitzWith.of_dist_le_mul fun f h ↦ by simp

-- This norm is norm-one but not multiplicative: the two coordinate idempotents annihilate.
example : ¬ NormSMulClass (ℚ_[p] × ℚ_[p]) (ℚ_[p] × ℚ_[p]) := by
  intro h
  have := norm_smul ((1, 0) : ℚ_[p] × ℚ_[p]) ((0, 1) : ℚ_[p] × ℚ_[p])
  norm_num [Prod.norm_def, smul_eq_mul] at this

-- For `g` the constant `(p⁻¹, 1)`, the constant `1` attains the operator norm `p`.
example :
    ‖(const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])).smulCLM
      (1 : C(ℤ_[p], ℚ_[p] × ℚ_[p]))‖ = (p : ℝ) ∧
    ((const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])).smulCLM
      (E := ℚ_[p] × ℚ_[p])).ringOpNorm = (p : ℝ) := by
  have hn : ‖const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])‖ = (p : ℝ) := by
    simp [norm_eq_iSup_norm, Prod.norm_def, norm_inv, Padic.norm_p,
      max_eq_left (by exact_mod_cast hp.out.one_lt.le : (1 : ℝ) ≤ p)]
  rw [norm_smulCLM_apply_one, ringOpNorm_smulCLM_self, hn]
  exact ⟨rfl, rfl⟩

-- The nonzero constant `(0, 1)` is fixed by the same multiplier, so its ratio is only `1`.
example :
    (const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])).smulCLM
      (const ℤ_[p] ((0, 1) : ℚ_[p] × ℚ_[p])) = const ℤ_[p] (0, 1) ∧
      ‖const ℤ_[p] ((0, 1) : ℚ_[p] × ℚ_[p])‖ = 1 := by
  constructor
  · ext x <;> simp [smul_eq_mul]
  · simp [norm_eq_iSup_norm, Prod.norm_def]

-- Empty domains are included in the exact norm theorem.
example (g : C(Empty, ℚ_[p])) : (g.smulCLM (E := ℚ_[p])).ringOpNorm = 0 := by
  rw [ringOpNorm_smulCLM_self]
  exact Subsingleton.elim g 0 ▸ norm_zero
