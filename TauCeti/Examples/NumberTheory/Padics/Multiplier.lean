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

Multiplication by the constant `p⁻¹` on `C(ℤ_p, ℚ_p)` has norm `p` and is not contractive;
multiplication by `p` has norm `p⁻¹` and is contractive. The former multiplier is contractive
on the zero coefficient module, showing why exact norm statements require a nonzero module.

On the norm-one ring `ℚ_p × ℚ_p`, multiplication by the constant `(p⁻¹, 1)` again has norm `p`,
but fixes the nonzero constant `(0, 1)`. Thus norm-one identity suffices for the scalar-ring
operator norm formula, while it does not imply norm-preserving scalar multiplication.
-/

open ContinuousMap

variable {p : ℕ} [hp : Fact p.Prime]

example : ((const ℤ_[p] (p : ℚ_[p])⁻¹).smulCLM (E := ℚ_[p])).ringOpNorm = (p : ℝ) := by
  rw [ringOpNorm_smulCLM_self]
  have h := norm_smul_const (1 : C(ℤ_[p], ℚ_[p])) (p : ℚ_[p])⁻¹
  simpa [norm_inv, Padic.norm_p] using h

example : ¬ LipschitzWith 1 ((const ℤ_[p] (p : ℚ_[p])⁻¹).smulCLM (E := ℚ_[p])) := by
  rw [lipschitzWith_one_smulCLM_self_iff]
  have h := norm_smul_const (1 : C(ℤ_[p], ℚ_[p])) (p : ℚ_[p])⁻¹
  have hn : ‖const ℤ_[p] (p : ℚ_[p])⁻¹‖ = (p : ℝ) := by
    simpa [norm_inv, Padic.norm_p] using h
  rw [hn]
  exact not_le.mpr (by exact_mod_cast hp.out.one_lt)

example : ((const ℤ_[p] (p : ℚ_[p])).smulCLM (E := ℚ_[p])).ringOpNorm = (p : ℝ)⁻¹ := by
  rw [ringOpNorm_smulCLM_self]
  have h := norm_smul_const (1 : C(ℤ_[p], ℚ_[p])) (p : ℚ_[p])
  simpa [Padic.norm_p] using h

example : LipschitzWith 1 ((const ℤ_[p] (p : ℚ_[p])).smulCLM (E := ℚ_[p])) := by
  apply (lipschitzWith_one_smulCLM_self_iff _).mpr
  have h := norm_smul_const (1 : C(ℤ_[p], ℚ_[p])) (p : ℚ_[p])
  have hn : ‖const ℤ_[p] (p : ℚ_[p])‖ = (p : ℝ)⁻¹ := by simpa [Padic.norm_p] using h
  rw [hn]
  simpa only [Padic.norm_p] using (Padic.norm_p_lt_one (p := p)).le

-- On the zero module, even the multiplier by `p⁻¹` is contractive.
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

example :
    ((const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])).smulCLM
      (E := ℚ_[p] × ℚ_[p])).ringOpNorm = (p : ℝ) := by
  rw [ringOpNorm_smulCLM_self]
  have hc : ‖const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])‖ ≤ (p : ℝ) := by
    apply (norm_le _ (by positivity)).mpr
    intro x
    simp only [const_apply, Prod.norm_def, norm_inv, Padic.norm_p, inv_inv, norm_one]
    exact max_le le_rfl (by exact_mod_cast hp.out.one_lt.le)
  refine hc.antisymm ?_
  have h := (const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])).norm_coe_le_norm 0
  simpa [Prod.norm_def, norm_inv, Padic.norm_p,
    max_eq_left (by exact_mod_cast hp.out.one_lt.le : (1 : ℝ) ≤ p)] using h

example :
    (const ℤ_[p] (((p : ℚ_[p])⁻¹, 1) : ℚ_[p] × ℚ_[p])).smulCLM
      (const ℤ_[p] ((0, 1) : ℚ_[p] × ℚ_[p])) = const ℤ_[p] (0, 1) ∧
      ‖const ℤ_[p] ((0, 1) : ℚ_[p] × ℚ_[p])‖ = 1 := by
  constructor
  · ext x <;> simp [smul_eq_mul]
  · have h := norm_smul_const (1 : C(ℤ_[p], ℚ_[p])) ((0, 1) : ℚ_[p] × ℚ_[p])
    simpa [Prod.norm_def] using h

-- Empty domains are included in the exact norm theorem.
example (g : C(Empty, ℚ_[p])) : (g.smulCLM (E := ℚ_[p])).ringOpNorm = 0 := by
  rw [ringOpNorm_smulCLM_self]
  exact Subsingleton.elim g 0 ▸ norm_zero
