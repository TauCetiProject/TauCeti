/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Instances.NNReal.Lemmas

/-!
# The exponential as an isomorphism onto the units of `ℝ≥0`

The unit group `ℝ≥0ˣ` is the group of positive real numbers. The exponential is an isomorphism of
topological groups from the additive group of `ℝ`, written multiplicatively, to `ℝ≥0ˣ`, with the
logarithm as its inverse.

## Main declarations

* `NNReal.expUnits`: the isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`.
-/

public section

open scoped NNReal

namespace NNReal

/-- The exponential, as an isomorphism of topological groups from the additive group of `ℝ` to the
group `ℝ≥0ˣ` of positive real numbers. -/
noncomputable def expUnits : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun r := Units.mk0 (Real.exp r.toAdd).toNNReal (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'
  invFun u := .ofAdd (Real.log (u : ℝ≥0))
  left_inv r := by
    refine Multiplicative.toAdd.injective ?_
    exact (congrArg Real.log (Real.coe_toNNReal _ (Real.exp_pos _).le)).trans
      (Real.log_exp _)
  right_inv u := by
    refine Units.ext (NNReal.coe_injective ?_)
    exact (Real.coe_toNNReal _ (Real.exp_pos _).le).trans <|
      Real.exp_log (NNReal.coe_pos.2 (pos_iff_ne_zero.2 u.ne_zero))
  map_mul' r s := Units.ext <|
    (congrArg Real.toNNReal (Real.exp_add _ _)).trans (Real.toNNReal_mul (Real.exp_pos _).le)
  continuous_toFun := Units.continuous_iff.2
    ⟨continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_toAdd),
      (continuous_real_toNNReal.comp (Real.continuous_exp.comp continuous_toAdd)).inv₀ fun r ↦
        (Real.toNNReal_pos.2 (Real.exp_pos _)).ne'⟩
  continuous_invFun := continuous_ofAdd.comp <|
    (NNReal.continuous_coe.comp Units.continuous_val).log fun u ↦ by simp

/-- The underlying real number of `expUnits r` is `exp r`. -/
@[simp]
theorem coe_expUnits (r : Multiplicative ℝ) : ((expUnits r : ℝ≥0) : ℝ) = Real.exp r.toAdd :=
  Real.coe_toNNReal _ (Real.exp_pos _).le

/-- The inverse of `expUnits` is the logarithm. -/
@[simp]
theorem expUnits_symm_apply (u : ℝ≥0ˣ) : expUnits.symm u = .ofAdd (Real.log (u : ℝ≥0)) :=
  (rfl)

end NNReal
