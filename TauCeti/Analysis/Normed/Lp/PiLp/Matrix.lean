/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic

/-!
# Finite matrix norms with a supremum coordinate

The counting ℓᵖ norm of the row supremum norms is bounded by the counting ℓᵖ norm
of the column ℓᵖ norms. In particular, a common bound on the column norms gives a
bound with the number of columns raised to the reciprocal exponent. This permits
scalar random-sum estimates to control sums in finite supremum-norm spaces.
-/

public noncomputable section

open scoped ENNReal

namespace PiLp

variable {ι κ E : Type*} [Fintype ι] [Fintype κ] [SeminormedAddCommGroup E]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The ℓᵖ norm of row supremum norms is at most the ℓᵖ norm of column ℓᵖ norms. -/
theorem norm_toLp_pi_le_norm_toLp_flip (hp : p ≠ ∞) (x : ι → κ → E) :
    ‖WithLp.toLp p x‖ ≤
      ‖WithLp.toLp p (fun j ↦ WithLp.toLp p (fun i ↦ x i j))‖ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  calc
    ‖WithLp.toLp p x‖ ≤ ‖WithLp.toLp p (fun i ↦ WithLp.toLp p (x i))‖ :=
      norm_mono fun i ↦ norm_ofLp_le (WithLp.toLp p (x i))
    _ = _ := by
      apply (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) hp0.ne').mp
      simp_rw [norm_rpow_eq_sum hp0]
      exact Finset.sum_comm

/-- A common column ℓᵖ bound controls the ℓᵖ norm of the row supremum norms,
with the sharp cardinality factor. -/
theorem norm_toLp_pi_le_card_rpow_mul (hp : p ≠ ∞) (x : ι → κ → E)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖WithLp.toLp p (fun i ↦ x i j)‖ ≤ C) :
    ‖WithLp.toLp p x‖ ≤ (Fintype.card κ : ℝ) ^ (1 / p.toReal) * C := by
  calc
    ‖WithLp.toLp p x‖ ≤
        ‖WithLp.toLp p (fun j ↦ WithLp.toLp p (fun i ↦ x i j))‖ :=
      norm_toLp_pi_le_norm_toLp_flip hp x
    _ ≤ ‖WithLp.toLp p (fun _ : κ ↦ C)‖ :=
      norm_mono fun j ↦ (h j).trans_eq (Real.norm_of_nonneg hC).symm
    _ = _ := by
      simpa [Function.const_def, ENNReal.toReal_div, Real.norm_of_nonneg hC] using
        norm_toLp_const (ι := κ) hp C

end PiLp
