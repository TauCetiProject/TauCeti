/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The extended `ℓᵖ` norm as a sum of powers

For a finite exponent `0 < p < ∞`, a family `f` lies in `ℓᵖ` exactly when the sum of the `p`-th
powers of the extended norms of its coordinates is finite
(`memℓp_iff_tsum_eNorm_rpow_ne_top`), and the extended norm of `f ∈ ℓᵖ` is the `1 / p`-th
power of that sum (`lp.eNorm_eq_tsum_rpow`). Mathlib states both facts with real norms, which
needs summability of the real series; in `ℝ≥0∞` every series has a sum, so these forms combine
directly with the `ℝ≥0∞`-valued `Lᵖ` seminorms of functions with values in `ℓᵖ`. The norm
formula is stated for `1 ≤ p`, where `ℓᵖ` is a normed group and so has an extended norm.
-/

public section

open scoped ENNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {p : ℝ≥0∞}

/-- For `0 < p < ∞`, a family lies in `ℓᵖ` if and only if the sum of the `p`-th powers of the
extended norms of its coordinates is finite. -/
theorem memℓp_iff_tsum_eNorm_rpow_ne_top (hp : 0 < p.toReal) {f : ∀ i, E i} :
    Memℓp f p ↔ ∑' i, ‖f i‖ₑ ^ p.toReal ≠ ∞ := by
  simp_rw [memℓp_gen_iff hp, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h]
    exact ENNReal.ofReal_ne_top
  · simpa only [ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]
      using ENNReal.summable_toReal h

/-- For `1 ≤ p < ∞`, the extended norm of `f ∈ ℓᵖ` is the `1 / p`-th power of the sum of the
`p`-th powers of the extended norms of its coordinates. -/
theorem lp.eNorm_eq_tsum_rpow [Fact (1 ≤ p)] (hp : p ≠ ∞) (f : lp E p) :
    ‖f‖ₑ = (∑' i, ‖f i‖ₑ ^ p.toReal) ^ (1 / p.toReal) := by
  have hp₀ : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
  simp_rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp₀.le]
  rw [lp.norm_eq_tsum_rpow hp₀,
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) ((lp.memℓp f).summable hp₀),
    ENNReal.ofReal_rpow_of_nonneg (tsum_nonneg fun _ ↦ by positivity) (by positivity)]
