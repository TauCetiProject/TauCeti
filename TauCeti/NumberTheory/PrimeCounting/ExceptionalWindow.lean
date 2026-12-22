/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.NumberTheory.PrimeCounting.WindowBudget

/-!
# Power savings from a gap at the exceptional-zero cutoff

For Jacobi averages in a prime progression, a surviving exceptional term is only large if its
zero lies in a single common near-one window for all the refined moduli. Outside that window,
the factor `U^(β - 1)` is small enough to pay for any prescribed power of the search scale.

This comparison is used in L. Alpöge's formalization of Dirichlet GRH
(<https://github.com/leanprover-community/riemann-hypothesis>), in the Jacobi prime-window argument.
-/

public section

open Filter Real

namespace TauCeti

/-- Suppose the search endpoint `U` satisfies logarithmic scale separation with base modulus
`m`. For every common conductor bound `Q ≤ m * Y^A`, a real exponent at or below the cutoff
`1 - c / log Q` gives a saving `U^(β - 1)`. It absorbs any fixed coefficient `K` at the
prescribed power `Y^(-B)`, uniformly in `m`, `Q`, `U`, and `β`. -/
theorem exists_eventually_mul_rpow_sub_one_le_mul_rpow_of_le_exceptional_cutoff
    {c η : ℝ} (hc : 0 < c) (hη : 0 < η) (A B K : ℝ) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ Y : ℝ in atTop, ∀ (m : ℕ) (Q U β : ℝ),
      1 < Q → Q ≤ m * Y ^ A → 0 < U →
      C * log Y * (log m + log Y) ≤ log U → β ≤ 1 - c / log Q →
      K * U ^ (β - 1) ≤ η * Y ^ (-B) := by
  let k := max 1 K
  have hk : 0 < k := zero_lt_one.trans_le (le_max_left ..)
  obtain ⟨C, hC, hbudget⟩ :=
    exists_eventually_exp_neg_mul_log_div_add_exp_neg_mul_sqrt_log_le_mul_rpow
      hc (div_pos hη hk) A B
  refine ⟨C, hC, ?_⟩
  filter_upwards [hbudget, eventually_ge_atTop (1 : ℝ)] with Y hY hY₁ m Q U β hQ hQm hU hscale hβ
  have hlogY := log_nonneg hY₁
  have hlogU := (mul_nonneg (mul_nonneg (zero_le_one.trans hC) hlogY)
    (add_nonneg (log_natCast_nonneg m) hlogY)).trans hscale
  have hpow : U ^ (β - 1) ≤ exp (-(c * log U / log Q)) := by
    rw [rpow_def_of_pos hU, exp_le_exp]
    calc
      _ ≤ log U * (-(c / log Q)) := mul_le_mul_of_nonneg_left (by linarith only [hβ]) hlogU
      _ = _ := by ring
  have hsmall := hY m Q U U hQ hQm hU
    (sqrt_le_self_iff.mpr (.inr ((log_nonneg_iff hU).mp hlogU))) hscale
  have h : U ^ (β - 1) ≤ η / k * Y ^ (-B) :=
    hpow.trans ((le_add_of_nonneg_right (exp_nonneg _)).trans hsmall)
  calc
    K * U ^ (β - 1) ≤ k * U ^ (β - 1) :=
      mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)
    _ ≤ k * (η / k * Y ^ (-B)) := mul_le_mul_of_nonneg_left h hk.le
    _ = η * Y ^ (-B) := by rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel_left₀ _ hk.ne']

end TauCeti
