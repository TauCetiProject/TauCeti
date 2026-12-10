/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The W-cycle recursion

The convergence proof of the multigrid W-cycle by perturbation of the two-grid bound reduces to a
scalar recursive inequality: if `ζ` bounds the two-grid iteration matrix and `C` the perturbation
caused by solving the coarse problem approximately with `γ` cycles, the norms `z ℓ` of the
multigrid iteration matrices satisfy `z 0 = 0` and `z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ`. This file
proves that such a sequence stays bounded, uniformly in the level `ℓ`, once `ζ` is below an
explicit threshold.

## Main declarations

* `TauCeti.le_of_wCycle_recursion`: if `γ ≥ 2`, `C γ > 1` and
  `ζ ≤ ((γ - 1) / γ) (C γ)^(-1 / (γ - 1))`, every nonnegative sequence with `z 0 = 0` and
  `z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ` satisfies `z ℓ ≤ γ ζ / (γ - 1)` for every `ℓ`, and this bound is
  less than `1`.

## References

* W. Hackbusch, *Iterative Solution of Large Sparse Systems of Equations*, 2nd ed., Applied
  Mathematical Sciences 95, Springer, 2016, Lemma 11.40 with (11.68c), p. 302.
* lean-NASC (B. J. Braams, Apache-2.0), `NASC/Multilevel.lean`, whose
  `NASC.exists_wCycle_uniform_bound` is a uniform bound for a W-cycle recursion of this kind.
-/

public section

namespace TauCeti

/-- **The W-cycle recursion** (Hackbusch, Lemma 11.40). Let `γ ≥ 2` and `C γ > 1`, and let
`ζ ≤ ((γ - 1) / γ) (C γ)^(-1 / (γ - 1))`. Every sequence `z` of nonnegative reals with `z 0 = 0`
and `z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ` for all `ℓ` satisfies `z ℓ ≤ γ / (γ - 1) * ζ` for all `ℓ`, and
`γ / (γ - 1) * ζ < 1`. -/
theorem le_of_wCycle_recursion {γ : ℕ} (hγ : 2 ≤ γ) {C ζ : ℝ} (hC : 1 < C * γ)
    (hζC : ζ ≤ ((γ - 1) / γ) * (C * γ) ^ (-(1 / ((γ : ℝ) - 1)))) {z : ℕ → ℝ}
    (hz : ∀ ℓ, 0 ≤ z ℓ) (hz0 : z 0 = 0) (hrec : ∀ ℓ, z (ℓ + 1) ≤ ζ + C * z ℓ ^ γ) :
    (∀ ℓ, z ℓ ≤ γ / (γ - 1) * ζ) ∧ (γ : ℝ) / (γ - 1) * ζ < 1 := by
  obtain ⟨n, rfl⟩ : ∃ n, γ = n + 2 := ⟨γ - 2, by omega⟩
  have hζ : 0 ≤ ζ := by simpa [hz0] using (hz 1).trans (hrec 0)
  -- Write `γ - 1 = n + 1` and `b = γ ζ / (γ - 1)` for the claimed bound.
  have hk : ((n + 2 : ℕ) : ℝ) - 1 = n + 1 := by push_cast; ring
  rw [hk] at hζC ⊢
  set b : ℝ := ((n + 2 : ℕ) : ℝ) / (n + 1) * ζ with hb_def
  have hb : 0 ≤ b := by positivity
  have hCγ : 0 < C * (n + 2 : ℕ) := one_pos.trans hC
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left hCγ.le (by positivity)
  -- The threshold on `ζ` says exactly `b ≤ (C γ)^(-1 / (γ - 1))`.
  have hbr : b ≤ (C * (n + 2 : ℕ)) ^ (-(1 / ((n : ℝ) + 1))) := by
    calc b = ((n + 2 : ℕ) : ℝ) / (n + 1) * ζ := hb_def
      _ ≤ ((n + 2 : ℕ) : ℝ) / (n + 1) *
          ((n + 1) / (n + 2 : ℕ) * (C * (n + 2 : ℕ)) ^ (-(1 / ((n : ℝ) + 1)))) := by gcongr
      _ = (C * (n + 2 : ℕ)) ^ (-(1 / ((n : ℝ) + 1))) := by field_simp
  -- Hence `C γ b^(γ - 1) ≤ 1`, which makes `[0, b]` invariant under `t ↦ ζ + C t^γ`.
  have hpow : C * (n + 2 : ℕ) * b ^ (n + 1) ≤ 1 := by
    have h := pow_le_pow_left₀ hb hbr (n + 1)
    -- `Real.rpow_mul_natCast` multiplies the exponent by the cast `((n + 1 : ℕ) : ℝ)`, so the
    -- product `-1 / (γ - 1) * (γ - 1)` must be simplified to `-1` with that cast pushed in.
    have hexp : -(1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = -1 := by
      push_cast
      field_simp
    rw [← Real.rpow_mul_natCast hCγ.le, hexp, Real.rpow_neg_one] at h
    calc C * (n + 2 : ℕ) * b ^ (n + 1) ≤ C * (n + 2 : ℕ) * (C * (n + 2 : ℕ))⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ hCγ.ne'
  have hstep : ζ + C * b ^ (n + 2) ≤ b := by
    have hζb : ζ = b - b / (n + 2 : ℕ) := by
      rw [hb_def]
      field_simp
      push_cast
      ring
    have hCb : C * b ^ (n + 2) ≤ b / (n + 2 : ℕ) := by
      rw [le_div_iff₀ (by positivity)]
      calc C * b ^ (n + 2) * (n + 2 : ℕ) = C * (n + 2 : ℕ) * b ^ (n + 1) * b := by ring
        _ ≤ 1 * b := by gcongr
        _ = b := one_mul b
    linarith
  refine ⟨fun ℓ => ?_, hbr.trans_lt (Real.rpow_lt_one_of_one_lt_of_neg hC (by
    rw [neg_lt_zero]; positivity))⟩
  induction ℓ with
  | zero => rw [hz0]; exact hb
  | succ ℓ ih =>
    calc z (ℓ + 1) ≤ ζ + C * z ℓ ^ (n + 2) := hrec ℓ
      _ ≤ ζ + C * b ^ (n + 2) := by gcongr; exact hz ℓ
      _ ≤ b := hstep

end TauCeti
