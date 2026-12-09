/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.AdmissibleData
import TauCeti.Analysis.Normed.Operator.KernelChain
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RamificationBudget
import TauCeti.NumberTheory.LFunctions.Zeros.OneSidedBound.RowBudget

/-!
# The archimedean budget of a finite theta-lift chain

At fixed class representatives the finite sums can be iterated even if invariance is known
only for the full combination, not for individual summands. Pointwise kernel bounds and
the coefficient `ℓ¹` bound then control the norm of the resulting vector before restriction.
Squaring doubles these overheads, but not the row costs or the saving in the squared norm
from restriction. The separated scales absorb the overheads into the exponent's error term
`f · (x · b) · (log b)^3`, where `f` is the number of infinite places of the host field.

This is the norm aggregation in `New.Data.weylNormSq_restrictedChain_le` in
[`New/UpperBound/Size/ArchimedeanSize.lean` of lsernau/grh-lean][short-proof].

[short-proof]: https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/UpperBound/Size/ArchimedeanSize.lean
-/

public section

open Finset NumberField Real

namespace TauCeti.OneSidedBound.AdmissibleData

variable {P : Parameters} {vacuumBound : NNReal} {x : ℕ}

-- Keep the polynomial overheads separate from the error in the row-cost comparison.
private theorem archimedeanOverheads_le (D : AdmissibleData P vacuumBound x) :
    let L := log (D.b : ℝ)
    let f : ℝ := Fintype.card (InfinitePlace (P.hostField (22 * D.e)))
    let A : ℝ := f * (x * D.b : ℕ)
    (x : ℝ) ^ 70 + x ^ 56 + 2 * (x ^ 60 + (2 ^ D.e : ℕ) * (x ^ 30 + x ^ 50)) +
      32 * A * L ≤ A * L ^ 3 / 2 := by
  intro L f A
  have hL : 64 ≤ L := D.sixty_four_le_log_b
  have hx : (8 : ℝ) ≤ x := calc
    _ ≤ L := by linarith
    _ ≤ L ^ 100 := le_self_pow₀ (by linarith) (by decide)
    _ ≤ _ := D.log_b_pow_le
  have hm : ((2 ^ D.e : ℕ) : ℝ) ≤ x := Nat.cast_le.mpr D.chainLength_le_cutoff
  have hx₁ : (1 : ℝ) ≤ x := by linarith
  have hpow {i : ℕ} (hi : i ≤ 70) : (x : ℝ) ^ i ≤ x ^ 70 := pow_le_pow_right₀ hx₁ hi
  have hpoly : (x : ℝ) ^ 70 + x ^ 56 + 2 * (x ^ 60 + (2 ^ D.e : ℕ) * (x ^ 30 + x ^ 50)) ≤
      (x : ℝ) ^ 72 := calc
    _ ≤ (x : ℝ) ^ 70 + x ^ 70 + 2 * (x ^ 70 + x * (x ^ 70 + x ^ 70)) := by
      apply add_le_add (add_le_add le_rfl (hpow (by decide)))
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact add_le_add (hpow (by decide))
        (mul_le_mul hm (add_le_add (hpow (by decide)) (hpow (by decide))) (by positivity)
          (by positivity))
    _ = (4 + 4 * (x : ℝ)) * x ^ 70 := by ring
    _ ≤ (x : ℝ) ^ 2 * x ^ 70 := by
      gcongr
      nlinarith [sq_nonneg ((x : ℝ) - 8)]
    _ = _ := by ring
  have hxb : (x : ℝ) ^ 72 ≤ D.b := by
    exact_mod_cast (calc
      x ^ 72 ≤ x ^ (10 ^ 6) := pow_le_pow_right₀ D.x_pos (by decide)
      _ ≤ D.x₁ := D.pow_x_le_x₁
      _ ≤ D.x₁ ^ (10 ^ 6) := Nat.le_self_pow (by decide) _
      _ ≤ D.b := D.pow_x₁_le_b)
  have hf : 1 ≤ f := Nat.one_le_cast.mpr Fintype.card_pos
  have hbA : (D.b : ℝ) ≤ A := by
    dsimp only [A]
    push_cast
    calc
      (D.b : ℝ) ≤ (x : ℝ) * D.b := le_mul_of_one_le_left (Nat.cast_nonneg _) hx₁
      _ ≤ f * ((x : ℝ) * D.b) := le_mul_of_one_le_left (by positivity) hf
  have hL₀ : 0 ≤ L := by linarith
  have hsmall : 1 + 32 * L ≤ L ^ 3 / 2 := by
    nlinarith [sq_nonneg (L - 64), mul_nonneg hL₀ (sq_nonneg (L - 64))]
  calc
    _ ≤ A + 32 * A * L := add_le_add_left ((hpoly.trans hxb).trans hbA) _
    _ = A * (1 + 32 * L) := by ring
    _ ≤ A * (L ^ 3 / 2) := mul_le_mul_of_nonneg_left hsmall (by positivity)
    _ = _ := by ring

/-- Bound the squared norm of the restricted value of a finite theta-lift combination.
Use the class representatives `classes`, coefficient function `c` (after conjugation if
applicable), and kernel-sum evaluations `u`. Only the restriction estimate at the resulting
vector is needed. The quantity `saving` is the part of the restriction exponent paid for
by the level prime; `reference` is the main exponent after subtracting that saving.
Neither is required to be nonnegative. -/
theorem norm_sq_restricted_kernel_chain_le (D : AdmissibleData P vacuumBound x)
    {η Y : Type*} {X V : ℕ → Type*} [∀ j, SeminormedAddCommGroup (V j)]
    [NormedSpace ℂ (V (2 ^ D.e))] [SeminormedAddCommGroup Y]
    (classes : ∀ j, Finset (X j)) (s : Finset η) (c : η → ℂ)
    (u : η → ∀ j, X j → V j) (K : η → ∀ j, X (j + 1) → X j → V j → V (j + 1))
    (q : X (2 ^ D.e)) (y : Y) (row : ℕ → ℝ) {B saving reference : ℝ}
    (hstep : ∀ t ∈ s, ∀ j < 2 ^ D.e, ∀ q,
      u t (j + 1) q = ∑ p ∈ classes j, K t j q p (u t j p))
    (hinit : ∀ t ∈ s, ∀ p, ‖u t 0 p‖ ^ 2 ≤ exp B)
    (hclasses : ∀ j < 2 ^ D.e, ((classes j).card : ℝ) ≤ exp ((x : ℝ) ^ 30))
    (hcoeff : ∑ t ∈ s, ‖c t‖ ≤ exp ((x : ℝ) ^ 60))
    (hK : ∀ t ∈ s, ∀ j < 2 ^ D.e, ∀ q p, p ∈ classes j →
      ‖K t j q p (u t j p)‖ ≤ exp ((x : ℝ) ^ 50 + row j / 2) * ‖u t j p‖)
    (hrestrict : ‖y‖ ^ 2 ≤ exp ((x : ℝ) ^ 70 + x ^ 56 - saving) *
      ‖∑ t ∈ s, c t • u t (2 ^ D.e) q‖ ^ 2)
    (hrows : let A : ℝ := Fintype.card (InfinitePlace (P.hostField (22 * D.e))) * (x * D.b : ℕ)
      (∑ j ∈ range (2 ^ D.e), row j) - saving ≤
        reference + A * log (D.b : ℝ) ^ 3 / 2 + 32 * A * log (D.b : ℝ)) :
    let A : ℝ := Fintype.card (InfinitePlace (P.hostField (22 * D.e))) * (x * D.b : ℕ)
    ‖y‖ ^ 2 ≤ exp (B + reference + A * log (D.b : ℝ) ^ 3) := by
  let m := (2 : ℕ) ^ D.e
  let v := ∑ t ∈ s, c t • u t m q
  let R := ∑ j ∈ range m, row j
  let E : ℝ := x ^ 60 + m * (x ^ 30 + x ^ 50)
  have hinput t (ht : t ∈ s) p : ‖u t 0 p‖ ≤ exp (B / 2) := by
    have hsq : exp (B / 2) ^ 2 = exp B := by rw [← exp_natCast_mul]; congr 1; push_cast; ring
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) (hsq ▸ hinit t ht p)
  have hprod : (∏ j ∈ range m, ((classes j).card : ℝ) * exp (x ^ 50 + row j / 2)) ≤
      exp ((m : ℝ) * (x ^ 30 + x ^ 50) + R / 2) := calc
    _ ≤ ∏ j ∈ range m, exp (x ^ 30 + (x ^ 50 + row j / 2)) := by
      refine Finset.prod_le_prod₀ (fun j _ ↦ by positivity) fun j hj ↦ ?_
      rw [exp_add ((x : ℝ) ^ 30)]
      exact mul_le_mul_of_nonneg_right (hclasses j (mem_range.mp hj)) (exp_pos _).le
    _ = _ := by
      rw [← exp_sum]
      congr 1
      simp only [← add_assoc, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, sum_div, R]
      ring
  have hv : ‖v‖ ≤ exp (B / 2 + E + R / 2) := calc
    _ ≤ (∑ t ∈ s, ‖c t‖) * (exp (B / 2) *
        ∏ j ∈ range m, ((classes j).card : ℝ) * exp (x ^ 50 + row j / 2)) :=
      norm_sum_smul_le_mul_prod_of_kernel_steps classes s c u K (fun _ _ ↦ by positivity)
        hinput hstep hK q
    _ ≤ exp (x ^ 60) * (exp (B / 2) * exp ((m : ℝ) * (x ^ 30 + x ^ 50) + R / 2)) := by
      gcongr
    _ = _ := by rw [← exp_add, ← exp_add]; congr 1; dsimp only [E]; ring
  calc
    _ ≤ exp ((x : ℝ) ^ 70 + x ^ 56 - saving) * ‖v‖ ^ 2 := hrestrict
    _ ≤ exp ((x : ℝ) ^ 70 + x ^ 56 - saving) * exp (B / 2 + E + R / 2) ^ 2 := by gcongr
    _ = exp (B + (R - saving) + ((x : ℝ) ^ 70 + x ^ 56 + 2 * E)) := by
      rw [← exp_natCast_mul, ← exp_add]
      congr 1
      push_cast
      ring
    _ ≤ _ := exp_le_exp.mpr (by linarith only [hrows, D.archimedeanOverheads_le])

end TauCeti.OneSidedBound.AdmissibleData
