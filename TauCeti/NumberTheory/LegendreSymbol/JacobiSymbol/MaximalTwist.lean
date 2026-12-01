/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.ClippedSum
import TauCeti.MeasureTheory.Integral.IntervalIntegral.MaximalMeanSquare
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.WeightedMeanSquare

/-!
# Maximal bounds for clipped quadratic twists of Mangoldt sums

A small Jacobi-symbol correlation away from one exceptional short modulus controls the
number of twists whose clipped Mangoldt sum exceeds `y^(1/2 + τ) / 2` anywhere in a power
window. The slope uses the same mean square, with coefficients at or below the evaluation point
set to zero. This lets one discard the bad moduli for a whole finite family of coefficients
in the selection of auxiliary primes.

The clipped weights and their use in twist selection come from Levent Alpöge's [formalization
of Dirichlet GRH](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Finset Filter Real MeasureTheory
open scoped ArithmeticFunction.vonMangoldt Topology

namespace TauCeti

private theorem card_exists_rpow_lt_norm_clippedSum_le_of_mean_square
    {P S : Finset ℕ} {Y X τ C : ℝ} (hY : 0 < Y) (hτ : 0 < τ) (hC : 0 ≤ C)
    (hmean : ∀ y ∈ Set.Icc Y X, ∀ κ : ℕ → ℂ, (∀ n ∈ S, ‖κ n‖ ≤ 1) →
      ∑ q ∈ P, ‖clippedSum S (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) y‖ ^ 2 ≤
        P.card * (C * (y * log y))) {κ : ℕ → ℂ} (hκ : ∀ n ∈ S, ‖κ n‖ ≤ 1) :
    letI := Classical.propDecidable
    ((P.filter fun q ↦ ∃ y ∈ Set.Icc Y X, y ^ (1 / 2 + τ : ℝ) / 2 <
      ‖clippedSum S (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) y‖).card : ℝ) ≤
        8 * (1 / τ + (1 / τ) / (τ / 2) ^ 2) * C * Y ^ (-τ) * P.card := by
  by_cases hXY : ¬ Y ≤ X
  · simp only [Set.Icc_eq_empty hXY, Set.notMem_empty, false_and, exists_false,
      filter_false, card_empty, Nat.cast_zero]
    positivity
  have hYX : Y ≤ X := not_not.mp hXY
  let c (q n : ℕ) : ℂ := (Λ n : ℂ) * κ n * jacobiSym n q
  refine card_exists_norm_gt_rpow_of_mean_square P hY hτ hC
    (f := fun q ↦ clippedSum S (c q)) (g := fun q ↦ clippedSlope S (c q))
    (fun q _ ↦ (intervalIntegrable_clippedSlope S (c q) Y X).1)
    (fun q _ y _ ↦ (eq_add_of_sub_eq (clippedSum_sub_eq_integral S (c q) Y y)).trans (add_comm ..))
    ?_ ?_
  · simpa only [c, mul_left_comm (P.card : ℝ) C, ← mul_assoc] using
      hmean Y ⟨le_rfl, hYX⟩ κ hκ
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hv₀ := hY.trans hv.1
  have h := sum_norm_clippedSlope_vonMangoldt_jacobiSym_sq_le hv₀.ne'
    (hmean v ⟨hv.1.le, hv.2⟩) hκ
  convert h using 1
  field_simp

open scoped Classical in
/-- The number of moduli `q` for which the clipped sum `∑_{n≤N} min(1, y/n) Λ(n) κ(n) (n/q)`
exceeds `y^(1/2 + τ) / 2` somewhere on `[Y, Y^K]` is at most `C Y^(-τ) #P`, with `C` depending
only on the small-prime count exponent `a` and on `τ`. The input is orthogonality away from
one exceptional short modulus, not a bound for the sums or their slopes. -/
theorem exists_card_exists_rpow_lt_norm_clippedSum_vonMangoldt_jacobiSym_le
    {a τ : ℝ} (ha : a < 1 / 2) (hτ : 0 < τ) :
    ∃ C > (0 : ℝ), ∀ {m b N sStar : ℕ} {P : Finset ℕ} {Y K L : ℝ},
      8 ∣ m → Odd b → 4 ≤ Y → (N : ℝ) ≤ Y ^ L → 8 * L ^ 2 ≤ √Y →
      (∀ q ∈ P, q ≡ b [MOD m]) →
      (∀ q ∈ P, ∀ n ∈ Icc 1 N, IsPrimePow n → n.Coprime q) →
      (((Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∣ m)).card : ℝ) ≤ Y ^ a →
      (∀ s : ℕ, 1 < s → s ≤ N ^ 2 → Odd s → Squarefree s → s.Coprime m → s ≠ sStar →
        |∑ q ∈ P, (jacobiSym q s : ℝ)| ≤ Y ^ (-(K + 1)) * P.card) →
      ∀ κ : ℕ → ℂ, (∀ n ∈ Icc 1 N, ‖κ n‖ ≤ 1) →
      ((P.filter fun q ↦ ∃ y ∈ Set.Icc Y (Y ^ K), y ^ (1 / 2 + τ : ℝ) / 2 <
        ‖clippedSum (Icc 1 N) (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) y‖).card : ℝ) ≤
          C * Y ^ (-τ) * P.card := by
  obtain ⟨D, hD, hpoint⟩ := exists_sum_norm_sq_jacobiSym_vonMangoldt_le_of_window (a := max a 0)
    (max_lt ha (by norm_num))
  refine ⟨8 * (1 / τ + (1 / τ) / (τ / 2) ^ 2) * D, by positivity, ?_⟩
  intro m b N sStar P Y K L h8 hb hY hN hL hmod hcop hcount horth κ hκ
  refine card_exists_rpow_lt_norm_clippedSum_le_of_mean_square (by positivity) hτ hD.le ?_ hκ
  intro y hy k hk
  have hsmall := hcount.trans (rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ Y) (le_max_left a 0))
  have hsmall' := hsmall.trans (rpow_le_rpow (by positivity) hy.1 (le_max_right a 0))
  simpa only [clippedSum_def, Complex.real_smul, Complex.ofReal_mul, mul_assoc, mul_left_comm] using
    hpoint h8 hb hY hy.1 hy.2 hN hL hmod hcop hk hsmall' horth

open scoped Classical in
/-- For a bounded finite family of coefficients, one cutoff in `Y` makes the combined
exceptional proportion at most `η`. The cutoff is independent of the prime set, residue class,
and exceptional modulus. The cancellation hypothesis only concerns short Jacobi correlations;
primality and the lower bound on the primes ensure coprimality with the summation indices. -/
theorem eventually_card_exists_rpow_lt_norm_clippedSum_vonMangoldt_jacobiSym_le
    {a τ η : ℝ} (ha : a < 1 / 2) (hτ : 0 < τ) (hη : 0 < η) (L : ℝ) (R : ℕ) :
    ∀ᶠ Y : ℝ in atTop, ∀ {m b N sStar : ℕ} {P : Finset ℕ} {K : ℝ},
      8 ∣ m → Odd b → (N : ℝ) ≤ Y ^ L →
      (∀ q ∈ P, q.Prime ∧ N < q ∧ q ≡ b [MOD m]) →
      (((Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∣ m)).card : ℝ) ≤ Y ^ a →
      (∀ s : ℕ, 1 < s → s ≤ N ^ 2 → Odd s → Squarefree s → s.Coprime m → s ≠ sStar →
        |∑ q ∈ P, (jacobiSym q s : ℝ)| ≤ Y ^ (-(K + 1)) * P.card) →
      ∀ Ξ : Finset (ℕ → ℂ), Ξ.card ≤ R → (∀ κ ∈ Ξ, ∀ n ∈ Icc 1 N, ‖κ n‖ ≤ 1) →
      ((P.filter fun q ↦ ∃ κ ∈ Ξ, ∃ y ∈ Set.Icc Y (Y ^ K), y ^ (1 / 2 + τ : ℝ) / 2 <
        ‖clippedSum (Icc 1 N) (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) y‖).card : ℝ) ≤
          η * P.card := by
  obtain ⟨C, hC, hmax⟩ :=
    exists_card_exists_rpow_lt_norm_clippedSum_vonMangoldt_jacobiSym_le ha hτ
  have hdecay : Tendsto (fun Y : ℝ ↦ (R : ℝ) * C * Y ^ (-τ)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_neg_atTop hτ).const_mul ((R : ℝ) * C)
  filter_upwards [eventually_ge_atTop (4 : ℝ),
    tendsto_sqrt_atTop.eventually_ge_atTop (8 * L ^ 2), hdecay.eventually_le_const hη]
    with Y hY hL hsmall
  intro m b N sStar P K h8 hb hN hP hcount horth Ξ hR hκ
  have hcop (q) (hq : q ∈ P) (n) (hn : n ∈ Icc 1 N) (_ : IsPrimePow n) : n.Coprime q :=
    (Nat.coprime_of_lt_prime (by have := (mem_Icc.mp hn).1; omega)
      ((mem_Icc.mp hn).2.trans_lt (hP q hq).2.1) (hP q hq).1).symm
  let B (κ : ℕ → ℂ) := P.filter fun q ↦ ∃ y ∈ Set.Icc Y (Y ^ K), y ^ (1 / 2 + τ : ℝ) / 2 <
    ‖clippedSum (Icc 1 N) (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) y‖
  have hB (κ) (hκ' : κ ∈ Ξ) : ((B κ).card : ℝ) ≤ C * Y ^ (-τ) * P.card :=
    hmax h8 hb hY hN hL (fun q hq ↦ (hP q hq).2.2) hcop hcount horth κ (hκ κ hκ')
  have hset : (P.filter fun q ↦ ∃ κ ∈ Ξ, ∃ y ∈ Set.Icc Y (Y ^ K), y ^ (1 / 2 + τ : ℝ) / 2 <
      ‖clippedSum (Icc 1 N) (fun n ↦ (Λ n : ℂ) * κ n * jacobiSym n q) y‖) = Ξ.biUnion B := by
    ext q
    simp only [B, mem_filter, mem_biUnion]
    tauto
  rw [hset]
  calc
    _ ≤ ∑ κ ∈ Ξ, ((B κ).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ (Ξ.card : ℝ) * (C * Y ^ (-τ) * P.card) := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hB
    _ ≤ R * (C * Y ^ (-τ) * P.card) := by gcongr
    _ ≤ η * P.card := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg P.card)

end TauCeti
