/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.MeanSquare
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Algebra.Order.BigOperators.Sum.Union
import TauCeti.NumberTheory.Chebyshev.ClippedWeights
import TauCeti.Data.Nat.Prime.Finset

/-!
# Mean squares of truncated quadratic prime sums

For sums with weights `Λ(n) min(1, y/n)`, the pairs of powers of the same prime and the
exceptional pairs in the Jacobi-symbol second moment contribute `O(y log y)` per modulus,
provided the number of small prime divisors of the common residue modulus is at most `y ^ a`
for some `a < 1/2`. The off-diagonal loss is tracked separately in terms of the available
Jacobi-symbol cancellation.

Both theorems are unconditional inequalities: as in `TauCeti.sum_norm_sq_jacobiSym_le`, which
they specialise to the weights `Λ(n) min(1, y/n)`, the cancellation of `∑ q ∈ P, J(q | s)` over
the short moduli `s` is a parameter `η` of the statement, and the bound holds for every finite
set `P` and every `η` that bounds it. They do not assert that the primes of a residue class
have this cancellation. Combined with a proof that the primes `q ≡ a₀ (mod m₀)` in `(√U, U]` do
(with one exceptional modulus, `η = Y ^ (-(K + 1))`), the window form gives the mean-square bound
over those primes.

The application of the algebraic mean-square inequality follows the quadratic-twist argument
of L. Alpöge's formal proof of the Dirichlet Riemann hypothesis,
<https://github.com/leanprover-community/riemann-hypothesis>.
-/

public section

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- The mass of clipped von Mangoldt weights up to `N` on prime powers with an even exponent and
on powers of the primes dividing `m` is at most `D √y + 7 k log y`, where `k` is the number of
primes in `[1, N]` dividing `m`. -/
private theorem exceptional_vonMangoldt_mass_le {D : ℝ}
    (hD : ∀ (S : Finset ℕ) (y : ℝ), 0 < y → (∀ n ∈ S, ¬n.Prime) →
      ∑ n ∈ S, Λ n * min 1 (y / n) ≤ D * √y)
    (N m : ℕ) {y : ℝ} (hy : 4 ≤ y) :
    ∑ n ∈ (Icc 1 N).filter
        (fun n ↦ IsPrimePow n ∧ (Even (n.factorization n.minFac) ∨ n.minFac ∣ m)),
        Λ n * min 1 (y / n) ≤
      D * √y + ((Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∣ m)).card * (7 * log y) := by
  classical
  let w (n : ℕ) := Λ n * min 1 (y / n)
  let S := (Icc 1 N).filter IsPrimePow
  let P := (Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∣ m)
  let E := S.filter (fun n ↦ Even (n.factorization n.minFac))
  let M := S.filter (fun n ↦ n.minFac ∣ m)
  have hw (n : ℕ) : 0 ≤ w n := Chebyshev.vonMangoldt_mul_min_div_nonneg (by positivity) n
  have he : ∑ n ∈ E, w n ≤ D * √y := hD E y (by positivity) fun n hn hp ↦ by
    have hh := (mem_filter.mp hn).2
    simp [hp.minFac_eq, hp.factorization_self] at hh
  have hm : ∑ n ∈ M, w n ≤ (P.card : ℝ) * (7 * log y) := by
    rw [← sum_fiberwise_of_maps_to (t := P) (g := Nat.minFac) (fun n hn ↦ by
      obtain ⟨hnS, hnd⟩ := mem_filter.mp hn
      obtain ⟨hnI, hpp⟩ := mem_filter.mp hnS
      obtain ⟨hI, hprime⟩ := mem_filter.mp
        (Nat.minFac_mem_filter_prime_Icc hpp.one_lt (mem_Icc.mp hnI).2)
      exact mem_filter.mpr ⟨hI, hprime, hnd⟩) w]
    calc
      _ ≤ ∑ _p ∈ P, 7 * log y := sum_le_sum fun p hp ↦
        Chebyshev.sum_vonMangoldt_mul_min_div_le_of_minFac_eq (mem_filter.mp hp).2.1 hy
          fun n hn ↦ ⟨(mem_filter.mp hn).2, (mem_filter.mp (mem_filter.mp hn).1).1
            |> mem_filter.mp |>.2⟩
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hcarrier : (Icc 1 N).filter
      (fun n ↦ IsPrimePow n ∧ (Even (n.factorization n.minFac) ∨ n.minFac ∣ m)) = E ∪ M := by
    ext n
    simp only [E, M, S, mem_filter, mem_union]
    tauto
  rw [hcarrier]
  exact (sum_union_le fun n _ ↦ hw n).trans (add_le_add he hm)

private theorem exceptional_vonMangoldt_mass_sq_le {y a D R : ℝ} (hy : 4 ≤ y) (ha : a < 1 / 2)
    (hR₀ : 0 ≤ R) (hR : R ≤ D * √y + y ^ a * (7 * log y)) :
    R ^ 2 ≤ (2 * D ^ 2 / log 4 + 98 / (1 - 2 * a)) * (y * log y) := by
  have hy₀ : 0 < y := by positivity
  have hlog₄ : 0 < log 4 := log_pos (by norm_num)
  have hlog := log_le_log (by norm_num : (0 : ℝ) < 4) hy
  have hlogy : 0 ≤ log y := hlog₄.le.trans hlog
  have hd : 0 < 1 - 2 * a := by linarith
  have hlogpow : y ^ (2 * a) * log y ≤ y / (1 - 2 * a) := by
    calc
      _ ≤ y ^ (2 * a) * (y ^ (1 - 2 * a) / (1 - 2 * a)) := by
        gcongr
        exact log_le_rpow_div hy₀.le hd
      _ = _ := by
        rw [← mul_div_assoc, ← rpow_add hy₀, add_sub_cancel, rpow_one]
  have hsq : (y ^ a * (7 * log y)) ^ 2 ≤ (49 / (1 - 2 * a)) * (y * log y) := by
    rw [mul_pow, ← rpow_natCast (y ^ a) 2, ← rpow_mul hy₀.le]
    norm_num only [Nat.cast_ofNat]
    rw [mul_comm a 2]
    have h := mul_le_mul_of_nonneg_right hlogpow (show 0 ≤ 49 * log y by positivity)
    linear_combination h
  have hsqrt : (D * √y) ^ 2 ≤ (D ^ 2 / log 4) * (y * log y) := by
    rw [mul_pow, sq_sqrt hy₀.le]
    have h4 : 1 ≤ log y / log 4 := (one_le_div hlog₄).mpr hlog
    have h := mul_le_mul_of_nonneg_left h4 (show 0 ≤ D ^ 2 * y by positivity)
    linear_combination h
  calc
    _ ≤ (D * √y + y ^ a * (7 * log y)) ^ 2 := pow_le_pow_left₀ hR₀ hR 2
    _ ≤ 2 * ((D * √y) ^ 2 + (y ^ a * (7 * log y)) ^ 2) := add_sq_le
    _ ≤ 2 * ((D ^ 2 / log 4) * (y * log y) + (49 / (1 - 2 * a)) * (y * log y)) := by
      gcongr
    _ = _ := by ring

/-- Weighted quadratic-twist mean square on a residue class, with one exceptional short
modulus allowed. The coefficient of `y log y` depends only on the prime-divisor count exponent
`a`. The second term records the cancellation loss explicitly, so this estimate does not
require any particular relation between the truncation `N` and the scale `y`. The hypothesis on
the character sums is the one of `TauCeti.sum_norm_sq_jacobiSym_le`; the estimate holds for every
`η ≥ 0` that bounds them. -/
theorem exists_sum_norm_sq_jacobiSym_vonMangoldt_le {a : ℝ} (ha : a < 1 / 2) :
    ∃ C > (0 : ℝ), ∀ {m b N sStar : ℕ} {P : Finset ℕ} {κ : ℕ → ℂ} {y η : ℝ},
      8 ∣ m → Odd b → 4 ≤ y → 0 ≤ η →
      (∀ q ∈ P, q ≡ b [MOD m]) →
      (∀ q ∈ P, ∀ n ∈ Icc 1 N, IsPrimePow n → n.Coprime q) →
      (∀ n ∈ Icc 1 N, ‖κ n‖ ≤ 1) →
      (((Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∣ m)).card : ℝ) ≤ y ^ a →
      (∀ s : ℕ, 1 < s → s ≤ N ^ 2 → Odd s → Squarefree s → s.Coprime m → s ≠ sStar →
        |∑ q ∈ P, (jacobiSym q s : ℝ)| ≤ η * P.card) →
      ∑ q ∈ P, ‖∑ n ∈ Icc 1 N, ((Λ n * min 1 (y / n) : ℝ) : ℂ) * κ n *
        (jacobiSym n q : ℂ)‖ ^ 2 ≤
        P.card * (C * (y * log y) + η * (2 * y * log N) ^ 2) := by
  obtain ⟨C₁, hC₁, hdiag⟩ := Chebyshev.exists_sum_sq_vonMangoldt_mul_min_div_fiber_le
  obtain ⟨D, -, hhigh⟩ := Chebyshev.exists_sum_vonMangoldt_mul_min_div_nonprime_le
  let C₂ := 2 * D ^ 2 / log 4 + 98 / (1 - 2 * a)
  have hC₂ : 0 < C₂ := by
    dsimp [C₂]
    exact add_pos_of_nonneg_of_pos (div_nonneg (by positivity) (log_nonneg (by norm_num)))
      (div_pos (by norm_num) (by linarith))
  refine ⟨C₁ + 2 * C₂ + 147, by positivity, ?_⟩
  intro m b N sStar P κ y η h8 hb hy hη hmod hcop hκ hcard hchar
  let w (n : ℕ) := Λ n * min 1 (y / n)
  have hw (n : ℕ) : 0 ≤ w n := Chebyshev.vonMangoldt_mul_min_div_nonneg (by positivity) n
  have hsupp (n : ℕ) (hn : w n ≠ 0) : IsPrimePow n :=
    ArithmeticFunction.vonMangoldt_ne_zero_iff.mp (left_ne_zero_of_mul hn)
  let R := ∑ n ∈ (Icc 1 N).filter
    (fun n ↦ IsPrimePow n ∧ (Even (n.factorization n.minFac) ∨ n.minFac ∣ m)), w n
  have hlogy : 0 ≤ log y := log_nonneg (by linarith)
  have hR : R ^ 2 ≤ C₂ * (y * log y) := by
    refine exceptional_vonMangoldt_mass_sq_le hy ha (sum_nonneg fun n _ ↦ hw n) ?_
    have h7 : 0 ≤ 7 * log y := mul_nonneg (by norm_num) hlogy
    exact (exceptional_vonMangoldt_mass_le hhigh N m hy).trans
      (add_le_add_right (mul_le_mul_of_nonneg_right hcard h7) _)
  have hsum := Chebyshev.sum_vonMangoldt_mul_min_div_le N (y := y) (by positivity)
  have hm := sum_norm_sq_jacobiSym_le (B := 7 * log y) (c := w) h8 hb hmod
    (fun q hq n hn hw₀ ↦ hcop q hq n hn (hsupp n hw₀)) (fun n _ ↦ hw n)
    (fun n _ ↦ hsupp n) hκ hη hchar fun p hp ↦
      Chebyshev.sum_vonMangoldt_mul_min_div_le_of_minFac_eq (mem_filter.mp hp).2 hy
        fun n hn ↦ ⟨(mem_filter.mp hn).2.2, (mem_filter.mp hn).2.1⟩
  refine hm.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hT := hdiag N y hy
  have hS := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sum_nonneg fun n _ ↦ hw n) hsum 2) hη
  have hlog := Real.log_le_sub_one_of_pos (show 0 < y by positivity)
  -- With `B = 7 log y`: `2BR ≤ B² + R²`, `R² ≤ C₂ y log y` and `B² ≤ 49 y log y`.
  have hBR := two_mul_le_add_sq (7 * log y) R
  have hB : (7 * log y) ^ 2 ≤ 49 * (y * log y) := by
    linear_combination 49 * mul_le_mul_of_nonneg_right (show log y ≤ y by linarith) hlogy
  linear_combination hT + hBR + 2 * hR + 3 * hB + hS

/-- The `O(y log y)` mean-square bound throughout `Y ≤ y ≤ Y ^ K`, when the orthogonality loss is
at most `Y ^ (-(K + 1))` and the truncation is at most `Y ^ L`. The condition
`8 L² ≤ √Y` absorbs the loss with an absolute constant. The cancellation over the short moduli is
a hypothesis on `P`; for the primes of a residue class it is the content of a separate estimate
for Jacobi symbols over primes in progressions, with one exceptional modulus `sStar`. -/
theorem exists_sum_norm_sq_jacobiSym_vonMangoldt_le_of_window {a : ℝ} (ha : a < 1 / 2) :
    ∃ C > (0 : ℝ), ∀ {m b N sStar : ℕ} {P : Finset ℕ} {κ : ℕ → ℂ} {Y y K L : ℝ},
      8 ∣ m → Odd b → 4 ≤ Y → Y ≤ y → y ≤ Y ^ K → (N : ℝ) ≤ Y ^ L → 8 * L ^ 2 ≤ √Y →
      (∀ q ∈ P, q ≡ b [MOD m]) →
      (∀ q ∈ P, ∀ n ∈ Icc 1 N, IsPrimePow n → n.Coprime q) →
      (∀ n ∈ Icc 1 N, ‖κ n‖ ≤ 1) →
      (((Icc 1 N).filter (fun p ↦ p.Prime ∧ p ∣ m)).card : ℝ) ≤ y ^ a →
      (∀ s : ℕ, 1 < s → s ≤ N ^ 2 → Odd s → Squarefree s → s.Coprime m → s ≠ sStar →
        |∑ q ∈ P, (jacobiSym q s : ℝ)| ≤ Y ^ (-(K + 1)) * P.card) →
      ∑ q ∈ P, ‖∑ n ∈ Icc 1 N, ((Λ n * min 1 (y / n) : ℝ) : ℂ) * κ n *
        (jacobiSym n q : ℂ)‖ ^ 2 ≤ P.card * (C * (y * log y)) := by
  obtain ⟨C, hC, hmain⟩ := exists_sum_norm_sq_jacobiSym_vonMangoldt_le ha
  refine ⟨C + 1, by positivity, ?_⟩
  intro m b N sStar P κ Y y K L h8 hb hY hYy hyK hN hL hmod hcop hκ hcard hchar
  have hY₀ : 0 < Y := by positivity
  have hy : 4 ≤ y := hY.trans hYy
  have hη : 0 ≤ Y ^ (-(K + 1)) := by positivity
  refine (hmain h8 hb hy hη hmod hcop hκ hcard hchar).trans
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have hlogN : (log N) ^ 2 ≤ L ^ 2 * (log Y) ^ 2 := by
    rcases eq_or_ne N 0 with rfl | hN₀
    · simpa using mul_nonneg (sq_nonneg L) (sq_nonneg (log Y))
    have hpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN₀
    have hle := log_le_log hpos hN
    rw [log_rpow hY₀] at hle
    rw [← mul_pow]
    exact pow_le_pow_left₀ (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hN₀)) hle 2
  have hηy : Y ^ (-(K + 1)) * y ≤ 1 / Y := by
    calc
      _ ≤ Y ^ (-(K + 1)) * Y ^ K := mul_le_mul_of_nonneg_left hyK hη
      _ = _ := by rw [← rpow_add hY₀, show -(K + 1) + K = -(1 : ℝ) by ring, rpow_neg_one, one_div]
  have hsingle : 4 * L ^ 2 * log Y ≤ Y := by
    have hlog := log_le_rpow_div hY₀.le (ε := 1 / 2) (by norm_num)
    rw [← sqrt_eq_rpow] at hlog
    have h₁ := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * L ^ 2 by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hL (sqrt_nonneg Y)
    nlinarith [sq_sqrt hY₀.le]
  have hpair : 4 * L ^ 2 * (log Y) ^ 2 ≤ Y * log y := by
    have hlogY : 0 ≤ log Y := log_nonneg (by linarith)
    have h₁ := mul_le_mul_of_nonneg_right hsingle hlogY
    have h₂ := mul_le_mul_of_nonneg_left (log_le_log hY₀ hYy) hY₀.le
    nlinarith
  have hloss : Y ^ (-(K + 1)) * (2 * y * log N) ^ 2 ≤ y * log y := by
    calc
      _ = y * ((Y ^ (-(K + 1)) * y) * (4 * (log N) ^ 2)) := by ring
      _ ≤ y * ((1 / Y) * (4 * (L ^ 2 * (log Y) ^ 2))) := by gcongr
      _ ≤ _ := by
        gcongr
        rw [one_div_mul_eq_div, div_le_iff₀ hY₀]
        linear_combination hpair
  linarith

end TauCeti
