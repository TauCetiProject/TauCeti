/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import TauCeti.NumberTheory.Chebyshev.SmoothedPrimePowers
import TauCeti.NumberTheory.LegendreSymbol.JacobiSymbol.MeanSquare

/-!
# Second moments of smoothed quadratic twists of Mangoldt sums

Orthogonality of Jacobi symbols across a set of moduli gives a second-moment bound for
truncated Mangoldt sums with weight `min(1, y/n)`. The proper prime powers need no
orthogonality: their total smoothed weight is `O(√y)`.

The quadratic twist method is due to L. Alpöge, in the
[Lean formalization of the Riemann hypothesis for Dirichlet L-functions](https://github.com/leanprover-community/riemann-hypothesis).
-/

public section

open Finset Real
open scoped ArithmeticFunction.vonMangoldt

namespace TauCeti

/-- The prime-only smoothed coefficients in the algebraic second-moment estimate have just one
nonzero term per prime-base fiber. -/
private lemma sum_prime_weight_fiber {N p : ℕ} (hp : p ∈ (Icc 1 N).filter Nat.Prime)
    (w : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p),
      (if n.Prime then w n else 0) = w p := by
  classical
  have ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
  rw [Finset.sum_eq_single p]
  · simp [hpP]
  · intro n hn hnp
    have hmin := (Finset.mem_filter.mp hn).2.2
    by_cases hnP : n.Prime
    · exact (hnp (hnP.minFac_eq.symm.trans hmin)).elim
    · simp [hnP]
  · exact fun h ↦ (h (Finset.mem_filter.mpr ⟨hpI, hpP.isPrimePow, hpP.minFac_eq⟩)).elim

/-- The prime weights with trivial odd-exponent part are precisely the primes dividing the
progression modulus. -/
private lemma sum_prime_weight_exceptional {m N : ℕ} (w : ℕ → ℝ) :
    ∑ n ∈ (Icc 1 N).filter
        (fun n ↦ IsPrimePow n ∧ (Even (n.factorization n.minFac) ∨ n.minFac ∣ m)),
      (if n.Prime then w n else 0) =
      ∑ n ∈ (Icc 1 N).filter (fun n ↦ n.Prime ∧ n ∣ m), w n := by
  simp only [Finset.sum_filter (s := Icc 1 N)]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases h : n.Prime
  · simp [h, h.isPrimePow]
  · simp [h]

/-- The prime part of the smoothed twist bound: each exceptional prime contributes at most
`log y + 1`; the ordinary diagonal is controlled by the squared logarithmic weight. -/
private lemma prime_smoothed_mean_square {P : Finset ℕ} {m a N sStar : ℕ}
    {y η : ℝ} {κ : ℕ → ℂ} (hy : 1 ≤ y)
    (h8 : 8 ∣ m) (ha : Odd a) (hP_mod : ∀ q ∈ P, q ≡ a [MOD m])
    (hP_cop : ∀ q ∈ P, ∀ n ∈ Icc 1 N, n.Coprime q)
    (hκ : ∀ n ∈ Icc 1 N, ‖κ n‖ ≤ 1) (hη : 0 ≤ η)
    (hchar : ∀ s : ℕ, 1 < s → s ≤ N ^ 2 → Odd s → Squarefree s → s.Coprime m → s ≠ sStar →
      |∑ q ∈ P, (jacobiSym q s : ℝ)| ≤ η * P.card) :
    let S := (Icc 1 N).filter Nat.Prime
    let w := fun n : ℕ ↦ log n * min 1 (y / n)
    let B := log y + 1
    let R := (((Icc 1 N).filter fun n ↦ n.Prime ∧ n ∣ m).card : ℝ) * B
    ∑ q ∈ P, ‖∑ n ∈ S, (w n : ℂ) * κ n * (jacobiSym n q : ℂ)‖ ^ 2 ≤
      P.card * ((∑ n ∈ S, w n ^ 2) + R ^ 2 + 2 * B ^ 2 + 2 * B * R +
        η * (y * (log N + (log 4 + 4))) ^ 2) := by
  classical
  dsimp only
  let w := fun n : ℕ ↦ log n * min 1 (y / n)
  let c := fun n : ℕ ↦ if n.Prime then w n else 0
  have hc (n : ℕ) : 0 ≤ c n := by dsimp [c]; split_ifs <;> positivity
  have hB : 0 ≤ log y + 1 := by linarith [log_nonneg hy]
  have hgroup p hp := sum_prime_weight_fiber (N := N) (p := p) hp w
  have hmean := sum_norm_sq_jacobiSym_le (c := c) (sStar := sStar) (B := log y + 1)
    h8 ha hP_mod (fun q hq n hn _ ↦ hP_cop q hq n hn) (fun n _ ↦ hc n)
    (fun n _ hn ↦ by by_cases h : n.Prime <;> simp_all [c, Nat.Prime.isPrimePow]) hκ hη hchar
    (fun p hp ↦ (hgroup p hp).trans_le (Chebyshev.log_mul_min_div_le hy))
  have hsum (q : ℕ) : ∑ n ∈ Icc 1 N, (c n : ℂ) * κ n * (jacobiSym n q : ℂ) =
      ∑ n ∈ (Icc 1 N).filter Nat.Prime, (w n : ℂ) * κ n * (jacobiSym n q : ℂ) := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun n _ ↦ by by_cases h : n.Prime <;> simp [c, h]
  simp_rw [hsum] at hmean
  refine hmean.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hdiag : (∑ p ∈ (Icc 1 N).filter Nat.Prime,
      (∑ n ∈ (Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ n.minFac = p), c n) ^ 2) =
      ∑ p ∈ (Icc 1 N).filter Nat.Prime, w p ^ 2 :=
    Finset.sum_congr rfl fun p hp ↦ congrArg (· ^ 2) (hgroup p hp)
  rw [hdiag]
  have hR := sum_prime_weight_exceptional (m := m) (N := N) w
  simp_rw [c, hR]
  have hR' : ∑ n ∈ (Icc 1 N).filter (fun n ↦ n.Prime ∧ n ∣ m), w n ≤
      (((Icc 1 N).filter fun n ↦ n.Prime ∧ n ∣ m).card : ℝ) * (log y + 1) := by
    simpa [w, mul_add] using Finset.sum_le_sum (g := fun _ ↦ log y + 1)
      (fun n (_ : n ∈ (Icc 1 N).filter fun n ↦ n.Prime ∧ n ∣ m) ↦
        Chebyshev.log_mul_min_div_le (p := n) hy)
  have hmass : ∑ n ∈ Icc 1 N, c n ≤ y * (log N + (log 4 + 4)) := by
    refine (Finset.sum_le_sum (g := fun n ↦ Λ n * min 1 (y / n)) fun n _ ↦ ?_).trans
      (Chebyshev.sum_vonMangoldt_mul_min_div_le N (zero_le_one.trans hy))
    by_cases hn : n.Prime
    · simp [c, hn, w, ArithmeticFunction.vonMangoldt_apply_prime hn]
    · simp only [c, ite_eq_right hn]
      positivity
  gcongr

/-- Splitting a smoothed twist into primes and proper prime powers bounds its squared norm by
the prime squared norm and the squared bound for the proper-power mass. -/
private lemma norm_sq_jacobi_smoothed_le {S : Finset ℕ} {q : ℕ} {y M : ℝ} {κ : ℕ → ℂ}
    (hy : 0 ≤ y) (hκ : ∀ n ∈ S, ‖κ n‖ ≤ 1)
    (hM : ∑ n ∈ S.filter (fun n ↦ ¬n.Prime), Λ n * min 1 (y / n) ≤ M) :
    ‖∑ n ∈ S, ((Λ n * min 1 (y / n) : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ)‖ ^ 2 ≤
      2 * ‖∑ n ∈ S.filter Nat.Prime,
        ((log n * min 1 (y / n) : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ)‖ ^ 2 + 2 * M ^ 2 := by
  let f := fun n : ℕ ↦ ((Λ n * min 1 (y / n) : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ)
  have hs := Finset.sum_filter_add_sum_filter_not S Nat.Prime f
  have hp : ∑ n ∈ S.filter Nat.Prime, f n = ∑ n ∈ S.filter Nat.Prime,
      ((log n * min 1 (y / n) : ℝ) : ℂ) * κ n * (jacobiSym n q : ℂ) := by
    exact Finset.sum_congr rfl fun n hn ↦ by
      simp [f, ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hn).2]
  have ht : ‖∑ n ∈ S.filter (fun n ↦ ¬n.Prime), f n‖ ≤ M := by
    refine (norm_sum_le_of_le _ fun n hn ↦ ?_).trans hM
    have hκn := hκ n (Finset.mem_filter.mp hn).1
    have hj : ‖(jacobiSym n q : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy n q with h | h | h <;> simp [h]
    have hm : 0 ≤ min 1 (y / (n : ℝ)) := by positivity
    simp only [f, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (ArithmeticFunction.vonMangoldt_nonneg (n := n)), abs_of_nonneg hm]
    calc
      _ ≤ (Λ n * min 1 (y / n)) * 1 * 1 := by gcongr
      _ = _ := by ring
  rw [← hs, ← hp]
  have hab := norm_add_le (∑ n ∈ S.filter Nat.Prime, f n)
    (∑ n ∈ S.filter (fun n ↦ ¬n.Prime), f n)
  nlinarith [sq_nonneg (‖∑ n ∈ S.filter Nat.Prime, f n‖ - M),
    pow_le_pow_left₀ (norm_nonneg _) (hab.trans (add_le_add_right ht _)) 2]

/-- A smoothed Mangoldt sum twisted by a Jacobi symbol has second moment controlled by the
prime diagonal, primes dividing the progression modulus, and the supplied orthogonality error.
Only one short squarefree modulus may be excluded from the orthogonality bound. -/
theorem exists_sum_norm_sq_jacobi_smooth_mangoldt_le :
    ∃ C > (0 : ℝ), ∀ {P : Finset ℕ} {m a N sStar : ℕ} {y η : ℝ} {κ : ℕ → ℂ},
      2 ≤ y → 8 ∣ m → Odd a → (∀ q ∈ P, q ≡ a [MOD m]) →
      (∀ q ∈ P, ∀ n ∈ Icc 1 N, n.Coprime q) → (∀ n ∈ Icc 1 N, ‖κ n‖ ≤ 1) → 0 ≤ η →
      (∀ s : ℕ, 1 < s → s ≤ N ^ 2 → Odd s → Squarefree s → s.Coprime m → s ≠ sStar →
        |∑ q ∈ P, (jacobiSym q s : ℝ)| ≤ η * P.card) →
      ∑ q ∈ P, ‖∑ n ∈ Icc 1 N, ((Λ n * min 1 (y / n) : ℝ) : ℂ) * κ n *
          (jacobiSym n q : ℂ)‖ ^ 2 ≤
        C * P.card * (y * log y +
          ((((Icc 1 N).filter fun n ↦ n.Prime ∧ n ∣ m).card : ℝ) * (log y + 1)) ^ 2 +
          η * (y * (log N + (log 4 + 4))) ^ 2) := by
  classical
  obtain ⟨A, -, hpow⟩ := Chebyshev.exists_sum_nonprime_vonMangoldt_mul_min_div_le
  obtain ⟨C, hC, hbudget⟩ := budget A
  refine ⟨C, hC, ?_⟩
  intro P m a N sStar y η κ hy h8 ha hm hcop hκ hη hchar
  let S := Icc 1 N
  let w := fun n : ℕ ↦ log n * min 1 (y / n)
  let B := log y + 1
  let R := ((S.filter fun n ↦ n.Prime ∧ n ∣ m).card : ℝ) * B
  let E := η * (y * (log N + (log 4 + 4))) ^ 2
  let D := ∑ n ∈ S.filter Nat.Prime, w n ^ 2
  have hy0 : 0 < y := by positivity
  have hlog : log 2 ≤ log y := log_le_log zero_lt_two hy
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hmean := prime_smoothed_mean_square (sStar := sStar) (one_le_two.trans hy)
    h8 ha hm hcop hκ hη hchar
  have hsplit : ∑ q ∈ P, ‖∑ n ∈ S, ((Λ n * min 1 (y / n) : ℝ) : ℂ) * κ n *
        (jacobiSym n q : ℂ)‖ ^ 2 ≤
      2 * (P.card * (D + R ^ 2 + 2 * B ^ 2 + 2 * B * R + E)) +
        2 * (P.card * (A * √y) ^ 2) := by
    calc
      _ ≤ 2 * (∑ q ∈ P, ‖∑ n ∈ S.filter Nat.Prime, (w n : ℂ) * κ n *
            (jacobiSym n q : ℂ)‖ ^ 2) + 2 * (P.card * (A * √y) ^ 2) := by
        have he : 2 * (P.card * (A * √y) ^ 2) = ∑ _ ∈ P, 2 * (A * √y) ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        rw [Finset.mul_sum, he, ← Finset.sum_add_distrib]
        exact Finset.sum_le_sum fun q _ ↦
          norm_sq_jacobi_smoothed_le (q := q) hy0.le hκ (hpow S hy0)
      _ ≤ _ := by gcongr
  have h1 : 1 ≤ log y / log 2 := (le_div_iff₀ hlog2).2 (by simpa using hlog)
  have hd : D ≤ log 4 * (4 + 6 / log 2) * (y * log y) := by
    refine (Chebyshev.sum_prime_sq_log_mul_min_div_le (one_le_two.trans hy)
      (fun _ hn ↦ (Finset.mem_filter.mp hn).2)).trans ?_
    calc
      _ ≤ log 4 * y * (4 * log y + 6 * (log y / log 2)) := by gcongr; linarith
      _ = _ := by ring
  refine hsplit.trans ?_
  have h := mul_le_mul_of_nonneg_left (hbudget (R := R) hy (by positivity : 0 ≤ E) hd)
    (Nat.cast_nonneg (α := ℝ) P.card)
  linear_combination h
where
  /-- The exceptional-base cross term is absorbed by the squares of its two factors. -/
  budget (A : ℝ) : ∃ C > (0 : ℝ), ∀ {y R E D : ℝ}, 2 ≤ y → 0 ≤ E →
      D ≤ log 4 * (4 + 6 / log 2) * (y * log y) →
      2 * (D + R ^ 2 + 2 * (log y + 1) ^ 2 + 2 * (log y + 1) * R + E + (A * √y) ^ 2) ≤
        C * (y * log y + R ^ 2 + E) := by
    let c : ℝ := 1 + 2 * (log 4 * (4 + 6 / log 2) + 3 * (1 + 1 / log 2) ^ 2 + A ^ 2 / log 2)
    refine ⟨c + 4, by dsimp [c]; positivity, ?_⟩
    intro y R E D hy hE hd
    have hy0 : 0 < y := by positivity
    have hlog := log_le_log zero_lt_two hy
    have hl : 0 < log 2 := log_pos one_lt_two
    have h1 : 1 ≤ log y / log 2 := (le_div_iff₀ hl).2 (by simpa using hlog)
    have hb : (log y + 1) ^ 2 ≤ (1 + 1 / log 2) ^ 2 * (y * log y) := by
      have h2 : log y ≤ y := (log_le_sub_one_of_pos hy0).trans (by linarith)
      calc
        _ ≤ ((1 + 1 / log 2) * log y) ^ 2 := by
          apply pow_le_pow_left₀ (by linarith) _ 2
          calc
            log y + 1 ≤ log y + log y / log 2 := add_le_add_right h1 _
            _ = _ := by ring
        _ = (1 + 1 / log 2) ^ 2 * (log y * log y) := by ring
        _ ≤ _ := by gcongr; linarith
    have hsqrt : (A * √y) ^ 2 ≤ A ^ 2 / log 2 * (y * log y) := by
      rw [mul_pow, sq_sqrt hy0.le]
      calc
        _ ≤ A ^ 2 * y * (log y / log 2) := le_mul_of_one_le_right (by positivity) h1
        _ = _ := by ring
    have hc : 0 ≤ c := by dsimp [c]; positivity
    calc
      _ ≤ c * (y * log y) + 4 * R ^ 2 + 2 * E := by
        dsimp only [c]
        nlinarith [sq_nonneg (log y + 1 - R), mul_nonneg hy0.le (hl.le.trans hlog)]
      _ ≤ _ := by
        nlinarith [mul_nonneg hc (sq_nonneg R), mul_nonneg hc hE,
          mul_nonneg hy0.le (hl.le.trans hlog)]

end TauCeti
