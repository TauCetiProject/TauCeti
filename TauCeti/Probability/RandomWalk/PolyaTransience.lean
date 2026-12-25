/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Probability.RandomWalk.Lattice
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.Probability.RandomWalk.Return

/-!
# Pólya's transience theorem for simple random walks on `ℤ^d`

For `d ≥ 3`, the simple symmetric random walk `Sₙ = partialSum ξ n` on `ℤ^d` is transient: its
Green sum `∑ₙ P(Sₙ = 0)` is finite, it returns to the origin at a positive time with probability
strictly less than one, and almost surely it visits every lattice point only finitely many times.

In dimension three, elementary bounds on central binomial and trinomial coefficients yield
`P.real(S₂ₙ = 0) ≤ ((n + 1) √(2n + 1))⁻¹ ≤ (n + 1)^(-3/2)`, whose sum telescopes to at most `3`.
For any injective coordinate selection `f : Fin k → Fin d` (`k ≠ 0`), grouping paths by the times
at which they move along `range f` gives an exact binomial projection law whose sum over `n`
equals `(d / k) ∑ₙ Q(Tₙ = 0)` via the negative binomial series in `ℝ≥0∞`. Taking `k = 3` gives
`∑ₙ P(Sₙ = 0) ≤ d < ∞` for all `d ≥ 3`, hence return probability at most `1 - d⁻¹ < 1` and
almost surely finitely many visits to every lattice point.

## Main results

* `TauCeti.Probability.IsLatticeWalk.measureReal_partialSum_two_mul_eq_zero_le` and
  `TauCeti.Probability.IsLatticeWalk.measureReal_partialSum_two_mul_eq_zero_le_rpow`:
  in dimension three, `P.real(S₂ₙ = 0) ≤ ((n + 1) √(2n + 1))⁻¹ ≤ (n + 1)^(-3/2)`.
* `TauCeti.Probability.IsLatticeWalk.measure_forall_partialSum_comp_eq_zero` and
  `TauCeti.Probability.IsLatticeWalk.tsum_measure_forall_partialSum_comp_eq_zero`:
  exact binomial law and Green sum `(d / k) ∑ₙ Q(Tₙ = 0)` of a `k`-coordinate projection.
* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_le_div_mul`:
  Green-sum comparison `∑ₙ P(Sₙ = 0) ≤ (d / k) ∑ₙ Q(Tₙ = 0)` for `1 ≤ k ≤ d`.
* `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_le` and
  `TauCeti.Probability.IsLatticeWalk.tsum_measure_partialSum_eq_zero_lt_top`:
  `∑ₙ P(Sₙ = 0) ≤ d` and `∑ₙ P(Sₙ = 0) < ∞` for `d ≥ 3`.
* `TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_le` and
  `TauCeti.Probability.IsLatticeWalk.measure_exists_partialSum_eq_zero_lt_one`:
  Pólya's transience theorem `P(∃ n ≥ 1, Sₙ = 0) ≤ 1 - d⁻¹ < 1` for `d ≥ 3`.
* `TauCeti.Probability.IsLatticeWalk.ae_finite_setOf_partialSum_eq_zero` and
  `TauCeti.Probability.IsLatticeWalk.ae_forall_finite_setOf_partialSum_eq`:
  almost surely the walk visits the origin (and every lattice point) only finitely often.

## References

* R. Durrett, *Probability: Theory and Examples*, fifth edition, Cambridge University Press,
  2019, Section 5.4, Theorem 5.4.4, pp. 289–290.
* R. Lyons and Y. Peres, *Probability on Trees and Networks*, Cambridge University Press,
  2016, Section 2.5, Pólya's Theorem (second part), p. 41.
* G. Pólya, Über eine Aufgabe der Wahrscheinlichkeitsrechnung betreffend die Irrfahrt im
  Straßennetz, *Mathematische Annalen* 84 (1921), 149–160.
-/

public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Nat

namespace TauCeti.Probability

section CombinatorialBounds

/-- The number of length-`n` direction–sign sequences in `ℤ^d` whose steps sum to `0`. -/
private def closedPathCard (d n : ℕ) : ℕ :=
  #{w : Fin n → Fin d × ℤˣ | ∑ i, (Pi.single (w i).fst ((w i).snd : ℤ) : Fin d → ℤ) = 0}

/-- Squared elementary upper bound on the central binomial coefficient:
`C(2n, n)² (2n + 1) ≤ 16ⁿ`. -/
private theorem centralBinom_sq_mul_le_sixteen_pow (n : ℕ) :
    n.centralBinom ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => norm_num [Nat.centralBinom]
  | succ n ih =>
    refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < (n + 1) ^ 2)
    calc (n + 1) ^ 2 * ((n + 1).centralBinom ^ 2 * (2 * (n + 1) + 1))
        = ((n + 1) * (n + 1).centralBinom) ^ 2 * (2 * n + 3) := by ring
      _ = 4 * (2 * n + 1) * (2 * n + 3) * (n.centralBinom ^ 2 * (2 * n + 1)) := by
            rw [Nat.succ_mul_centralBinom_succ]; ring
      _ ≤ 16 * (n + 1) ^ 2 * 16 ^ n := Nat.mul_le_mul (by nlinarith) ih
      _ = (n + 1) ^ 2 * 16 ^ (n + 1) := by rw [pow_succ]; ring

/-- Elementary central-binomial upper bound `C(2n, n) / 4ⁿ ≤ (√(2n + 1))⁻¹`. -/
private theorem centralBinom_div_four_pow_le (n : ℕ) :
    (n.centralBinom : ℝ) / 4 ^ n ≤ (√(2 * n + 1 : ℝ))⁻¹ := by
  have hsq : (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ≤ (4 ^ n : ℝ) ^ 2 := by
    have h : ((n.centralBinom ^ 2 * (2 * n + 1) : ℕ) : ℝ) ≤ ((16 ^ n : ℕ) : ℝ) := by
      exact_mod_cast centralBinom_sq_mul_le_sixteen_pow n
    push_cast at h
    simpa [← pow_mul, show (4 : ℝ) ^ (n * 2) = 16 ^ n by rw [mul_comm, pow_mul]; norm_num] using h
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity),
    ← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  exact hsq

/-- Discrete log-convexity of the factorial at `q` and `q + 1`:
`q! (q + 1)^k ≤ k! (q + 1)^q` for all `q, k : ℕ`. -/
private theorem factorial_mul_succ_pow_le (q k : ℕ) :
    q ! * (q + 1) ^ k ≤ k ! * (q + 1) ^ q := by
  have hup (a b : ℕ) : a ! * (a + 1) ^ b ≤ (a + b)! := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [pow_succ, ← mul_assoc, ← add_assoc, Nat.factorial_succ, mul_comm (a + b + 1)]
      exact Nat.mul_le_mul ih (by omega)
  have hdn (a b : ℕ) : (a + b)! ≤ a ! * (a + b) ^ b := by
    induction b with
    | zero => simp
    | succ b ih =>
      rw [← add_assoc, Nat.factorial_succ, pow_succ, mul_comm (a + b + 1)]
      calc (a + b)! * (a + b + 1) ≤ a ! * (a + b) ^ b * (a + b + 1) := Nat.mul_le_mul_right _ ih
        _ ≤ a ! * (a + b + 1) ^ b * (a + b + 1) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) b))
        _ = a ! * ((a + b + 1) ^ b * (a + b + 1)) := by ring
  rcases le_total q k with hqk | hkq
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hqk
    calc q ! * (q + 1) ^ (q + t) = q ! * (q + 1) ^ t * (q + 1) ^ q := by rw [pow_add]; ring
      _ ≤ (q + t)! * (q + 1) ^ q := Nat.mul_le_mul_right _ (hup q t)
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hkq
    calc (k + t)! * (k + t + 1) ^ k ≤ k ! * (k + t) ^ t * (k + t + 1) ^ k :=
          Nat.mul_le_mul_right _ (hdn k t)
      _ ≤ k ! * (k + t + 1) ^ t * (k + t + 1) ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) t))
      _ = k ! * (k + t + 1) ^ (k + t) := by rw [pow_add]; ring

/-- The product `∏ j, (m j)!` over `m : Fin d → ℕ` with `∑ j, m j = n` is minimized by the
balanced partition into `d` parts of sizes `⌊n/d⌋` and `⌊n/d⌋ + 1`. -/
private theorem balanced_factorial_le_prod_factorial {d n : ℕ} {m : Fin d → ℕ}
    (hm : ∑ j, m j = n) :
    (n / d)! ^ d * (n / d + 1) ^ (n % d) ≤ ∏ j, (m j)! := by
  set q := n / d
  set r := n % d
  have hprod : ∏ j : Fin d, (q ! * (q + 1) ^ m j) ≤ ∏ j : Fin d, ((m j)! * (q + 1) ^ q) :=
    Finset.prod_le_prod fun j _ ↦ factorial_mul_succ_pow_le q (m j)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, hm, ← pow_mul] at hprod
  have hdiv : q * d + r = n := by rw [mul_comm]; exact Nat.div_add_mod n d
  rw [← hdiv, pow_add, ← mul_assoc, mul_right_comm] at hprod
  exact Nat.le_of_mul_le_mul_right hprod (by positivity)

/-- Elementary central-trinomial bound at multiples of `3`: `(3q + 1) (3q)! ≤ (q!)³ 3^(3q)`. -/
private theorem three_mul_add_one_mul_factorial_le (q : ℕ) :
    (3 * q + 1) * (3 * q)! ≤ q ! ^ 3 * 3 ^ (3 * q) := by
  induction q with
  | zero => norm_num
  | succ q ih =>
    calc (3 * (q + 1) + 1) * (3 * (q + 1))!
        = 3 * (q + 1) * ((3 * q + 4) * (3 * q + 2)) * ((3 * q + 1) * (3 * q)!) := by
            rw [show 3 * (q + 1) = 3 * q + 3 by omega,
              Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
            ring
      _ ≤ 3 * (q + 1) * (9 * (q + 1) ^ 2) * (q ! ^ 3 * 3 ^ (3 * q)) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ (by nlinarith)) ih
      _ = (q + 1)! ^ 3 * 3 ^ (3 * (q + 1)) := by
          rw [Nat.factorial_succ, show 3 * (q + 1) = 3 * q + 3 by omega, pow_add]
          ring

/-- Extension of `three_mul_add_one_mul_factorial_le` to every `n : ℕ`. -/
private theorem succ_mul_factorial_le_three_pow (n : ℕ) :
    (n + 1) * n ! ≤ (n / 3)! ^ 3 * (n / 3 + 1) ^ (n % 3) * 3 ^ n := by
  set q := n / 3
  set r := n % 3
  have hn : 3 * q + r = n := Nat.div_add_mod n 3
  have : r < 3 := Nat.mod_lt n (by decide)
  have hq := three_mul_add_one_mul_factorial_le q
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr1 | hr2
  · rw [← hn, hr0]; simpa using hq
  · rw [← hn, hr1]
    calc (3 * q + 1 + 1) * (3 * q + 1)!
        = (3 * q + 2) * ((3 * q + 1) * (3 * q)!) := by rw [Nat.factorial_succ]
      _ ≤ (3 * q + 3) * (q ! ^ 3 * 3 ^ (3 * q)) := Nat.mul_le_mul (by omega) hq
      _ = q ! ^ 3 * (q + 1) ^ 1 * 3 ^ (3 * q + 1) := by rw [pow_succ]; ring
  · rw [← hn, hr2]
    calc (3 * q + 2 + 1) * (3 * q + 2)!
        = ((3 * q + 3) * (3 * q + 2)) * ((3 * q + 1) * (3 * q)!) := by
            rw [Nat.factorial_succ, Nat.factorial_succ]; ring
      _ ≤ 9 * (q + 1) ^ 2 * (q ! ^ 3 * 3 ^ (3 * q)) := Nat.mul_le_mul (by nlinarith) hq
      _ = q ! ^ 3 * (q + 1) ^ 2 * 3 ^ (3 * q + 2) := by rw [pow_add]; ring

/-- Every trinomial coefficient of degree `n` satisfies `(n + 1) * multinomial(m) ≤ 3ⁿ`. -/
private theorem succ_mul_multinomial_three_le (n : ℕ) {m : Fin 3 → ℕ} (hm : ∑ j, m j = n) :
    (n + 1) * Nat.multinomial univ m ≤ 3 ^ n := by
  set B := (n / 3)! ^ 3 * (n / 3 + 1) ^ (n % 3)
  refine Nat.le_of_mul_le_mul_left ?_ (by positivity : 0 < B)
  calc B * ((n + 1) * Nat.multinomial univ m)
      ≤ (∏ j, (m j)!) * ((n + 1) * Nat.multinomial univ m) :=
        Nat.mul_le_mul_right _ (balanced_factorial_le_prod_factorial hm)
    _ = (n + 1) * ((∏ j, (m j)!) * Nat.multinomial univ m) := by ring
    _ = (n + 1) * n ! := by rw [Nat.multinomial_spec, hm]
    _ ≤ B * 3 ^ n := succ_mul_factorial_le_three_pow n

/-- The sum of squared trinomial coefficients satisfies
`(n + 1) * ∑_{m₀+m₁+m₂=n} multinomial(m)² ≤ 9ⁿ`. -/
private theorem succ_mul_sum_multinomial_three_sq_le (n : ℕ) :
    (n + 1) * ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n, Nat.multinomial univ m ^ 2 ≤ 9 ^ n := by
  have hsum : ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n, Nat.multinomial univ m = 3 ^ n := by
    simpa using (Finset.sum_pow_eq_sum_piAntidiag (univ : Finset (Fin 3)) (fun _ ↦ (1 : ℕ)) n).symm
  calc (n + 1) * ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n, Nat.multinomial univ m ^ 2
      = ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n,
          ((n + 1) * Nat.multinomial univ m) * Nat.multinomial univ m := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun m _ ↦ by ring
    _ ≤ ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n, 3 ^ n * Nat.multinomial univ m :=
        Finset.sum_le_sum fun m hm ↦ Nat.mul_le_mul_right _
          (succ_mul_multinomial_three_le n (by simpa using (Finset.mem_piAntidiag.mp hm).left))
    _ = 3 ^ n * ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n, Nat.multinomial univ m :=
        (Finset.mul_sum ..).symm
    _ = 9 ^ n := by rw [hsum, ← mul_pow]; norm_num

/-- In dimension three, the normalized closed-path count at time `2n` is at most
`((n + 1) √(2n + 1))⁻¹`. -/
private theorem closedPathCard_three_div_le (n : ℕ) :
    (closedPathCard 3 (2 * n) : ℝ) / (2 * 3 : ℝ) ^ (2 * n) ≤
      ((n + 1 : ℝ) * √(2 * n + 1 : ℝ))⁻¹ := by
  have hcard : closedPathCard 3 (2 * n) =
      n.centralBinom * ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n, Nat.multinomial univ m ^ 2 :=
    card_filter_sum_single_eq_zero_two_mul_eq_centralBinom_mul_sum n
  set S : ℕ := ∑ m ∈ (univ : Finset (Fin 3)).piAntidiag n, Nat.multinomial univ m ^ 2
  have htri : (S : ℝ) / 9 ^ n ≤ (n + 1 : ℝ)⁻¹ := by
    have h : (((n + 1) * S : ℕ) : ℝ) ≤ ((9 ^ n : ℕ) : ℝ) := by
      exact_mod_cast succ_mul_sum_multinomial_three_sq_le n
    push_cast at h
    rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
    linarith
  have hden : (2 * 3 : ℝ) ^ (2 * n) = 4 ^ n * 9 ^ n := by rw [pow_mul, ← mul_pow]; norm_num
  rw [hcard, Nat.cast_mul, hden, mul_div_mul_comm, mul_inv, mul_comm ((n + 1 : ℝ)⁻¹)]
  exact mul_le_mul (centralBinom_div_four_pow_le n) htri (by positivity) (by positivity)

/-- Telescoping step bounding `((k + 2) √(2(k + 1) + 1))⁻¹` by `2 (1/√(k + 1) - 1/√(k + 2))`. -/
private theorem inv_mul_sqrt_le_two_mul_sub (k : ℕ) :
    ((k + 2 : ℝ) * √(2 * (k + 1) + 1 : ℝ))⁻¹ ≤
      2 * ((√(k + 1 : ℝ))⁻¹ - (√(k + 2 : ℝ))⁻¹) := by
  set a : ℝ := √(k + 1 : ℝ)
  set b : ℝ := √(k + 2 : ℝ)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
  have hsub : a⁻¹ - b⁻¹ = (a * b * (b + a))⁻¹ := by
    have hba : (b - a) * (b + a) = 1 := by
      have : b ^ 2 - a ^ 2 = 1 := by
        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
      linarith
    field_simp; linarith
  have hprod : a * b * (b + a) ≤ 2 * ((k + 2 : ℝ) * √(2 * (k + 1) + 1 : ℝ)) := by
    have hbs : b ≤ √(2 * (k + 1) + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith)
    calc a * b * (b + a) ≤ b * b * (b + b) := by gcongr
      _ = 2 * ((k + 2 : ℝ) * b) := by rw [Real.mul_self_sqrt (by positivity)]; ring
      _ ≤ 2 * ((k + 2 : ℝ) * √(2 * (k + 1) + 1 : ℝ)) := by gcongr
  rw [hsub]
  calc ((k + 2 : ℝ) * √(2 * (k + 1) + 1 : ℝ))⁻¹
      = 2 * (2 * ((k + 2 : ℝ) * √(2 * (k + 1) + 1 : ℝ)))⁻¹ := by field_simp
    _ ≤ 2 * (a * b * (b + a))⁻¹ := by gcongr

/-- Partial sums of positive-even closed-path weights in dimension three are at most `2`. -/
private theorem sum_range_closedPathCard_three_tail_le (M : ℕ) :
    ∑ k ∈ range M,
      (closedPathCard 3 (2 * (k + 1)) : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ (2 * (k + 1)) ≤ 2 := by
  have hterm (k : ℕ) : (closedPathCard 3 (2 * (k + 1)) : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ (2 * (k + 1)) ≤
      ENNReal.ofReal (2 * ((√(k + 1 : ℝ))⁻¹ - (√(k + 2 : ℝ))⁻¹)) := by
    have heq : (closedPathCard 3 (2 * (k + 1)) : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ (2 * (k + 1)) =
        ENNReal.ofReal ((closedPathCard 3 (2 * (k + 1)) : ℝ) / (2 * 3 : ℝ) ^ (2 * (k + 1))) := by
      simp (disch := positivity) only [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow, ENNReal.ofReal_mul, ENNReal.ofReal_ofNat]
    rw [heq]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := closedPathCard_three_div_le (k + 1)
    push_cast at h1
    exact h1.trans (by simpa [add_assoc, one_add_one_eq_two] using inv_mul_sqrt_le_two_mul_sub k)
  refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans ?_
  rw [← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by
    have := inv_anti₀ (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < k + 1))
      (Real.sqrt_le_sqrt (by linarith : (k + 1 : ℝ) ≤ k + 2))
    linarith, ← Finset.mul_sum]
  have htel : ∑ k ∈ range M, ((√(k + 1 : ℝ))⁻¹ - (√(k + 2 : ℝ))⁻¹) = 1 - (√(M + 1 : ℝ))⁻¹ := by
    simpa [add_assoc, one_add_one_eq_two] using
      Finset.sum_range_sub' (fun k : ℕ ↦ (√(k + 1 : ℝ))⁻¹) M
  rw [htel]
  have hle : 2 * (1 - (√(M + 1 : ℝ))⁻¹) ≤ 2 := by
    have : 0 ≤ (√(M + 1 : ℝ))⁻¹ := by positivity
    linarith
  simpa using ENNReal.ofReal_le_ofReal hle

/-- The three-dimensional closed-path Green sum is at most `3`. -/
private theorem tsum_closedPathCard_three_div_le :
    ∑' n : ℕ, (closedPathCard 3 n : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ n ≤ 3 := by
  rw [← tsum_even_add_odd (f := fun n : ℕ ↦ (closedPathCard 3 n : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ n)
    CompleteLattice.summable CompleteLattice.summable]
  have hodd : ∀ n : ℕ, (closedPathCard 3 (2 * n + 1) : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ (2 * n + 1) = 0 :=
    fun n ↦ by simp [closedPathCard, card_filter_sum_single_eq_zero_two_mul_add_one]
  simp only [hodd, tsum_zero, add_zero]
  refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
  rcases N with _ | M
  · simp
  rw [Finset.sum_range_succ',
    show (closedPathCard 3 (2 * 0) : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ (2 * 0) = 1 by simp [closedPathCard]]
  calc ∑ k ∈ range M, (closedPathCard 3 (2 * (k + 1)) : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ (2 * (k + 1)) + 1
      ≤ 2 + 1 := by gcongr; exact sum_range_closedPathCard_three_tail_le M
    _ = 3 := by norm_num

end CombinatorialBounds

section ProjectionComparison

/-- Evaluating a step vector `ε e_a` on `f j` for an injective `f : Fin k → Fin d` recovers the
`j`-th coordinate of `ε e_x` when `a = f x`. -/
private theorem single_comp_apply {k d : ℕ} {f : Fin k → Fin d} (hf : f.Injective)
    (a : Fin k) (z : ℤ) (j : Fin k) :
    (Pi.single (f a) z : Fin d → ℤ) (f j) = (Pi.single a z : Fin k → ℤ) j := by
  simp [Pi.single_apply, hf.eq_iff]

/-- Reassembling a `ℤ^d` step sequence from an active `ℤ^k` sequence on `A` and an inactive
sequence on `Aᶜ`. -/
private def reassembleSteps {k d n : ℕ} (f : Fin k → Fin d) (A : Finset (Fin n))
    (eA : Fin A.card ≃ {i : Fin n // i ∈ A})
    (v : Fin A.card → Fin k × ℤˣ)
    (u : {i : Fin n // i ∉ A} → {x : Fin d // x ∈ (univ.image f)ᶜ} × ℤˣ) :
    Fin n → Fin d × ℤˣ := fun i ↦
  if h : i ∈ A then
    let p := v (eA.symm ⟨i, h⟩)
    (f p.fst, p.snd)
  else
    let q := u ⟨i, h⟩
    (q.fst.val, q.snd)

/-- The active-time set of `reassembleSteps` is `A`. -/
private theorem filter_reassembleSteps {k d n : ℕ} (f : Fin k → Fin d) (A : Finset (Fin n))
    (eA : Fin A.card ≃ {i : Fin n // i ∈ A})
    (v : Fin A.card → Fin k × ℤˣ)
    (u : {i : Fin n // i ∉ A} → {x : Fin d // x ∈ (univ.image f)ᶜ} × ℤˣ) :
    univ.filter (fun i ↦ (reassembleSteps f A eA v u i).fst ∈ univ.image f) = A := by
  ext i
  simp only [mem_filter, mem_univ, true_and, reassembleSteps]
  split_ifs with hi
  · exact iff_of_true (mem_image_of_mem f (mem_univ _)) hi
  · exact iff_of_false (mem_compl.mp (u ⟨i, hi⟩).fst.property) hi

/-- The `f`-coordinates of the sum of `reassembleSteps` equal the sum of `v`. -/
private theorem sum_reassembleSteps_comp {k d n : ℕ} {f : Fin k → Fin d} (hf : f.Injective)
    (A : Finset (Fin n)) (eA : Fin A.card ≃ {i : Fin n // i ∈ A})
    (v : Fin A.card → Fin k × ℤˣ)
    (u : {i : Fin n // i ∉ A} → {x : Fin d // x ∈ (univ.image f)ᶜ} × ℤˣ) (j : Fin k) :
    (∑ i, (Pi.single (reassembleSteps f A eA v u i).fst
        ((reassembleSteps f A eA v u i).snd : ℤ) : Fin d → ℤ)) (f j) =
      (∑ t, (Pi.single (v t).fst ((v t).snd : ℤ) : Fin k → ℤ)) j := by
  rw [Finset.sum_apply, Finset.sum_apply, ← Finset.sum_subset (subset_univ A) fun i _ hi ↦ by
    simp only [reassembleSteps, dite_eq_right hi]
    have hne : (u ⟨i, hi⟩).fst.val ≠ f j := fun heq ↦
      mem_compl.mp (u ⟨i, hi⟩).fst.property (heq ▸ mem_image_of_mem f (mem_univ j))
    simp [hne.symm], ← Finset.sum_coe_sort A, ← Equiv.sum_comp eA]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [reassembleSteps, dite_eq_left (eA t).property, Subtype.coe_eta, Equiv.symm_apply_apply]
  exact single_comp_apply hf (v t).fst ((v t).snd : ℤ) j

/-- Splitting a `ℤ^d` step sequence with active-time set `A` into its active `ℤ^k` sequence and
its inactive sequence on `Aᶜ`. -/
private noncomputable def activeSplitEquiv {k d n : ℕ} {f : Fin k → Fin d} (hf : f.Injective)
    (A : Finset (Fin n)) (eA : Fin A.card ≃ {i : Fin n // i ∈ A}) :
    ((Fin A.card → Fin k × ℤˣ) ×
        ({i : Fin n // i ∉ A} → {x : Fin d // x ∈ (univ.image f)ᶜ} × ℤˣ)) ≃
      {w : Fin n → Fin d × ℤˣ // univ.filter (fun i ↦ (w i).fst ∈ univ.image f) = A} := by
  classical
  let eS : Fin k ≃ {x : Fin d // x ∈ univ.image f} :=
    Equiv.ofBijective (fun j ↦ ⟨f j, mem_image_of_mem f (mem_univ j)⟩)
      ⟨fun _ _ h ↦ hf (congrArg Subtype.val h), fun ⟨_, hx⟩ ↦ by
        obtain ⟨j, _, rfl⟩ := mem_image.mp hx; exact ⟨j, rfl⟩⟩
  refine
    { toFun := fun ⟨v, u⟩ ↦ ⟨reassembleSteps f A eA v u, filter_reassembleSteps f A eA v u⟩
      invFun := fun ⟨w, hact⟩ ↦
        have hmem (i : Fin n) : (w i).fst ∈ univ.image f ↔ i ∈ A := by
          simpa using Finset.ext_iff.mp hact i
        (fun t ↦ (eS.symm ⟨(w (eA t).val).fst, (hmem _).mpr (eA t).property⟩, (w (eA t).val).snd),
         fun i ↦ (⟨(w i.val).fst, mem_compl.mpr ((not_congr (hmem i.val)).mpr i.property)⟩,
           (w i.val).snd))
      left_inv := fun ⟨v, u⟩ ↦
        Prod.ext (funext fun t ↦ Prod.ext (by
          simp only [reassembleSteps, dite_eq_left (eA t).property, Subtype.coe_eta,
            Equiv.symm_apply_apply]
          exact eS.symm_apply_apply (v t).fst) (by simp [reassembleSteps]))
          (funext fun i ↦ Prod.ext
            (Subtype.ext (by simp [reassembleSteps, dite_eq_right i.property]))
            (by simp [reassembleSteps, dite_eq_right i.property]))
      right_inv := fun ⟨w, hact⟩ ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ A
        · have hmem : (w i).fst ∈ univ.image f := by simpa [hi] using Finset.ext_iff.mp hact i
          have hft : f (eS.symm ⟨(w i).fst, hmem⟩) = (w i).fst :=
            congrArg Subtype.val (eS.apply_symm_apply ⟨(w i).fst, hmem⟩)
          exact Prod.ext (by simp [reassembleSteps, dite_eq_left hi, hft])
            (by simp [reassembleSteps, dite_eq_left hi])
        · simp [reassembleSteps, dite_eq_right hi] }

/-- Fiber cardinality for a fixed active-time set `A ⊆ Fin n`. -/
private theorem card_filter_active_eq {k d n : ℕ} {f : Fin k → Fin d} (hf : f.Injective)
    (A : Finset (Fin n)) :
    #{w : Fin n → Fin d × ℤˣ |
        (∀ j : Fin k, (∑ i, (Pi.single (w i).fst ((w i).snd : ℤ) : Fin d → ℤ)) (f j) = 0) ∧
        univ.filter (fun i ↦ (w i).fst ∈ univ.image f) = A} =
      (2 * (d - k)) ^ (n - A.card) * closedPathCard k A.card := by
  classical
  let eA : Fin A.card ≃ {i : Fin n // i ∈ A} := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
  let Φ := activeSplitEquiv hf A eA
  let Ψ : ({v : Fin A.card → Fin k × ℤˣ //
        ∑ t, (Pi.single (v t).fst ((v t).snd : ℤ) : Fin k → ℤ) = 0} ×
        ({i : Fin n // i ∉ A} → {x : Fin d // x ∈ (univ.image f)ᶜ} × ℤˣ)) ≃
      {w : Fin n → Fin d × ℤˣ //
        (∀ j : Fin k, (∑ i, (Pi.single (w i).fst ((w i).snd : ℤ) : Fin d → ℤ)) (f j) = 0) ∧
        univ.filter (fun i ↦ (w i).fst ∈ univ.image f) = A} :=
    ((Equiv.prodSubtypeFstEquivSubtypeProd.symm.trans
      (Φ.subtypeEquiv
        (q := fun w ↦ ∀ j : Fin k,
          (∑ i, (Pi.single (w.val i).fst ((w.val i).snd : ℤ) : Fin d → ℤ)) (f j) = 0)
        fun ⟨v, u⟩ ↦ by
          simp only [Φ, activeSplitEquiv, Equiv.coe_fn_mk, funext_iff, Pi.zero_apply]
          exact forall_congr' fun j ↦ by rw [sum_reassembleSteps_comp hf A eA v u j])).trans
      { toFun := fun ⟨⟨w, hact⟩, hz⟩ ↦ ⟨w, hz, hact⟩
        invFun := fun ⟨w, hz, hact⟩ ↦ ⟨⟨w, hact⟩, hz⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
  have hsccard : (univ.image f)ᶜ.card = d - k := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ hf, card_univ,
      Fintype.card_fin]
  have hcard := Fintype.card_congr Ψ
  simp only [Fintype.card_subtype, Fintype.card_prod, Fintype.card_fun, Fintype.card_units_int]
    at hcard
  have hAc : #{i : Fin n | i ∉ A} = n - A.card := by
    rw [show univ.filter (fun i : Fin n ↦ i ∉ A) = Aᶜ by ext i; simp,
      Finset.card_compl, Fintype.card_fin]
  have hsc : #{x : Fin d | x ∈ (univ.image f)ᶜ} = d - k := by
    rw [show univ.filter (fun x : Fin d ↦ x ∈ (univ.image f)ᶜ) = (univ.image f)ᶜ by ext x; simp,
      hsccard]
  rw [← hcard, hAc, hsc]
  simp only [closedPathCard, mul_comm]

/-- Combinatorial projection formula: counting length-`n` paths in `ℤ^d` whose `k` coordinates
selected by an injective `f : Fin k → Fin d` sum to `0`. -/
private theorem card_filter_forall_comp_eq_zero {k d n : ℕ} {f : Fin k → Fin d} (hf : f.Injective) :
    #{w : Fin n → Fin d × ℤˣ |
        ∀ j : Fin k, (∑ i, (Pi.single (w i).fst ((w i).snd : ℤ) : Fin d → ℤ)) (f j) = 0} =
      ∑ r ∈ range (n + 1), n.choose r * (2 * (d - k)) ^ (n - r) * closedPathCard k r := by
  classical
  have hfib (A : Finset (Fin n)) :
      #{w ∈ univ.filter (fun w : Fin n → Fin d × ℤˣ ↦
          ∀ j : Fin k, (∑ i, (Pi.single (w i).fst ((w i).snd : ℤ) : Fin d → ℤ)) (f j) = 0) |
        univ.filter (fun i ↦ (w i).fst ∈ univ.image f) = A} =
        (2 * (d - k)) ^ (n - A.card) * closedPathCard k A.card := by
    rw [Finset.filter_filter]
    exact card_filter_active_eq hf A
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun w : Fin n → Fin d × ℤˣ ↦ univ.filter (fun i ↦ (w i).fst ∈ univ.image f))
    (t := (univ : Finset (Finset (Fin n)))) fun _ _ ↦ mem_univ _,
    Finset.sum_congr rfl fun A _ ↦ hfib A,
    ← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := range (n + 1)) fun A _ ↦
      mem_range.mpr (Nat.lt_succ_of_le (by simpa using A.card_le_univ))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_congr rfl fun A hA ↦ by rw [(mem_filter.mp hA).right], Finset.sum_const,
    smul_eq_mul, ← mul_assoc,
    show #{A : Finset (Fin n) | A.card = r} = n.choose r by
      rw [show univ.filter (fun A : Finset (Fin n) ↦ A.card = r) = powersetCard r univ by
        ext A; simp [mem_powersetCard], card_powersetCard, card_univ, Fintype.card_fin]]

/-- Hockey-stick identity `∑ a ≤ m, C(a + r, r) = C(m + r + 1, r + 1)`. -/
private theorem sum_range_add_choose (m r : ℕ) :
    ∑ a ∈ range (m + 1), (a + r).choose r = (m + r + 1).choose (r + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, show m + 1 + r + 1 = (m + r + 1) + 1 by omega,
      Nat.choose_succ_succ, add_comm]
    congr 2; omega

/-- Bijection `(Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ` sending `⟨m, a⟩` to `(a, m - a)`. -/
private def sigmaFinSuccEquivProd : (Σ m : ℕ, Fin (m + 1)) ≃ ℕ × ℕ where
  toFun p := (p.snd.val, p.fst - p.snd.val)
  invFun p := ⟨p.fst + p.snd, ⟨p.fst, Nat.lt_succ_of_le (Nat.le_add_right _ _)⟩⟩
  left_inv := fun ⟨m, ⟨a, ha⟩⟩ ↦ by
    have h1 : a + (m - a) = m := Nat.add_sub_of_le (Nat.lt_succ_iff.mp ha)
    exact Sigma.ext h1 ((Fin.heq_ext_iff (congrArg (· + 1) h1)).mpr rfl)
  right_inv := fun ⟨a, b⟩ ↦ by ext <;> simp

/-- Negative binomial series in `ℝ≥0∞`: `∑' m, C(m + r, r) q^m = (∑' m, q^m)^(r + 1)`. -/
private theorem tsum_choose_mul_pow_eq (q : ℝ≥0∞) (r : ℕ) :
    ∑' m : ℕ, ((m + r).choose r : ℝ≥0∞) * q ^ m = (∑' m : ℕ, q ^ m) ^ (r + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hprod : (∑' a : ℕ, ((a + r).choose r : ℝ≥0∞) * q ^ a) * (∑' b : ℕ, q ^ b) =
        ∑' p : ℕ × ℕ, ((p.fst + r).choose r : ℝ≥0∞) * q ^ p.fst * q ^ p.snd := by
      rw [← ENNReal.tsum_mul_right]
      simp_rw [← ENNReal.tsum_mul_left]
      exact (tsum_prod (f := fun a b ↦ ((a + r).choose r : ℝ≥0∞) * q ^ a * q ^ b)).symm
    rw [pow_succ, ← ih, hprod, ← sigmaFinSuccEquivProd.tsum_eq]
    simp only [sigmaFinSuccEquivProd, Equiv.coe_fn_mk]
    rw [tsum_sigma (f := fun m (a : Fin (m + 1)) ↦
      ((a.val + r).choose r : ℝ≥0∞) * q ^ a.val * q ^ (m - a.val))]
    refine tsum_congr fun m ↦ ?_
    rw [tsum_fintype,
      Fin.sum_univ_eq_sum_range (fun a ↦ ((a + r).choose r : ℝ≥0∞) * q ^ a * q ^ (m - a)) (m + 1)]
    symm
    calc ∑ a ∈ range (m + 1), ((a + r).choose r : ℝ≥0∞) * q ^ a * q ^ (m - a)
        = ∑ a ∈ range (m + 1), ((a + r).choose r : ℝ≥0∞) * q ^ m :=
            Finset.sum_congr rfl fun a ha ↦ by
              rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp ha))]
      _ = (∑ a ∈ range (m + 1), ((a + r).choose r : ℝ≥0∞)) * q ^ m := (Finset.sum_mul ..).symm
      _ = ((m + (r + 1)).choose (r + 1) : ℝ≥0∞) * q ^ m := by
          rw [← Nat.cast_sum, sum_range_add_choose, add_assoc]

/-- Termwise rewriting of the binomial projection summand in `ℝ≥0∞`. -/
private theorem projection_term_eq {k d n r : ℕ} (hk : k ≠ 0) (hkd : k ≤ d) (hr : r ≤ n) :
    ((n.choose r * (2 * (d - k)) ^ (n - r) * closedPathCard k r : ℕ) : ℝ≥0∞) /
        (2 * d : ℝ≥0∞) ^ n =
      (n.choose r : ℝ≥0∞) * ((k : ℝ≥0∞) / d) ^ r * (((d - k : ℕ) : ℝ≥0∞) / d) ^ (n - r) *
        ((closedPathCard k r : ℝ≥0∞) / (2 * k : ℝ≥0∞) ^ r) := by
  have : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk)
  have : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk) hkd)
  have hreal :
      ((n.choose r * (2 * (d - k)) ^ (n - r) * closedPathCard k r : ℕ) : ℝ) / (2 * d : ℝ) ^ n =
        (n.choose r : ℝ) * ((k : ℝ) / d) ^ r * (((d - k : ℕ) : ℝ) / d) ^ (n - r) *
          ((closedPathCard k r : ℝ) / (2 * k : ℝ) ^ r) := by
    rw [show (2 * (d : ℝ)) ^ n = (2 * d : ℝ) ^ (n - r) * (2 * d : ℝ) ^ r by
      rw [← pow_add, Nat.sub_add_cancel hr]]
    push_cast; simp only [div_pow]; field_simp; ring
  have hof := congrArg ENNReal.ofReal hreal
  simp (disch := positivity) only [ENNReal.ofReal_div_of_pos, ENNReal.ofReal_mul,
    ENNReal.ofReal_pow, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat] at hof
  exact hof

/-- Geometric series for the inactive-step probability `(d - k) / d` in `ℝ≥0∞`. -/
private theorem tsum_sub_div_pow_eq {k d : ℕ} (hk : k ≠ 0) (hkd : k ≤ d) :
    ∑' m : ℕ, (((d - k : ℕ) : ℝ≥0∞) / d) ^ m = (d : ℝ≥0∞) / k := by
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hdt : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hkd' : (k : ℝ≥0∞) + ((d - k : ℕ) : ℝ≥0∞) = d := by
    exact_mod_cast Nat.add_sub_of_le hkd
  have hsub : 1 - ((d - k : ℕ) : ℝ≥0∞) / d = (k : ℝ≥0∞) / d := by
    calc (1 : ℝ≥0∞) - ((d - k : ℕ) : ℝ≥0∞) / d
        = ((k : ℝ≥0∞) + ((d - k : ℕ) : ℝ≥0∞)) / d - ((d - k : ℕ) : ℝ≥0∞) / d := by
            rw [hkd', ENNReal.div_self hd0 hdt]
      _ = (k : ℝ≥0∞) / d := by rw [ENNReal.add_div, ENNReal.add_sub_cancel_right (by finiteness)]
  rw [ENNReal.tsum_geometric, hsub, ENNReal.inv_div (Or.inl hdt) (Or.inl hd0)]

/-- Exact projection Green-sum identity at the combinatorial level: for `1 ≤ k ≤ d`,
summing the binomial projection of `u` over `n` multiplies `∑' r, u r` by `d / k`. -/
private theorem tsum_projection_binomial_eq {k d : ℕ} (hk : k ≠ 0) (hkd : k ≤ d)
    (u : ℕ → ℝ≥0∞) :
    ∑' n : ℕ, ∑ r ∈ range (n + 1),
        (n.choose r : ℝ≥0∞) * ((k : ℝ≥0∞) / d) ^ r *
          (((d - k : ℕ) : ℝ≥0∞) / d) ^ (n - r) * u r =
      (d : ℝ≥0∞) / k * ∑' r : ℕ, u r := by
  have hd : d ≠ 0 := Nat.ne_zero_of_lt (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero hk) hkd)
  set p : ℝ≥0∞ := (k : ℝ≥0∞) / d
  set q : ℝ≥0∞ := ((d - k : ℕ) : ℝ≥0∞) / d
  have h1 : ∑' x : (Σ n : ℕ, Fin (n + 1)),
        (x.fst.choose x.snd.val : ℝ≥0∞) * p ^ x.snd.val * q ^ (x.fst - x.snd.val) * u x.snd.val =
      ∑' n : ℕ, ∑ r ∈ range (n + 1), (n.choose r : ℝ≥0∞) * p ^ r * q ^ (n - r) * u r := by
    rw [tsum_sigma (f := fun n (r : Fin (n + 1)) ↦
      (n.choose r.val : ℝ≥0∞) * p ^ r.val * q ^ (n - r.val) * u r.val)]
    exact tsum_congr fun n ↦ by
      rw [tsum_fintype,
        Fin.sum_univ_eq_sum_range (fun r ↦ (n.choose r : ℝ≥0∞) * p ^ r * q ^ (n - r) * u r)]
  rw [← h1, ← ENNReal.tsum_mul_left]
  trans ∑' r : ℕ, ∑' m : ℕ, ((m + r).choose r : ℝ≥0∞) * p ^ r * q ^ m * u r
  · rw [(tsum_prod (f := fun r m ↦ ((m + r).choose r : ℝ≥0∞) * p ^ r * q ^ m * u r)).symm,
      ← sigmaFinSuccEquivProd.tsum_eq]
    exact tsum_congr fun ⟨n, ⟨r, hr⟩⟩ ↦ by
      simp [sigmaFinSuccEquivProd, Nat.sub_add_cancel (Nat.lt_succ_iff.mp hr)]
  refine tsum_congr fun r ↦ ?_
  have hinner : ∑' m : ℕ, ((m + r).choose r : ℝ≥0∞) * p ^ r * q ^ m * u r =
      (p ^ r * ∑' m : ℕ, ((m + r).choose r : ℝ≥0∞) * q ^ m) * u r := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    exact tsum_congr fun m ↦ by ring
  have hpq : p * ((d : ℝ≥0∞) / k) = 1 := by
    simp only [p, div_eq_mul_inv]
    calc (k : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹ * ((d : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹)
        = ((k : ℝ≥0∞) * (k : ℝ≥0∞)⁻¹) * ((d : ℝ≥0∞) * (d : ℝ≥0∞)⁻¹) := by ring
      _ = 1 := by
          rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hk) (ENNReal.natCast_ne_top k),
            ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hd) (ENNReal.natCast_ne_top d), mul_one]
  rw [hinner, tsum_choose_mul_pow_eq, tsum_sub_div_pow_eq hk hkd, pow_succ, ← mul_assoc,
    ← mul_pow, hpq, one_pow, one_mul]

/-- Combinatorial Green-sum comparison: for `1 ≤ k ≤ d`,
`∑' n, closedPathCard d n / (2d)^n ≤ (d / k) * ∑' n, closedPathCard k n / (2k)^n`. -/
private theorem tsum_closedPathCard_div_le {k d : ℕ} (hk : k ≠ 0) (hkd : k ≤ d) :
    ∑' n : ℕ, (closedPathCard d n : ℝ≥0∞) / (2 * d : ℝ≥0∞) ^ n ≤
      (d : ℝ≥0∞) / k * ∑' n : ℕ, (closedPathCard k n : ℝ≥0∞) / (2 * k : ℝ≥0∞) ^ n := by
  refine (tsum_le_tsum fun n ↦ ?_).trans_eq (tsum_projection_binomial_eq hk hkd _)
  have hle : closedPathCard d n ≤
      ∑ r ∈ range (n + 1), n.choose r * (2 * (d - k)) ^ (n - r) * closedPathCard k r := by
    rw [← card_filter_forall_comp_eq_zero (Fin.castLE_injective hkd)]
    exact Finset.card_le_card fun w hw ↦ by
      simp only [mem_filter, mem_univ, true_and] at hw ⊢; intro j; rw [hw, Pi.zero_apply]
  refine (ENNReal.div_le_div_right (Nat.cast_le.mpr hle) _).trans_eq ?_
  rw [Nat.cast_sum, ENNReal.sum_div]
  exact Finset.sum_congr rfl fun r hr ↦
    projection_term_eq hk hkd (Nat.lt_succ_iff.mp (mem_range.mp hr))

end ProjectionComparison

namespace IsLatticeWalk

variable {d k : ℕ} {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} {ξ : ℕ → Ω → Fin d → ℤ} {η : ℕ → Ω' → Fin k → ℤ}

/-- The return probability at time `n` equals `closedPathCard d n / (2d)^n`. -/
private theorem measure_partialSum_eq_zero_eq_closedPathCard (h : IsLatticeWalk d P ξ) (n : ℕ) :
    P {ω | partialSum ξ n ω = 0} = (closedPathCard d n : ℝ≥0∞) / (2 * d : ℝ≥0∞) ^ n :=
  h.measure_partialSum_eq_card n 0

/-- **Return probability decay in dimension three.** For the simple random walk on `ℤ³`,
`P.real(S₂ₙ = 0) ≤ ((n + 1) √(2n + 1))⁻¹` for every `n : ℕ`. -/
theorem measureReal_partialSum_two_mul_eq_zero_le {ξ : ℕ → Ω → Fin 3 → ℤ}
    (h : IsLatticeWalk 3 P ξ) (n : ℕ) :
    P.real {ω | partialSum ξ (2 * n) ω = 0} ≤ ((n + 1 : ℝ) * √(2 * n + 1 : ℝ))⁻¹ := by
  rw [Measure.real, h.measure_partialSum_eq_zero_eq_closedPathCard, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_mul]
  simpa using closedPathCard_three_div_le n

/-- **Power-law decay in dimension three.** For the simple random walk on `ℤ³`,
`P.real(S₂ₙ = 0) ≤ (n + 1)^(-3/2)` for every `n : ℕ`. -/
theorem measureReal_partialSum_two_mul_eq_zero_le_rpow {ξ : ℕ → Ω → Fin 3 → ℤ}
    (h : IsLatticeWalk 3 P ξ) (n : ℕ) :
    P.real {ω | partialSum ξ (2 * n) ω = 0} ≤ (n + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
  refine (h.measureReal_partialSum_two_mul_eq_zero_le n).trans ?_
  rw [Real.rpow_neg (by positivity)]
  refine inv_anti₀ (by positivity) ?_
  have hpow : (n + 1 : ℝ) ^ (3 / 2 : ℝ) = (n + 1 : ℝ) * √(n + 1 : ℝ) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, Real.sqrt_eq_rpow]
  rw [hpow]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith)) (by positivity)

/-- **Exact law of a coordinate projection at time `n`.** For any injective coordinate selection
`f : Fin k → Fin d` with `k ≠ 0`, the probability that the `f`-coordinates of a `ℤ^d`-walk vanish
at time `n` is the `Bin(n, k/d)` mixture of the return probabilities of a `ℤ^k`-walk. -/
theorem measure_forall_partialSum_comp_eq_zero (h : IsLatticeWalk d P ξ)
    (h' : IsLatticeWalk k Q η) {f : Fin k → Fin d} (hf : f.Injective) (hk : k ≠ 0) (n : ℕ) :
    P {ω | ∀ j : Fin k, partialSum ξ n ω (f j) = 0} =
      ∑ r ∈ range (n + 1),
        (n.choose r : ℝ≥0∞) * ((k : ℝ≥0∞) / d) ^ r *
          (((d - k : ℕ) : ℝ≥0∞) / d) ^ (n - r) * Q {ω | partialSum η r ω = 0} := by
  classical
  have hkd : k ≤ d := by simpa using Fintype.card_le_of_injective f hf
  have hprob := h.measure_steps_mem_eq_card n
    {s : Fin n → Fin d → ℤ | ∀ j : Fin k, (∑ i, s i) (f j) = 0}
  have hset : {ω | ∀ j : Fin k, partialSum ξ n ω (f j) = 0} =
      {ω | (fun i : Fin n ↦ ξ i ω) ∈
        {s : Fin n → Fin d → ℤ | ∀ j : Fin k, (∑ i, s i) (f j) = 0}} := by
    ext ω
    simp only [Set.mem_ofPred_eq, partialSum_apply]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦ ξ i ω) n]
  rw [hset, hprob]
  simp only [Set.mem_ofPred_eq, card_filter_forall_comp_eq_zero hf, Nat.cast_sum, ENNReal.sum_div]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [projection_term_eq hk hkd (Nat.lt_succ_iff.mp (mem_range.mp hr)),
    h'.measure_partialSum_eq_zero_eq_closedPathCard]

/-- **Green sum of a coordinate projection.** For any injective coordinate selection
`f : Fin k → Fin d` with `k ≠ 0`, the expected number of visits of the `f`-coordinates of a
`ℤ^d`-walk to `0` is `d / k` times the Green sum of a `ℤ^k`-walk. -/
theorem tsum_measure_forall_partialSum_comp_eq_zero (h : IsLatticeWalk d P ξ)
    (h' : IsLatticeWalk k Q η) {f : Fin k → Fin d} (hf : f.Injective) (hk : k ≠ 0) :
    ∑' n, P {ω | ∀ j : Fin k, partialSum ξ n ω (f j) = 0} =
      (d : ℝ≥0∞) / k * ∑' n, Q {ω | partialSum η n ω = 0} := by
  have hkd : k ≤ d := by simpa using Fintype.card_le_of_injective f hf
  simp_rw [h.measure_forall_partialSum_comp_eq_zero h' hf hk]
  exact tsum_projection_binomial_eq hk hkd _

/-- **Green-sum comparison across dimensions.** For `1 ≤ k ≤ d`, the Green sum of a simple random
walk on `ℤ^d` is at most `d / k` times the Green sum of a simple random walk on `ℤ^k`. -/
theorem tsum_measure_partialSum_eq_zero_le_div_mul (h : IsLatticeWalk d P ξ)
    (h' : IsLatticeWalk k Q η) (hk : k ≠ 0) (hkd : k ≤ d) :
    ∑' n, P {ω | partialSum ξ n ω = 0} ≤
      (d : ℝ≥0∞) / k * ∑' n, Q {ω | partialSum η n ω = 0} := by
  simp_rw [h.measure_partialSum_eq_zero_eq_closedPathCard,
    h'.measure_partialSum_eq_zero_eq_closedPathCard]
  exact tsum_closedPathCard_div_le hk hkd

/-- **Quantitative Green-sum bound for `d ≥ 3`.** The mean number of visits to the origin of the
simple random walk on `ℤ^d` (including time zero) is at most `d`. -/
theorem tsum_measure_partialSum_eq_zero_le (hd : 3 ≤ d) (h : IsLatticeWalk d P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} ≤ d := by
  simp_rw [h.measure_partialSum_eq_zero_eq_closedPathCard]
  calc ∑' n, (closedPathCard d n : ℝ≥0∞) / (2 * d : ℝ≥0∞) ^ n
      ≤ (d : ℝ≥0∞) / 3 * ∑' n, (closedPathCard 3 n : ℝ≥0∞) / (2 * 3 : ℝ≥0∞) ^ n :=
        tsum_closedPathCard_div_le (by decide) hd
    _ ≤ (d : ℝ≥0∞) / 3 * 3 := by gcongr; exact tsum_closedPathCard_three_div_le
    _ = d := ENNReal.div_mul_cancel (by norm_num) (by norm_num)

/-- **Finiteness of the Green sum for `d ≥ 3`.** -/
theorem tsum_measure_partialSum_eq_zero_lt_top (hd : 3 ≤ d) (h : IsLatticeWalk d P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} < ∞ :=
  (h.tsum_measure_partialSum_eq_zero_le hd).trans_lt (ENNReal.natCast_lt_top d)

/-- **Quantitative Pólya transience bound.** For `d ≥ 3`, the simple random walk on `ℤ^d` returns
to the origin at some positive time with probability at most `1 - d⁻¹`. -/
theorem measure_exists_partialSum_eq_zero_le (hd : 3 ≤ d) (h : IsLatticeWalk d P ξ) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} ≤ 1 - (d : ℝ≥0∞)⁻¹ := by
  have : NeZero d := ⟨by omega⟩
  have := (h.hasLaw 0).isProbabilityMeasure
  have hgreen : (1 - P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0})⁻¹ ≤ d := by
    rw [← tsum_measure_partialSum_eq_zero_eq_inv h.indep h.hasLaw]
    exact h.tsum_measure_partialSum_eq_zero_le hd
  have hsub : (d : ℝ≥0∞)⁻¹ ≤ 1 - P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} := by
    simpa [inv_inv] using ENNReal.inv_le_inv.mpr hgreen
  have hle1 : P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} ≤ 1 := prob_le_one
  have hadd : (d : ℝ≥0∞)⁻¹ + P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} ≤ 1 :=
    (ENNReal.le_sub_iff_add_le_right (ne_top_of_le_ne_top ENNReal.one_ne_top hle1) hle1).mp hsub
  exact ENNReal.le_sub_of_add_le_right
    (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (by omega))) (by rwa [add_comm])

/-- **Pólya's transience theorem.** For `d ≥ 3`, the simple symmetric random walk on `ℤ^d` returns
to the origin at a positive time with probability strictly less than one. -/
theorem measure_exists_partialSum_eq_zero_lt_one (hd : 3 ≤ d) (h : IsLatticeWalk d P ξ) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} < 1 :=
  (h.measure_exists_partialSum_eq_zero_le hd).trans_lt
    (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero
      (ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top d)))

/-- **Almost sure transience at every lattice point.** For `d ≥ 3`, almost every sample path of the
simple random walk on `ℤ^d` visits every point `x : Fin d → ℤ` only finitely many times. -/
theorem ae_forall_finite_setOf_partialSum_eq (hd : 3 ≤ d) (h : IsLatticeWalk d P ξ) :
    ∀ᵐ ω ∂P, ∀ x : Fin d → ℤ, {n | partialSum ξ n ω = x}.Finite := by
  have : NeZero d := ⟨by omega⟩
  have hpath : HasLaw (fun ω n ↦ partialSum ξ n ω)
      (markovChainLaw (Measure.dirac 0) (latticeStepLaw d).additiveWalk) P := by
    simpa only [zero_add, ← partialSum_apply] using
      hasLaw_markovChainLaw_partialSums h.indep h.hasLaw 0
  have hlt (x : Fin d → ℤ) :
      markovChainLaw (Measure.dirac x) (latticeStepLaw d).additiveWalk
        {w | Function.hittingAfter w {x} 1 ≠ ⊤} < 1 := by
    refine lt_of_le_of_ne prob_le_one ?_
    rw [ne_eq, ← (latticeStepLaw d).additiveWalk.tsum_pow_apply_singleton_self_eq_top_iff x]
    have hshift : ∀ n, ((latticeStepLaw d).additiveWalk ^ n) x {x} =
        P {ω | partialSum ξ n ω = 0} := fun n ↦ by
      calc ((latticeStepLaw d).additiveWalk ^ n) x {x}
          = (latticeStepLaw d).convolutionPower n {0} := by
              rw [Measure.additiveWalk_pow_apply_singleton, neg_add_cancel]
        _ = ((latticeStepLaw d).additiveWalk ^ n) 0 {0} := by
              rw [Measure.additiveWalk_pow_apply_singleton, neg_zero, zero_add]
        _ = P {ω | partialSum ξ n ω = 0} := by
              rw [hpath.measure_eq (p := fun w ↦ w n = 0)
                  (measurable_pi_apply n (measurableSet_singleton 0)),
                Measure.markovChainLaw_setOf_apply_eq_comp,
                Measure.dirac_bind (Kernel.measurable _)]
    simp_rw [hshift]
    exact (h.tsum_measure_partialSum_eq_zero_lt_top hd).ne
  have hchain : ∀ᵐ w ∂markovChainLaw (Measure.dirac 0) (latticeStepLaw d).additiveWalk,
      ∀ x : Fin d → ℤ, {n | w n = x}.Finite :=
    ae_all_iff.mpr fun x ↦ Measure.ae_finite_setOf_eq_markovChainLaw _ _ (hlt x)
  rw [← hpath.map_eq] at hchain
  exact ae_of_ae_map hpath.aemeasurable hchain

/-- **Almost sure transience at the origin.** For `d ≥ 3`, the simple random walk on `ℤ^d` visits
the origin only finitely many times almost surely. -/
theorem ae_finite_setOf_partialSum_eq_zero (hd : 3 ≤ d) (h : IsLatticeWalk d P ξ) :
    ∀ᵐ ω ∂P, {n | partialSum ξ n ω = 0}.Finite :=
  (h.ae_forall_finite_setOf_partialSum_eq hd).mono fun _ hω ↦ hω 0

end IsLatticeWalk

section Examples

/-! ### Sharpness examples -/

/-- The odd-reciprocal series `∑ₙ (2n + 1)⁻¹` diverges in `ℝ≥0∞`. -/
private theorem tsum_inv_two_mul_add_one_eq_top :
    ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ = ∞ := by
  have hpow (m : ℕ) : (m : ℝ≥0∞) / 4 ≤ ∑ n ∈ range (2 ^ m), ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', two_mul, Finset.sum_range_add, Nat.cast_add, Nat.cast_one, ENNReal.add_div]
      refine add_le_add ih ?_
      have hblk : ∑ _x ∈ range (2 ^ m), ((4 * 2 ^ m : ℕ) : ℝ≥0∞)⁻¹ ≤
          ∑ x ∈ range (2 ^ m), ((2 * (2 ^ m + x) + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
        Finset.sum_le_sum fun x hx ↦ ENNReal.inv_le_inv.mpr
          (Nat.cast_le.mpr (by have := mem_range.mp hx; omega))
      refine le_trans ?_ hblk
      rw [Finset.sum_const, card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
        ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), mul_comm (4 : ℝ≥0∞)⁻¹,
        ← mul_assoc, Nat.cast_pow, Nat.cast_ofNat,
        ENNReal.mul_inv_cancel (pow_ne_zero m two_ne_zero)
          (ENNReal.pow_ne_top ENNReal.ofNat_ne_top), one_mul, one_div]
  by_contra hne
  obtain ⟨m, hm⟩ := exists_nat_gt (4 * ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹).toReal
  have hle : (m : ℝ≥0∞) ≤ 4 * ∑' n : ℕ, ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    have := (hpow m).trans (sum_le_tsum (range (2 ^ m)))
    rwa [ENNReal.div_le_iff (by norm_num) (by norm_num), mul_comm] at this
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hne) hle
  simp only [ENNReal.toReal_natCast] at this
  linarith

/-- In dimension `1`, the Green sum of a lattice walk diverges. -/
private theorem tsum_measure_partialSum_eq_zero_one_eq_top {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {ξ : ℕ → Ω → Fin 1 → ℤ} (h : IsLatticeWalk 1 P ξ) :
    ∑' n, P {ω | partialSum ξ n ω = 0} = ∞ := by
  have hterm (n : ℕ) : ((2 * n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ P {ω | partialSum ξ (2 * n) ω = 0} := by
    rw [h.measure_partialSum_two_mul_eq_zero_eq_centralBinom_mul_sum_div,
      show (univ : Finset (Fin 1)).piAntidiag n = {fun _ ↦ n} by
        ext m; simp [Finset.mem_piAntidiag, funext_iff, Fin.forall_fin_one],
      Finset.sum_singleton,
      show Nat.multinomial (univ : Finset (Fin 1)) (fun _ ↦ n) = 1 by
        simp [Nat.multinomial, Nat.div_self (Nat.factorial_pos n)],
      one_pow, mul_one,
      show (2 * (1 : ℕ) : ℝ≥0∞) ^ (2 * n) = 4 ^ n by rw [Nat.cast_one, mul_one, pow_mul]; norm_num,
      ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)),
      ENNReal.inv_mul_le_iff (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)]
    have h4 : 4 ^ n ≤ (2 * n + 1) * n.centralBinom := by
      have hle := Finset.sum_le_sum fun k (_ : k ∈ range (2 * n + 1)) ↦
        (by simpa [Nat.centralBinom, Nat.mul_div_cancel_left n two_pos] using
          Nat.choose_le_middle k (2 * n) : (2 * n).choose k ≤ n.centralBinom)
      rw [Nat.sum_range_choose, Finset.sum_const, card_range, smul_eq_mul, pow_mul] at hle
      simpa using hle
    exact_mod_cast h4
  have hge := tsum_comp_le_tsum_of_injective (f := (2 * ·)) (fun _ _ h ↦ by dsimp only at h; omega)
    (fun n ↦ P {ω | partialSum ξ n ω = 0})
  exact top_unique (tsum_inv_two_mul_add_one_eq_top ▸ (tsum_le_tsum hterm).trans hge)

/-- Sharpness of `3 ≤ d`: in dimension `1`, the return probability equals `1`, so
`measure_exists_partialSum_eq_zero_lt_one` fails without `3 ≤ d`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {ξ : ℕ → Ω → Fin 1 → ℤ}
    (h : IsLatticeWalk 1 P ξ) :
    P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 1 :=
  (measure_exists_partialSum_eq_zero_eq_one_iff h.indep h.hasLaw).mpr
    (tsum_measure_partialSum_eq_zero_one_eq_top h)

/-- Sharpness of independence in `IsLatticeWalk 3 P ξ`: alternating opposite steps on
`Fin 3 × ℤˣ` each have law `latticeStepLaw 3`, yet the walk returns to `0` at time `2` almost
surely, so `measure_exists_partialSum_eq_zero_lt_one` fails without independence. -/
example :
    ∃ (P : Measure (Fin 3 × ℤˣ)) (ξ : ℕ → Fin 3 × ℤˣ → Fin 3 → ℤ),
      (∀ i, HasLaw (ξ i) (latticeStepLaw 3) P) ∧
      P {ω | ∃ n ≥ 1, partialSum ξ n ω = 0} = 1 := by
  let P : Measure (Fin 3 × ℤˣ) := uniformOn Set.univ
  let ξ : ℕ → Fin 3 × ℤˣ → Fin 3 → ℤ := fun i ω ↦
    if Even i then Pi.single ω.fst (ω.snd : ℤ) else -Pi.single ω.fst (ω.snd : ℤ)
  refine ⟨P, ξ, fun i ↦ ⟨Measurable.of_discrete.aemeasurable, ?_⟩, ?_⟩
  · by_cases hi : Even i
    · simpa only [ξ, hi, ↓reduceIte, P] using uniformOn_univ_map_eq_latticeStepLaw 3
    · let swap : Fin 3 × ℤˣ ≃ Fin 3 × ℤˣ := Equiv.prodCongr (Equiv.refl _) (Equiv.neg ℤˣ)
      have hmap : P.map swap = P := by
        refine Measure.ext_iff_singleton.mpr fun c ↦ ?_
        rw [Measure.map_apply Measurable.of_discrete (.singleton c),
          show swap ⁻¹' {c} = {swap.symm c} by ext x; simp [Equiv.eq_symm_apply]]
        simp [P, uniformOn_univ]
      have hcomp : ξ i = (fun c : Fin 3 × ℤˣ ↦ Pi.single c.fst (c.snd : ℤ)) ∘ swap := by
        ext ⟨j, ε⟩ k; simp [ξ, hi, swap, Pi.single_neg]
      rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap]
      exact uniformOn_univ_map_eq_latticeStepLaw 3
  · have huniv : {ω : Fin 3 × ℤˣ | ∃ n ≥ 1, partialSum ξ n ω = 0} = Set.univ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨2, by omega, by simp [partialSum_apply, Finset.sum_range_succ, ξ]⟩
    have : Nonempty (Fin 3 × ℤˣ) := ⟨(0, 1)⟩
    rw [huniv, measure_univ]

/-- Sharpness of `k ≤ d` in `tsum_measure_partialSum_eq_zero_le_div_mul`: for `d = 1` and `k = 3`,
`(1 / 3) ∑ₙ Q(Tₙ = 0) ≤ 1 < ∞ = ∑ₙ P(Sₙ = 0)`. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {ξ : ℕ → Ω → Fin 1 → ℤ} {η : ℕ → Ω' → Fin 3 → ℤ}
    (h : IsLatticeWalk 1 P ξ) (h' : IsLatticeWalk 3 Q η) :
    (1 : ℝ≥0∞) / 3 * ∑' n, Q {ω | partialSum η n ω = 0} <
      ∑' n, P {ω | partialSum ξ n ω = 0} := by
  have hQ : (1 : ℝ≥0∞) / 3 * ∑' n, Q {ω | partialSum η n ω = 0} ≤ 1 := by
    calc (1 : ℝ≥0∞) / 3 * ∑' n, Q {ω | partialSum η n ω = 0}
        ≤ (1 : ℝ≥0∞) / 3 * 3 := by gcongr; exact h'.tsum_measure_partialSum_eq_zero_le le_rfl
      _ = 1 := ENNReal.div_mul_cancel (by norm_num) (by norm_num)
  rw [tsum_measure_partialSum_eq_zero_one_eq_top h]
  exact hQ.trans_lt ENNReal.one_lt_top

/-- Sharpness of `k ≠ 0` in `tsum_measure_partialSum_eq_zero_le_div_mul`: for `d = 3` and `k = 0`,
`latticeStepLaw 0 = 0` forces `Q = 0`, so `(3 / 0) * 0 = 0 < 1 ≤ ∑ₙ P(Sₙ = 0)`. -/
example {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    {ξ : ℕ → Ω → Fin 3 → ℤ} {η : ℕ → Ω' → Fin 0 → ℤ}
    (h : IsLatticeWalk 3 P ξ) (h' : IsLatticeWalk 0 Q η) :
    (3 : ℝ≥0∞) / 0 * ∑' n, Q {ω | partialSum η n ω = 0} <
      ∑' n, P {ω | partialSum ξ n ω = 0} := by
  have hQ0 : Q = 0 := by
    rw [← Measure.measure_univ_eq_zero]
    have hmap := (h'.hasLaw 0).map_eq
    rw [latticeStepLaw_zero] at hmap
    simpa [Measure.map_apply_of_aemeasurable (h'.hasLaw 0).aemeasurable .univ] using
      congrArg (fun μ : Measure (Fin 0 → ℤ) ↦ μ Set.univ) hmap
  have : (1 : ℝ≥0∞) ≤ ∑' n, P {ω | partialSum ξ n ω = 0} := by
    have := (h.hasLaw 0).isProbabilityMeasure
    simpa [partialSum_apply] using le_tsum (fun n ↦ P {ω | partialSum ξ n ω = 0}) 0
  rw [hQ0]
  simp only [FunLike.coe_zero, Pi.zero_apply, tsum_zero, mul_zero]
  exact zero_lt_one.trans_le this

end Examples

end TauCeti.Probability
