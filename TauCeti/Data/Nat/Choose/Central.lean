/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Vandermonde
import TauCeti.Data.Nat.Cast.Basic
import TauCeti.Data.Nat.Factorial.DoubleFactorial

/-!
# Central binomial bounds for coefficient estimates

The largest binomial coefficient in row `k`, multiplied by `√(k + 1)`, is at most
`2 ^ k`. Together with the supermultiplicativity of the middle coefficients, this
combines the coefficient-to-Mahler and Landau bounds without an extra degree factor.

In the other direction, `(4 ^ n) ^ 2 ≤ 4 n C(2n,n) ^ 2`, that is `4 ^ n ≤ 2 √n C(2n,n)`, for
`n ≠ 0`, so the normalized central binomial coefficient `C(2n,n) / 4 ^ n`, the probability that
`2n` fair signs sum to `0`, is at least `1 / (2 √n)`. Since `(2n)! = 2 ^ n n! (2n - 1)‼`, the
central binomial coefficient satisfies `C(2n,n) n! = 2 ^ n (2n - 1)‼`, and the weaker bound
`4 ^ n ≤ 2 n C(2n,n)` also reads `2 ^ n n! ≤ 2 n (2n - 1)‼` for the odd double factorial
`(2n - 1)‼ = 1 · 3 ⋯ (2n - 1)`.
The bound `C(2k+1, k) ≤ 4 ^ k` gives `(2k+3)! ≤ (2k+3) (2 · 4 ^ k) (k+1)! ^ 2`.

The partial sums of the normalized central binomial coefficients have a closed form,
`∑_{q < n} C(2q,q) / 4 ^ q = 2 n C(2n,n) / 4 ^ n`, in every division semiring in which `2 ≠ 0`.

The convolution identity `Nat.sum_range_centralBinom_mul_centralBinom` states that
`∑_{i ≤ n} C(2i,i) C(2(n-i),n-i) = 4 ^ n`.

## References

* Xiaorun Wu, *Diophantine geometry, week 08: arithmetic heights* (2023), Lemma 3.5.
* Lukas Pottmeyer, *Diophantine Approximation* (2022), Lemmas 3.2.8 and 3.2.9.
-/

public section

namespace Nat

/-- The central binomial coefficient satisfies the square-root upper bound
`C(2n,n) √(2n+1) ≤ 4^n`. -/
theorem centralBinom_mul_sqrt_le_four_pow (n : ℕ) :
    (n.centralBinom : ℝ) * √(2 * n + 1) ≤ 4 ^ n := by
  have hsq : (n.centralBinom : ℝ) ^ 2 * (2 * n + 1) ≤ 16 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      have hrec : (n + 1 : ℝ) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
        exact_mod_cast succ_mul_centralBinom_succ n
      refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (n + 1 : ℝ) ^ 2)
      push_cast
      rw [_root_.pow_succ 16]
      nlinarith [mul_le_mul_of_nonneg_left ih (by positivity : 0 ≤ 16 * (n + 1 : ℝ) ^ 2),
        sq_nonneg (n.centralBinom : ℝ), congrArg (· ^ 2) hrec]
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    pow_right_comm]
  norm_num [hsq]

/-- The central binomial coefficient satisfies the squared lower bound
`(4^n)^2 ≤ 4 n C(2n,n)^2` for `n ≠ 0`. -/
theorem four_pow_sq_le_four_mul_self_mul_centralBinom_sq {n : ℕ} (hn : n ≠ 0) :
    (4 ^ n) ^ 2 ≤ 4 * n * n.centralBinom ^ 2 := by
  obtain ⟨n, rfl⟩ := exists_eq_add_one_of_ne_zero hn
  clear hn
  induction n with
  | zero => norm_num [centralBinom, choose]
  | succ n ih =>
    have hrec : (n + 2) * (n + 2).centralBinom = 2 * (2 * n + 3) * (n + 1).centralBinom :=
      succ_mul_centralBinom_succ (n + 1)
    refine le_of_mul_le_mul_left ?_ (by positivity : 0 < n + 2)
    rw [_root_.pow_succ 4]
    nlinarith [mul_le_mul_of_nonneg_left ih (Nat.zero_le (16 * (n + 2))),
      Nat.zero_le ((n + 1).centralBinom ^ 2), congrArg (· ^ 2) hrec]

/-- The central binomial coefficient satisfies the square-root lower bound
`4^n ≤ 2 √n C(2n,n)` for `n ≠ 0`. -/
theorem four_pow_le_two_mul_sqrt_mul_centralBinom {n : ℕ} (hn : n ≠ 0) :
    (4 : ℝ) ^ n ≤ 2 * √n * n.centralBinom := by
  have h : ((4 : ℝ) ^ n) ^ 2 ≤ 4 * n * n.centralBinom ^ 2 := by
    exact_mod_cast four_pow_sq_le_four_mul_self_mul_centralBinom_sq hn
  rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact h.trans_eq (by norm_num)

/-- The central binomial coefficient times `n! n!` is `(2n)!`. -/
theorem centralBinom_mul_factorial_mul_factorial (n : ℕ) :
    n.centralBinom * n ! * n ! = (2 * n)! := by
  have h := choose_mul_factorial_mul_factorial (le_mul_of_one_le_left n.zero_le one_le_two)
  rwa [show 2 * n - n = n by omega, ← centralBinom_eq_two_mul_choose] at h

/-- The central binomial coefficient in terms of the odd double factorial:
`C(2n, n) n! = 2 ^ n (2n - 1)‼`. At `n = 0` both sides are `1`. -/
theorem centralBinom_mul_factorial (n : ℕ) :
    n.centralBinom * n ! = 2 ^ n * (2 * n - 1)‼ := by
  refine Nat.eq_of_mul_eq_mul_right n.factorial_pos ?_
  rw [centralBinom_mul_factorial_mul_factorial, factorial_two_mul_eq_mul_doubleFactorial]
  ring

/-- The odd double factorial `(2n - 1)‼ = 1 · 3 ⋯ (2n - 1)` satisfies `2 ^ n n! ≤ 2 n (2n - 1)‼`
for `n ≠ 0`. -/
theorem two_pow_mul_factorial_le_two_mul_mul_doubleFactorial {n : ℕ} (hn : n ≠ 0) :
    2 ^ n * n ! ≤ 2 * n * (2 * n - 1)‼ := by
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 ^ n)
  calc 2 ^ n * (2 ^ n * n !) = 4 ^ n * n ! := by
        rw [← mul_assoc, ← mul_pow, show 2 * 2 = 4 by norm_num]
    _ ≤ 2 * n * n.centralBinom * n ! := by
        gcongr
        exact four_pow_le_two_mul_self_mul_centralBinom n (Nat.pos_of_ne_zero hn)
    _ = 2 ^ n * (2 * n * (2 * n - 1)‼) := by
        rw [mul_assoc, centralBinom_mul_factorial]
        ring

/-- The central binomial coefficient `C(2n + 2, n + 1)` is twice the middle coefficient
`C(2n + 1, n)` of the odd row `2n + 1`. -/
theorem centralBinom_succ_eq_two_mul_choose (n : ℕ) :
    (n + 1).centralBinom = 2 * (2 * n + 1).choose n := by
  rw [centralBinom, mul_add_one, choose_succ_succ', choose_symm_half, ← two_mul]

/-- The factorial of `2k + 3 = 2(k + 1) + 1` is at most `(2k + 3) (2 · 4 ^ k) (k + 1)! ^ 2`. -/
theorem factorial_two_mul_add_three_le (k : ℕ) :
    (2 * (k + 1) + 1)! ≤ (2 * k + 3) * (2 * 4 ^ k) * ((k + 1)! * (k + 1)!) := by
  rw [factorial_succ, ← centralBinom_mul_factorial_mul_factorial,
    centralBinom_succ_eq_two_mul_choose, mul_assoc _ (k + 1)!, ← mul_assoc]
  grw [choose_middle_le_pow k, mul_add_one 2 k]

/-- The partial sums of the normalized central binomial coefficients:
`∑_{q < n} C(2q, q) / 4 ^ q = 2 n C(2n, n) / 4 ^ n`, in a division semiring in which `2 ≠ 0`.
For `n = 0` both sides are `0`. -/
theorem sum_range_centralBinom_div_four_pow {K : Type*} [DivisionSemiring K] [NeZero (2 : K)]
    (n : ℕ) :
    ∑ q ∈ Finset.range n, (q.centralBinom : K) / 4 ^ q = 2 * n * n.centralBinom / 4 ^ n := by
  have h4 : (4 : K) ≠ 0 := mt TauCeti.four_eq_zero_iff_two_eq_zero.1 two_ne_zero
  induction n with
  | zero => simp
  | succ n ih =>
    have hrec : 2 * ((n + 1 : ℕ) : K) * (n + 1).centralBinom =
        (2 * n * n.centralBinom + n.centralBinom) * 4 := by
      have h : 2 * (n + 1) * (n + 1).centralBinom =
          (2 * n * n.centralBinom + n.centralBinom) * 4 := by
        linarith [succ_mul_centralBinom_succ n]
      simpa using congrArg (Nat.cast : ℕ → K) h
    rw [Finset.sum_range_succ, ih, hrec, _root_.pow_succ, mul_div_mul_right _ _ h4, add_div]

/-- The largest binomial coefficient in row `k`, times `√(k+1)`, is at most `2^k`. -/
theorem choose_middle_mul_sqrt_le_two_pow (k : ℕ) :
    (k.choose (k / 2) : ℝ) * √(k + 1) ≤ 2 ^ k := by
  obtain ⟨n, rfl | rfl⟩ := k.even_or_odd'
  · convert centralBinom_mul_sqrt_le_four_pow n using 1 <;> norm_num [centralBinom, pow_mul]
  · have hchoose : (centralBinom (n + 1) : ℝ) = 2 * (2 * n + 1).choose n := by
      exact_mod_cast centralBinom_succ_eq_two_mul_choose n
    have hsqrt : √((2 * n + 1 : ℝ) + 1) ≤ √(2 * (n + 1) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv : (2 * n + 1) / 2 = n := by omega
    have h := centralBinom_mul_sqrt_le_four_pow (n + 1)
    rw [hchoose, _root_.pow_succ', mul_assoc] at h
    rw [hdiv, _root_.pow_succ, _root_.pow_mul]
    norm_num at h ⊢
    nlinarith [mul_le_mul_of_nonneg_left hsqrt (cast_nonneg ((2 * n + 1).choose n))]

/-- Middle binomial coefficients are supermultiplicative in the row index. -/
theorem choose_middle_mul_choose_middle_le (a b : ℕ) :
    a.choose (a / 2) * b.choose (b / 2) ≤ (a + b).choose ((a + b) / 2) :=
  calc a.choose (a / 2) * b.choose (b / 2)
    _ ≤ (a + b).choose (a / 2 + b / 2) := choose_mul_choose_le_add_choose a b (a / 2) (b / 2)
    _ ≤ (a + b).choose ((a + b) / 2) := choose_le_middle _ _

/-- A finite product of middle binomial coefficients is bounded by the middle
coefficient of the sum of their row indices. -/
theorem prod_choose_middle_le_choose_sum_middle {ι : Type*} (s : Finset ι) (d : ι → ℕ) :
    ∏ i ∈ s, (d i).choose (d i / 2) ≤ (∑ i ∈ s, d i).choose ((∑ i ∈ s, d i) / 2) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (mul_le_mul_left _ ih).trans (choose_middle_mul_choose_middle_le _ _)

/-- A symmetric convolution weighted by the first index is half of the convolution weighted by
the total index. -/
private theorem two_mul_sum_range_natCast_mul_mul_sub (c : ℕ → ℝ) (m : ℕ) :
    2 * ∑ i ∈ Finset.range (m + 1), (i : ℝ) * (c i * c (m - i)) =
      (m : ℝ) * ∑ i ∈ Finset.range (m + 1), c i * c (m - i) := by
  have href :
      ∑ i ∈ Finset.range (m + 1), ((m - i : ℕ) : ℝ) * (c i * c (m - i)) =
        ∑ i ∈ Finset.range (m + 1), (i : ℝ) * (c i * c (m - i)) := by
    rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [Nat.add_sub_cancel, Nat.sub_sub_self hi']
    ring
  rw [two_mul]
  nth_rw 2 [← href]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Nat.cast_sub hi']
  ring

private lemma sum_range_succ_centralBinom_weighted (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1 + 1),
        (i : ℝ) * ((i.centralBinom : ℝ) * ((n + 1 - i).centralBinom : ℝ)) =
      ∑ i ∈ Finset.range (n + 1),
        2 * (2 * (i : ℝ) + 1) * ((i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ)) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrec : ((i : ℝ) + 1) * ((i + 1).centralBinom : ℝ) =
      2 * (2 * (i : ℝ) + 1) * (i.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ i
  rw [Nat.succ_sub_succ_eq_sub, Nat.cast_succ, ← mul_assoc, hrec]
  ring

/-- **The convolution of the central binomial coefficients**:
`∑_{i ≤ n} C(2i, i) C(2(n-i), n-i) = 4 ^ n`. -/
theorem sum_range_centralBinom_mul_centralBinom (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), i.centralBinom * (n - i).centralBinom = 4 ^ n := by
  suffices h : ∑ i ∈ Finset.range (n + 1),
      (i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ) = 4 ^ n by
    exact_mod_cast h
  induction n with
  | zero => simp
  | succ n ih =>
    have hright :
        ∑ i ∈ Finset.range (n + 1),
            2 * (2 * (i : ℝ) + 1) * ((i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ)) =
          2 * ((n : ℝ) + 1) * 4 ^ n := by
      calc
        ∑ i ∈ Finset.range (n + 1),
            2 * (2 * (i : ℝ) + 1) * ((i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ)) =
            2 * (2 * ∑ i ∈ Finset.range (n + 1),
              (i : ℝ) * ((i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ))) +
            2 * ∑ i ∈ Finset.range (n + 1),
              (i.centralBinom : ℝ) * ((n - i).centralBinom : ℝ) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = 2 * ((n : ℝ) + 1) * 4 ^ n := by
          rw [two_mul_sum_range_natCast_mul_mul_sub (fun i => (i.centralBinom : ℝ)), ih]
          ring
    have hs := two_mul_sum_range_natCast_mul_mul_sub (fun i => (i.centralBinom : ℝ)) (n + 1)
    rw [sum_range_succ_centralBinom_weighted, hright] at hs
    push_cast at hs
    apply mul_left_cancel₀ (show (n : ℝ) + 1 ≠ 0 by positivity)
    rw [← hs, pow_succ]
    ring

end Nat
