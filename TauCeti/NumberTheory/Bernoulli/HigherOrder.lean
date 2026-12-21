/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
public import TauCeti.RingTheory.PowerSeries.Binomial.Basic
import TauCeti.Algebra.Module.Rat
import TauCeti.NumberTheory.Bernoulli.Polynomials
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Bernoulli polynomials of higher order

Let `F = t/(eᵗ - 1)` be the generating series of the Bernoulli numbers (`bernoulliPowerSeries`),
with constant coefficient `1`, and let `K` be a commutative `ℚ`-algebra with a binomial ring
structure. For `a ∈ K` the formal power `F^a` is `PowerSeries.binomialPow`. The Bernoulli
polynomials of order `a` (Nörlund) are the polynomials `B_n^{(a)} ∈ K[X]` with
`F^a e^{xt} = ∑ B_n^{(a)}(x) tⁿ/n!`. The orders `0` and `1` give `Xⁿ` and the Bernoulli polynomials.

## Main definitions

* `TauCeti.higherOrderBernoulli K a n`: the polynomial `B_n^{(a)} ∈ K[X]`.

## Main statements

* `TauCeti.X_mul_binomialPow_bernoulliPowerSeries_neg_one`: `t F^{-1} = eᵗ - 1`.
* `TauCeti.rescale_neg_one_binomialPow_bernoulliPowerSeries`: `F(-t)^a = e^{at} F(t)^a`.
* `TauCeti.binomialPow_bernoulliPowerSeries_mul_exp_sub_one`: `F^a (eᵗ - 1) = t F^{a-1}`.
* `TauCeti.X_mul_derivative_binomialPow_bernoulliPowerSeries`: `t (F^a)' = a (F^a - F^{a+1} eᵗ)`.
* `TauCeti.egf_aeval_higherOrderBernoulli`, `TauCeti.higherOrderBernoulli_generating_function`:
  the generating function, at a point of a commutative `K`-algebra and at a point of `K`.
* `TauCeti.higherOrderBernoulli_eval_zero`, `TauCeti.higherOrderBernoulli_eq_sum_eval_zero`:
  `B_n^{(a)}(0) = n! [tⁿ] F^a`, and the expansion of `B_n^{(a)}` at `0`.
* `Nat.higherOrderBernoulli_zero`, `Nat.higherOrderBernoulli_one`: the orders `0` and `1`.
* `TauCeti.derivative_higherOrderBernoulli`: `(B_n^{(a)})' = n B_{n-1}^{(a)}`.
* `TauCeti.aeval_add_higherOrderBernoulli_add`, `TauCeti.eval_add_higherOrderBernoulli_add`:
  `B_n^{(a+b)}(x + y) = ∑_k (n choose k) B_k^{(a)}(x) B_{n-k}^{(b)}(y)`.
* `TauCeti.higherOrderBernoulli_comp_X_add_one_sub`:
  `B_n^{(a)}(x + 1) - B_n^{(a)}(x) = n B_{n-1}^{(a-1)}(x)`.
* `TauCeti.higherOrderBernoulli_comp_neg_X`: the complementary argument theorem
  `B_n^{(a)}(-x) = (-1)ⁿ B_n^{(a)}(x + a)`.
* `TauCeti.mul_higherOrderBernoulli_add_one`: the recurrence in the order,
  `a B_n^{(a+1)}(x) = (a - n) B_n^{(a)}(x) + n (x - a) B_{n-1}^{(a)}(x)`.
* `Nat.higherOrderBernoulli_natCast_succ_self`: `B_n^{(n+1)}(x) = (x - 1)(x - 2) ⋯ (x - n)`.

## References

* S. Roman, *The Umbral Calculus*, Academic Press, 1984, §4.2.2, pp. 93–100.
* [DLMF] K. Dilcher, Bernoulli and Euler Polynomials, Chapter 24 of F. W. J. Olver,
  D. W. Lozier, R. F. Boisvert and C. W. Clark (eds.), *NIST Handbook of Mathematical
  Functions*, Cambridge University Press, 2010, 24.16.1, p. 596.
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
  `COMB/Bernoulli/HigherOrder.lean`: the definition, the generating function and the addition
  formula are adapted from there.
-/

public section

open Finset
open PowerSeries hiding C
open scoped Nat

namespace TauCeti

section Series

variable (R A : Type*) [CommRing R] [BinomialRing R] [CommRing A] [Algebra ℚ A] [Algebra R A]

variable {R}

/-- The reflection of the powers of `F = t/(eᵗ - 1)`: `F(-t)^a = e^{at} F(t)^a`. -/
theorem rescale_neg_one_binomialPow_bernoulliPowerSeries (a : R) :
    rescale (-1) ((bernoulliPowerSeries A).binomialPow a) =
      rescale (algebraMap R A a) (exp A) * (bernoulliPowerSeries A).binomialPow a := by
  have hF := constantCoeff_bernoulliPowerSeries A
  have hexp : (exp A).binomialPow a = rescale (algebraMap R A a) (exp A) := by
    rw [binomialPow_def, subst_exp_sub_one_binomialSeries]
  rw [rescale_binomialPow hF, rescale_neg_one_bernoulliPowerSeries,
    binomialPow_mul hF constantCoeff_exp, hexp, mul_comm]

/-- `F^a (eᵗ - 1) = t F^{a-1}` for the powers of `F = t/(eᵗ - 1)`. -/
theorem binomialPow_bernoulliPowerSeries_mul_exp_sub_one (a : R) :
    (bernoulliPowerSeries A).binomialPow a * (exp A - 1) =
      X * (bernoulliPowerSeries A).binomialPow (a - 1) := by
  have hF := constantCoeff_bernoulliPowerSeries A
  have h := binomialPow_add hF (a - 1) 1
  rw [sub_add_cancel, binomialPow_one hF] at h
  linear_combination (exp A - 1) * h +
    (bernoulliPowerSeries A).binomialPow (a - 1) * bernoulliPowerSeries_mul_exp_sub_one A

variable (R) in
/-- The power of order `-1` of `F = t/(eᵗ - 1)` is `(eᵗ - 1)/t`: `t F^{-1} = eᵗ - 1`. -/
theorem X_mul_binomialPow_bernoulliPowerSeries_neg_one :
    X * (bernoulliPowerSeries A).binomialPow (-1 : R) = exp A - 1 := by
  simpa using (binomialPow_bernoulliPowerSeries_mul_exp_sub_one A (0 : R)).symm

/-- The differential equation of the powers of `F = t/(eᵗ - 1)`:
`t (F^a)' = a (F^a - F^{a+1} eᵗ)`. -/
theorem X_mul_derivative_binomialPow_bernoulliPowerSeries (a : R) :
    X * d⁄dX ((bernoulliPowerSeries A).binomialPow a) =
      a • ((bernoulliPowerSeries A).binomialPow a -
        (bernoulliPowerSeries A).binomialPow (a + 1) * exp A) := by
  have hF := constantCoeff_bernoulliPowerSeries A
  have h := binomialPow_add hF (a - 1) 1
  have h' := binomialPow_add hF a 1
  rw [binomialPow_one hF] at h h'
  rw [sub_add_cancel] at h
  rw [derivative_binomialPow hF, mul_smul_comm]
  congr 1
  rw [h', h]
  linear_combination (bernoulliPowerSeries A).binomialPow (a - 1) *
    X_mul_derivative_bernoulliPowerSeries A

end Series

section Polynomial

open Polynomial (C aeval)

variable (K : Type*) [CommRing K] [Algebra ℚ K] [BinomialRing K]

/-- The **Bernoulli polynomials of order `a`**: `B_n^{(a)} = ∑_{k ≤ n} (n choose k) b_k X^{n-k}`
with `b_k = k! [tᵏ] (t/(eᵗ - 1))^a`. -/
noncomputable def higherOrderBernoulli (a : K) (n : ℕ) : Polynomial K :=
  ∑ k ∈ range (n + 1), C (((n.choose k * k ! : ℕ) : K) *
    coeff k ((bernoulliPowerSeries K).binomialPow a)) * Polynomial.X ^ (n - k)

/-- The defining formula of the Bernoulli polynomials of order `a`. -/
theorem higherOrderBernoulli_def (a : K) (n : ℕ) :
    higherOrderBernoulli K a n = ∑ k ∈ range (n + 1), C (((n.choose k * k ! : ℕ) : K) *
      coeff k ((bernoulliPowerSeries K).binomialPow a)) * Polynomial.X ^ (n - k) :=
  (rfl)

variable {K}

/-- The **generating function of the Bernoulli polynomials of order `a`** at a point `x` of a
commutative `K`-algebra `A`: `∑ B_n^{(a)}(x) tⁿ/n! = (t/(eᵗ - 1))^a e^{xt}` in `A⟦t⟧`. -/
theorem egf_aeval_higherOrderBernoulli {A : Type*} [CommRing A] [Algebra ℚ A] [Algebra K A]
    (a : K) (x : A) :
    egf (fun n ↦ aeval x (higherOrderBernoulli K a n)) =
      (bernoulliPowerSeries A).binomialPow a * rescale x (exp A) := by
  rw [← map_bernoulliPowerSeries K (algebraMap K A),
    ← map_algebraMap_binomialPow (constantCoeff_bernoulliPowerSeries K),
    ← PowerSeries.egf_factorial_mul_coeff (PowerSeries.map _ _),
    ← egf_one, rescale_egf, egf_mul_egf]
  congr 1
  ext n
  simp only [higherOrderBernoulli_def, hurwitzMul_eq_sum_cast, map_sum, map_mul, map_natCast,
    map_pow, Polynomial.aeval_C, Polynomial.aeval_X, coeff_map, Nat.cast_mul, mul_assoc,
    Pi.one_apply, mul_one]

/-- The generating function of the Bernoulli polynomials of order `a`, composed with a polynomial
`p`. -/
private theorem egf_higherOrderBernoulli_comp (a : K) (p : Polynomial K) :
    egf (fun n ↦ (higherOrderBernoulli K a n).comp p) =
      (bernoulliPowerSeries (Polynomial K)).binomialPow a *
        rescale p (exp (Polynomial K)) := by
  simp only [Polynomial.comp_eq_aeval, egf_aeval_higherOrderBernoulli]

/-- The generating function of the Bernoulli polynomials of order `a`, as a series over `K[X]`. -/
private theorem egf_higherOrderBernoulli (a : K) :
    egf (higherOrderBernoulli K a) =
      (bernoulliPowerSeries (Polynomial K)).binomialPow a *
        rescale Polynomial.X (exp (Polynomial K)) := by
  simpa only [Polynomial.comp_X] using egf_higherOrderBernoulli_comp a Polynomial.X

/-- The generating function of the Bernoulli polynomials of order `a` at a point `x` of `K`:
`∑ B_n^{(a)}(x) tⁿ/n! = (t/(eᵗ - 1))^a e^{xt}` (DLMF 24.16.1 for integer order). -/
theorem higherOrderBernoulli_generating_function (a x : K) :
    PowerSeries.mk (fun n ↦ algebraMap ℚ K (1 / n !) * (higherOrderBernoulli K a n).eval x) =
      (bernoulliPowerSeries K).binomialPow a * rescale x (exp K) := by
  rw [← egf_aeval_higherOrderBernoulli]
  ext n
  simp

/-- The numbers `B_n^{(a)}(0)` are the coefficients of `(t/(eᵗ - 1))^a`, multiplied by `n!`. -/
@[simp]
theorem higherOrderBernoulli_eval_zero (a : K) (n : ℕ) :
    (higherOrderBernoulli K a n).eval 0 =
      n ! * coeff n ((bernoulliPowerSeries K).binomialPow a) := by
  have h := egf_aeval_higherOrderBernoulli a (0 : K)
  rw [rescale_zero_apply, constantCoeff_exp, map_one, mul_one] at h
  rw [← h, factorial_mul_coeff_egf, Polynomial.coe_aeval_eq_eval]

/-- The expansion of the Bernoulli polynomials of order `a` at `0`:
`B_n^{(a)} = ∑_{k ≤ n} (n choose k) B_k^{(a)}(0) X^{n-k}`. -/
theorem higherOrderBernoulli_eq_sum_eval_zero (a : K) (n : ℕ) :
    higherOrderBernoulli K a n = ∑ k ∈ range (n + 1),
      C (n.choose k * (higherOrderBernoulli K a k).eval 0) * Polynomial.X ^ (n - k) := by
  rw [higherOrderBernoulli_def]
  simp only [higherOrderBernoulli_eval_zero, Nat.cast_mul, mul_assoc]

/-- The coefficient of `X^i` in the Appell expansion at zero. -/
theorem coeff_higherOrderBernoulli (a : K) (n i : ℕ) :
    (higherOrderBernoulli K a n).coeff i =
      if i ≤ n then (n.choose i : K) * (higherOrderBernoulli K a (n - i)).eval 0 else 0 := by
  rw [higherOrderBernoulli_eq_sum_eval_zero, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i ≤ n
  · rw [ite_eq_left hi, sum_eq_single_of_mem (n - i) (mem_range_succ_iff.mpr (Nat.sub_le n i))]
    · rw [Nat.sub_sub_self hi, ite_eq_left rfl, Nat.choose_symm hi]
    · intro k hk hne
      rw [mem_range_succ_iff] at hk
      exact ite_eq_right (by omega)
  · rw [ite_eq_right hi]
    exact sum_eq_zero fun k _ ↦ ite_eq_right (by omega)

/-- The polynomial of index zero is `1` at every order. -/
@[simp]
theorem higherOrderBernoulli_index_zero (a : K) : higherOrderBernoulli K a 0 = 1 := by
  simp [higherOrderBernoulli_def, coeff_zero_eq_constantCoeff_apply,
    constantCoeff_binomialPow (constantCoeff_bernoulliPowerSeries K)]

/-- The Bernoulli polynomials of order `0` are the powers of `X`. -/
@[simp]
theorem _root_.Nat.higherOrderBernoulli_zero (n : ℕ) :
    higherOrderBernoulli K 0 n = Polynomial.X ^ n := by
  refine congrFun (egf_injective (a₂ := fun n ↦ Polynomial.X ^ n) ?_) n
  rw [egf_higherOrderBernoulli, binomialPow_zero, one_mul, ← egf_one, rescale_egf]
  simp

/-- The Bernoulli polynomials of order `1` are the Bernoulli polynomials. -/
@[simp]
theorem _root_.Nat.higherOrderBernoulli_one (n : ℕ) :
    higherOrderBernoulli K 1 n = (Polynomial.bernoulli n).map (algebraMap ℚ K) := by
  refine congrFun (egf_injective (a₂ := fun n ↦ (Polynomial.bernoulli n).map (algebraMap ℚ K)) ?_) n
  rw [egf_higherOrderBernoulli, binomialPow_one (constantCoeff_bernoulliPowerSeries _),
    ← mk_aeval_bernoulli_eq_bernoulliPowerSeries_mul_rescale_exp]
  ext1 n
  rw [coeff_mk, coeff_egf, map_smul, Algebra.smul_def, Polynomial.aeval_X_left_eq_map]

/-- The derivative of the Bernoulli polynomials of order `a`: `(B_n^{(a)})' = n B_{n-1}^{(a)}`. At
`n = 0` both sides are `0`. -/
theorem derivative_higherOrderBernoulli (a : K) (n : ℕ) :
    Polynomial.derivative (higherOrderBernoulli K a n) =
      (n : Polynomial K) * higherOrderBernoulli K a (n - 1) := by
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel, higherOrderBernoulli_def]
    rw [sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, map_add, Polynomial.derivative_C, add_zero,
      map_sum, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : m + 1 - k = m - k + 1 := Nat.succ_sub (mem_range_succ_iff.1 hk)
    have h : (m.choose k : Polynomial K) * (m + 1 : ℕ) =
        (m + 1).choose k * (m - k + 1 : ℕ) := by
      rw [← hk']
      exact_mod_cast congrArg (Nat.cast (R := Polynomial K)) (Nat.choose_mul_succ_eq m k)
    rw [hk', Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel]
    simp only [Polynomial.C_mul, Polynomial.C_eq_natCast, Nat.cast_mul]
    linear_combination -(k ! : Polynomial K) *
      C (coeff k ((bernoulliPowerSeries K).binomialPow a)) * Polynomial.X ^ (m - k) * h

/-- The **addition formula of the Bernoulli polynomials of higher order** at points `x`, `y` of a
commutative `K`-algebra:
`B_n^{(a+b)}(x + y) = ∑_{k ≤ n} (n choose k) B_k^{(a)}(x) B_{n-k}^{(b)}(y)`. -/
theorem aeval_add_higherOrderBernoulli_add {A : Type*} [CommRing A] [Algebra K A]
    (a b : K) (x y : A) (n : ℕ) :
    aeval (x + y) (higherOrderBernoulli K (a + b) n) =
      ∑ k ∈ range (n + 1), (n.choose k : A) * aeval x (higherOrderBernoulli K a k) *
        aeval y (higherOrderBernoulli K b (n - k)) := by
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ K)
  rw [← hurwitzMul_eq_sum_cast (fun k ↦ aeval x (higherOrderBernoulli K a k))
    (fun k ↦ aeval y (higherOrderBernoulli K b k))]
  refine congrFun (egf_injective (a₁ := fun n ↦ aeval (x + y) (higherOrderBernoulli K (a + b) n))
    ?_) n
  rw [← egf_mul_egf]
  simp only [egf_aeval_higherOrderBernoulli]
  rw [binomialPow_add (constantCoeff_bernoulliPowerSeries A),
    ← exp_mul_exp_eq_exp_add, mul_mul_mul_comm]

/-- The addition formula of the Bernoulli polynomials of higher order at points of `K`. -/
theorem eval_add_higherOrderBernoulli_add (a b x y : K) (n : ℕ) :
    (higherOrderBernoulli K (a + b) n).eval (x + y) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (higherOrderBernoulli K a k).eval x *
        (higherOrderBernoulli K b (n - k)).eval y := by
  simpa only [Polynomial.coe_aeval_eq_eval] using aeval_add_higherOrderBernoulli_add a b x y n

/-- The **difference equation of the Bernoulli polynomials of order `a`**:
`B_n^{(a)}(X + 1) - B_n^{(a)}(X) = n B_{n-1}^{(a-1)}(X)`. At `n = 0` both sides are `0`. -/
theorem higherOrderBernoulli_comp_X_add_one_sub (a : K) (n : ℕ) :
    (higherOrderBernoulli K a n).comp (Polynomial.X + 1) - higherOrderBernoulli K a n =
      (n : Polynomial K) * higherOrderBernoulli K (a - 1) (n - 1) := by
  rw [sub_eq_iff_eq_add]
  refine congrFun (egf_injective
    (a₁ := fun n ↦ (higherOrderBernoulli K a n).comp (Polynomial.X + 1))
    (a₂ := (fun n : ℕ ↦ (n : Polynomial K) * higherOrderBernoulli K (a - 1) (n - 1)) +
      higherOrderBernoulli K a) ?_) n
  rw [egf_add, ← X_mul_egf]
  simp only [egf_higherOrderBernoulli_comp, egf_higherOrderBernoulli,
    ← exp_mul_exp_eq_exp_add, rescale_one, RingHom.id_apply]
  linear_combination rescale Polynomial.X (exp (Polynomial K)) *
    binomialPow_bernoulliPowerSeries_mul_exp_sub_one (Polynomial K) a

/-- The **complementary argument theorem**: `B_n^{(a)}(-X) = (-1)ⁿ B_n^{(a)}(X + a)`. -/
theorem higherOrderBernoulli_comp_neg_X (a : K) (n : ℕ) :
    (higherOrderBernoulli K a n).comp (-Polynomial.X) =
      (-1) ^ n * (higherOrderBernoulli K a n).comp (Polynomial.X + C a) := by
  refine congrFun (egf_injective (a₁ := fun n ↦ (higherOrderBernoulli K a n).comp (-Polynomial.X))
    (a₂ := fun n ↦ (-1) ^ n * (higherOrderBernoulli K a n).comp (Polynomial.X + C a)) ?_) n
  have hexp := rescale_exp_mul_rescale_neg_exp (C a)
  rw [← rescale_egf]
  simp only [egf_higherOrderBernoulli_comp]
  rw [map_mul, rescale_neg_one_binomialPow_bernoulliPowerSeries, rescale_rescale]
  simp only [mul_neg_one, neg_add, ← exp_mul_exp_eq_exp_add, Polynomial.algebraMap_eq]
  linear_combination -(bernoulliPowerSeries (Polynomial K)).binomialPow a *
    rescale (-Polynomial.X) (exp (Polynomial K)) * hexp

/-- The **recurrence in the order** of the Bernoulli polynomials of higher order:
`a B_n^{(a+1)} = (a - n) B_n^{(a)} + n (X - a) B_{n-1}^{(a)}`. At `n = 0` the last term is `0`. -/
theorem mul_higherOrderBernoulli_add_one (a : K) (n : ℕ) :
    C a * higherOrderBernoulli K (a + 1) n =
      C (a - n) * higherOrderBernoulli K a n +
        (n : Polynomial K) * (Polynomial.X - C a) * higherOrderBernoulli K a (n - 1) := by
  have h := congrFun (egf_injective (a₁ := C a • higherOrderBernoulli K (a + 1) +
      fun n : ℕ ↦ (n : Polynomial K) * higherOrderBernoulli K a n)
    (a₂ := C a • higherOrderBernoulli K a + (Polynomial.X - C a) •
      fun n : ℕ ↦ (n : Polynomial K) * higherOrderBernoulli K a (n - 1)) ?_) n
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [map_sub, Polynomial.C_eq_natCast]
    linear_combination h
  -- Apply `t d/dt` to the generating function of order `a`, and use `F^{a+1} (eᵗ - 1) = t F^a`.
  have hder := X_mul_derivative_binomialPow_bernoulliPowerSeries (Polynomial K) a
  have hsub := binomialPow_bernoulliPowerSeries_mul_exp_sub_one (Polynomial K) (a + 1)
  rw [add_sub_cancel_right] at hsub
  simp only [egf_add, egf_smul]
  rw [← X_mul_egf, ← X_mul_derivative_egf]
  simp only [egf_higherOrderBernoulli]
  rw [X_mul_derivative_mul, derivative_rescale, derivative_exp, hder]
  simp only [smul_eq_C_mul, Algebra.smul_def, PowerSeries.algebraMap_apply, map_sub,
    Polynomial.algebraMap_eq]
  linear_combination -PowerSeries.C (C a) * rescale Polynomial.X (exp (Polynomial K)) * hsub

/-- The **Bernoulli polynomial of order `n + 1` and index `n`**:
`B_n^{(n+1)} = (X - 1)(X - 2) ⋯ (X - n)`. -/
theorem _root_.Nat.higherOrderBernoulli_natCast_succ_self (n : ℕ) :
    higherOrderBernoulli K ((n + 1 : ℕ) : K) n =
      (descPochhammer K n).comp (Polynomial.X - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := mul_higherOrderBernoulli_add_one ((n + 1 : ℕ) : K) (n + 1)
    simp only [sub_self, map_zero, zero_mul, zero_add, Nat.add_sub_cancel] at h
    rw [ih, Polynomial.C_eq_natCast, mul_assoc] at h
    -- cancel the factor `n + 1`
    have h' := congrArg (((n + 1 : ℕ) : ℚ)⁻¹ • ·) h
    simp only [inv_natCast_smul_natCast_mul n.succ_ne_zero] at h'
    rw [Nat.cast_succ (n + 1), h', descPochhammer_succ_right]
    simp only [Polynomial.mul_comp, Polynomial.sub_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, Nat.cast_succ]
    ring

end Polynomial

end TauCeti
