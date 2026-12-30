/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Series.Basic
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.NonnegCombination
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Real trigonometric polynomials

The real trigonometric polynomial of degree at most `n` with coefficients `a` and `b` is
`trigPoly n a b θ = ∑_{k ≤ n} (a k cos kθ + b k sin kθ)`. It is linear in the coefficients. The
class is closed under differentiation, under translation of the variable and under taking odd parts,
and the coefficients of the results are given explicitly.

The Chebyshev polynomials translate between trigonometric and algebraic polynomials. If `p` is a
polynomial of degree at most `n`, then `p(cos θ)` is a cosine polynomial of degree at most `n`,
because `T k (cos θ) = cos kθ`. A sine polynomial `∑_{k ≤ n} b k sin kθ` is `sin θ` times the value
at `cos θ` of a polynomial of degree less than `n`, because `U (k - 1) (cos θ) sin θ = sin kθ`.

## Main declarations

* `TauCeti.trigPoly`: the trigonometric polynomial `θ ↦ ∑_{k ≤ n} (a k cos kθ + b k sin kθ)`.
* `TauCeti.trigPoly_zero_right`: without sine terms it is the cosine polynomial
  `TauCeti.cosinePolynomial n a`.
* `TauCeti.trigPoly_add`, `TauCeti.trigPoly_sub`, `TauCeti.trigPoly_smul`,
  `TauCeti.trigPoly_sum`: linearity in the coefficients.
* `TauCeti.trigPoly_eq_of_le`, `TauCeti.exists_trigPoly_eq_of_le`: vanishing coefficients may be
  added at the top.
* `TauCeti.abs_trigPoly_le`, `TauCeti.periodic_trigPoly`, `TauCeti.contDiff_trigPoly`: it is
  bounded by the sum of the absolute values of its coefficients, `2π`-periodic and smooth.
* `TauCeti.hasDerivAt_trigPoly`, `TauCeti.deriv_trigPoly`: its derivative.
* `TauCeti.trigPoly_apply_add`: its translates.
* `TauCeti.trigPoly_sub_trigPoly_neg`: its odd part is its sine part.
* `TauCeti.chebyshevProj_cos`: in the variable `x = cos θ`, Chebyshev projections are cosine
  polynomials.
* `Polynomial.eval_cos_eq_cosinePolynomial`: `θ ↦ p(cos θ)` is a cosine polynomial of degree at
  most `n` if `p` has degree at most `n`.
* `TauCeti.eval_cos_sum_U_mul_sin`: a sine polynomial is `sin θ` times a polynomial in `cos θ`.
-/

public section

noncomputable section

open Finset Real

namespace TauCeti

/-- The real trigonometric polynomial `θ ↦ ∑_{k ≤ n} (a k cos kθ + b k sin kθ)` of degree at
most `n`. -/
def trigPoly (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑ k ∈ range (n + 1), (a k * cos (k * θ) + b k * sin (k * θ))

/-- The defining formula of `trigPoly`. -/
theorem trigPoly_def (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly n a b θ = ∑ k ∈ range (n + 1), (a k * cos (k * θ) + b k * sin (k * θ)) :=
  (rfl)

/-- A trigonometric polynomial of degree at most `0` is its constant coefficient. -/
@[simp]
theorem trigPoly_zero (a b : ℕ → ℝ) (θ : ℝ) : trigPoly 0 a b θ = a 0 := by
  simp [trigPoly_def]

/-- Raising the degree bound by one adds the terms of the top frequency. -/
theorem trigPoly_succ (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly (n + 1) a b θ = trigPoly n a b θ +
      (a (n + 1) * cos ((n + 1 : ℕ) * θ) + b (n + 1) * sin ((n + 1 : ℕ) * θ)) := by
  rw [trigPoly_def, trigPoly_def, sum_range_succ]

/-- Raising the degree bound from `n` to `m` does not change the trigonometric polynomial when the
added coefficients vanish. -/
theorem trigPoly_eq_of_le {n m : ℕ} {a b : ℕ → ℝ} (hnm : n ≤ m)
    (ha : ∀ k, n < k → k ≤ m → a k = 0) (hb : ∀ k, n < k → k ≤ m → b k = 0) (θ : ℝ) :
    trigPoly m a b θ = trigPoly n a b θ := by
  rw [trigPoly_def, trigPoly_def]
  refine (sum_subset (range_subset_range.2 (by omega)) fun k hkm hkn ↦ ?_).symm
  rw [mem_range] at hkm hkn
  rw [ha k (by omega) (by omega), hb k (by omega) (by omega), zero_mul, zero_mul, add_zero]

/-- The value of a trigonometric polynomial at `0` is the sum of its cosine coefficients. -/
@[simp]
theorem trigPoly_apply_zero (n : ℕ) (a b : ℕ → ℝ) :
    trigPoly n a b 0 = ∑ k ∈ range (n + 1), a k := by
  simp [trigPoly_def]

/-- Adding the coefficients adds the trigonometric polynomials. -/
@[simp]
theorem trigPoly_add (n : ℕ) (a a' b b' : ℕ → ℝ) (θ : ℝ) :
    trigPoly n (a + a') (b + b') θ = trigPoly n a b θ + trigPoly n a' b' θ := by
  simp only [trigPoly_def, Pi.add_apply, ← sum_add_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Scaling the coefficients scales the trigonometric polynomial. -/
@[simp]
theorem trigPoly_smul (n : ℕ) (c : ℝ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly n (c • a) (c • b) θ = c * trigPoly n a b θ := by
  simp only [trigPoly_def, Pi.smul_apply, smul_eq_mul, mul_sum, mul_add, mul_assoc]

/-- Subtracting the coefficients subtracts the trigonometric polynomials. -/
@[simp]
theorem trigPoly_sub (n : ℕ) (a a' b b' : ℕ → ℝ) (θ : ℝ) :
    trigPoly n (a - a') (b - b') θ = trigPoly n a b θ - trigPoly n a' b' θ := by
  simp only [trigPoly_def, Pi.sub_apply, ← sum_sub_distrib]
  exact sum_congr rfl fun k _ ↦ by ring

/-- Summing the coefficients sums the trigonometric polynomials. -/
@[simp]
theorem trigPoly_sum {ι : Type*} (s : Finset ι) (n : ℕ) (a b : ι → ℕ → ℝ) (θ : ℝ) :
    trigPoly n (∑ i ∈ s, a i) (∑ i ∈ s, b i) θ = ∑ i ∈ s, trigPoly n (a i) (b i) θ := by
  simp only [trigPoly_def, Finset.sum_apply, sum_mul, ← sum_add_distrib]
  exact sum_comm

/-- The trigonometric polynomial whose only frequency is `k ≤ n`. -/
theorem trigPoly_single {n k : ℕ} (hk : k ≤ n) (x y θ : ℝ) :
    trigPoly n (Pi.single k x) (Pi.single k y) θ = x * cos (k * θ) + y * sin (k * θ) := by
  rw [trigPoly_def, sum_eq_single_of_mem k (by simpa [Nat.lt_succ_iff] using hk)
    fun i _ hi ↦ by simp [hi]]
  simp

/-- A trigonometric polynomial of degree at most `n` has degree at most `m` for every `m ≥ n`. -/
theorem exists_trigPoly_eq_of_le {n m : ℕ} (hnm : n ≤ m) (a b : ℕ → ℝ) :
    ∃ a' b' : ℕ → ℝ, ∀ θ, trigPoly m a' b' θ = trigPoly n a b θ := by
  refine ⟨fun k ↦ if k ≤ n then a k else 0, fun k ↦ if k ≤ n then b k else 0, fun θ ↦ ?_⟩
  rw [trigPoly_eq_of_le hnm (fun k hk _ ↦ ite_eq_right hk.not_ge)
    (fun k hk _ ↦ ite_eq_right hk.not_ge), trigPoly_def, trigPoly_def]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [ite_eq_left (mem_range_succ_iff.1 hk), ite_eq_left (mem_range_succ_iff.1 hk)]

/-- A trigonometric polynomial is bounded by the sum of the absolute values of its
coefficients. -/
theorem abs_trigPoly_le (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    |trigPoly n a b θ| ≤ ∑ k ∈ range (n + 1), (|a k| + |b k|) := by
  rw [trigPoly_def]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ ↦ (abs_add_le _ _).trans ?_)
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _))
    (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _))

/-- A trigonometric polynomial is `2π`-periodic. -/
theorem periodic_trigPoly (n : ℕ) (a b : ℕ → ℝ) :
    Function.Periodic (trigPoly n a b) (2 * π) := fun θ ↦ by
  rw [trigPoly_def, trigPoly_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, cos_add_nat_mul_two_pi, sin_add_nat_mul_two_pi]

/-- A trigonometric polynomial without sine terms is a cosine polynomial. -/
@[simp]
theorem trigPoly_zero_right (n : ℕ) (a : ℕ → ℝ) (θ : ℝ) :
    trigPoly n a 0 θ = cosinePolynomial n a θ := by
  simp [trigPoly_def, cosinePolynomial_def]

/-- The derivative of `∑_{k ≤ n} (a k cos kθ + b k sin kθ)` is
`∑_{k ≤ n} (k b k cos kθ - k a k sin kθ)`. -/
theorem hasDerivAt_trigPoly (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    HasDerivAt (trigPoly n a b) (trigPoly n (fun k ↦ k * b k) (fun k ↦ -(k * a k)) θ) θ := by
  rw [funext (trigPoly_def n a b), trigPoly_def]
  refine HasDerivAt.fun_sum fun k _ ↦ ?_
  have hk : HasDerivAt (fun y : ℝ ↦ k * y) k θ := by
    simpa using (hasDerivAt_id' θ).const_mul (k : ℝ)
  convert (hk.cos.const_mul (a k)).add (hk.sin.const_mul (b k)) using 1
  ring

/-- The derivative of a trigonometric polynomial, as a trigonometric polynomial of the same
degree. -/
@[simp]
theorem deriv_trigPoly (n : ℕ) (a b : ℕ → ℝ) :
    deriv (trigPoly n a b) = trigPoly n (fun k ↦ k * b k) (fun k ↦ -(k * a k)) :=
  funext fun θ ↦ (hasDerivAt_trigPoly n a b θ).deriv

/-- A trigonometric polynomial is differentiable. -/
@[fun_prop]
theorem differentiable_trigPoly (n : ℕ) (a b : ℕ → ℝ) : Differentiable ℝ (trigPoly n a b) :=
  fun θ ↦ (hasDerivAt_trigPoly n a b θ).differentiableAt

/-- A trigonometric polynomial is continuous. -/
@[fun_prop]
theorem continuous_trigPoly (n : ℕ) (a b : ℕ → ℝ) : Continuous (trigPoly n a b) :=
  (differentiable_trigPoly n a b).continuous

/-- A trigonometric polynomial is smooth. -/
@[fun_prop]
theorem contDiff_trigPoly (n : ℕ) (a b : ℕ → ℝ) {m : WithTop ℕ∞} :
    ContDiff ℝ m (trigPoly n a b) := by
  rw [funext (trigPoly_def n a b)]
  fun_prop

/-- The translate `θ ↦ t(x + θ)` of a trigonometric polynomial `t` is a trigonometric polynomial of
the same degree. -/
theorem trigPoly_apply_add (n : ℕ) (a b : ℕ → ℝ) (x θ : ℝ) :
    trigPoly n a b (x + θ) =
      trigPoly n (fun k ↦ a k * cos (k * x) + b k * sin (k * x))
        (fun k ↦ b k * cos (k * x) - a k * sin (k * x)) θ := by
  rw [trigPoly_def, trigPoly_def]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_add, cos_add, sin_add]
  ring

/-- The odd part `(t(θ) - t(-θ)) / 2` of a trigonometric polynomial `t` is its sine part. -/
theorem trigPoly_sub_trigPoly_neg (n : ℕ) (a b : ℕ → ℝ) (θ : ℝ) :
    trigPoly n a b θ - trigPoly n a b (-θ) = 2 * trigPoly n 0 b θ := by
  rw [trigPoly_def, trigPoly_def, trigPoly_def, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [mul_neg, cos_neg, sin_neg, Pi.zero_apply]
  ring

/-- The sine polynomial `∑_{k ≤ n} b k sin kθ` is `sin θ` times the value at `cos θ` of the
polynomial `∑_{k < n} b (k + 1) U k`. -/
theorem eval_cos_sum_U_mul_sin (n : ℕ) (b : ℕ → ℝ) (θ : ℝ) :
    (∑ k ∈ range n, Polynomial.C (b (k + 1)) * Polynomial.Chebyshev.U ℝ k).eval (cos θ) * sin θ =
      trigPoly n 0 b θ := by
  rw [Polynomial.eval_finsetSum, sum_mul, trigPoly_def, sum_range_succ']
  simp [mul_assoc, Polynomial.Chebyshev.U_real_cos]

/-- In the variable `x = cos θ`, the Chebyshev projection of degree `n` of a real function is the
cosine polynomial whose coefficients are the Chebyshev coefficients. -/
theorem chebyshevProj_cos (f : ℝ → ℝ) (n : ℕ) (θ : ℝ) :
    chebyshevProj f n (cos θ) = cosinePolynomial n (chebyshevCoeff f) θ := by
  simp [chebyshevProj_def, cosinePolynomial_def, Polynomial.Chebyshev.T_real_cos, mul_comm]

end TauCeti

/-- If `p` has degree at most `n`, then `θ ↦ p(cos θ)` is the cosine polynomial of degree at most
`n` whose coefficients are the Chebyshev coefficients of `p`. -/
theorem Polynomial.eval_cos_eq_cosinePolynomial {n : ℕ} {p : Polynomial ℝ}
    (hp : p.natDegree ≤ n) (θ : ℝ) :
    p.eval (cos θ) =
      TauCeti.cosinePolynomial n (TauCeti.chebyshevCoeff fun x ↦ p.eval x) θ := by
  rw [← TauCeti.chebyshevProj_cos,
    TauCeti.chebyshevProj_eval_of_degree_le n (natDegree_le_iff_degree_le.mp hp)]
