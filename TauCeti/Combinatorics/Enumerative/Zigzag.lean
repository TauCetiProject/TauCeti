/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.Combinatorics.Enumerative.ExponentialFormula
import Mathlib.RingTheory.PowerSeries.Inverse
import TauCeti.RingTheory.PowerSeries.Derivative
import TauCeti.RingTheory.PowerSeries.Trigonometric

/-!
# The Euler zigzag numbers

The Euler zigzag numbers `E₀, E₁, E₂, … = 1, 1, 1, 2, 5, 16, 61, 272, 1385, …` (OEIS A000111)
are defined by `E₀ = E₁ = 1` and the odd-index recursion
`E_{n+1} = ∑_{1 ≤ j ≤ n, j odd} (n choose j) E_j E_{n-j}` for `n ≥ 1`. The even-index terms
`E_{2n}` are the secant numbers and the odd-index terms `E_{2n+1}` the tangent numbers. By André's
theorem, `TauCeti.card_filter_isAlternating_eq_zigzag` in
`TauCeti.Combinatorics.Enumerative.Descent.Andre`, `Eₙ` counts the alternating permutations of `n`
letters.

The classical signed Euler numbers `𝐄ₙ` of DLMF §24.2(ii), with
`2eᵗ/(e^{2t} + 1) = ∑ 𝐄ₙ tⁿ/n!`, are `𝐄_{2n} = (-1)ⁿ E_{2n}` and `𝐄_{2n+1} = 0`; they are
`TauCeti.eulerNumber`. The two conventions differ: `𝐄₂ = -1` while `E₂ = 1`.

Over a commutative `ℚ`-algebra `A`, the exponential generating function `y = ∑ Eₙ Xⁿ/n!` is
`sec X + tan X` as a formal power series: its even part `∑ E_{2n} X^{2n}/(2n)!` is the inverse of
`cos X` and its odd part `∑ E_{2n+1} X^{2n+1}/(2n+1)!` is `sin X / cos X`. Equivalently `y` solves
`2y′ = y² + 1`, which on coefficients is Stanley's symmetric recursion
`2E_{n+1} = ∑_{k=0}^n (n choose k) E_k E_{n-k}` for `n ≥ 1`. No convergence is involved.

## Main definitions

* `TauCeti.zigzag`: the Euler zigzag numbers, by the odd-index recursion.
* `TauCeti.eulerNumber`: the signed Euler numbers of DLMF.

## Main results

* `TauCeti.zigzag_succ`: the odd-index recursion.
* `TauCeti.derivative_egf_zigzag`: `y′ = O y + 1`, with `O` the odd part of `y`.
* `TauCeti.derivative_egf_odd_zigzag`, `TauCeti.derivative_egf_even_zigzag`: the odd part `O`
  and the even part `E` of `y` solve `O′ = 1 + O²` and `E′ = O E`.
* `TauCeti.egf_even_zigzag_mul_cos`, `TauCeti.egf_odd_zigzag_mul_cos`: `E cos X = 1` and
  `O cos X = sin X`, so `E = sec X` and `O = tan X`.
* `TauCeti.egf_zigzag_mul_cos`: `y cos X = 1 + sin X`.
* `TauCeti.two_mul_derivative_egf_zigzag`: `2y′ = y² + 1`.
* `TauCeti.derivative_derivative_egf_zigzag`: `y′′ = y′ y`.
* `TauCeti.two_mul_zigzag_succ`: `2E_{n+1} = ∑_{k=0}^n (n choose k) E_k E_{n-k}` for `n ≥ 1`.
* `TauCeti.zigzag_eq_sum_even`: `E_n = ∑_{k < n, k even} (-1)^⌊(n-1-k)/2⌋ (n choose k) E_k` for
  `n ≥ 1`.
* `TauCeti.egf_eulerNumber_mul_exp_add_rescale_neg_one_exp`,
  `TauCeti.egf_eulerNumber_mul_rescale_two_exp_add_one`:
  `∑ 𝐄ₙ Xⁿ/n! = 2/(eˣ + e⁻ˣ) = 2eˣ/(e^{2X} + 1)`.
* `TauCeti.neg_one_pow_mul_eulerNumber_two_mul_pos`: `(-1)ⁿ 𝐄_{2n} > 0`.

## References

* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, second edition, Cambridge University Press,
  2012, Section 1.6.1, Proposition 1.6.1 and the note following its proof, pp. 54–55.
* NIST Digital Library of Mathematical Functions, §24.2(ii), (24.2.6) and (24.2.7).
-/

public section

namespace TauCeti

open Finset PowerSeries

/-! ### The zigzag numbers -/

/-- The Euler zigzag numbers `1, 1, 1, 2, 5, 16, 61, 272, …`: `E₀ = E₁ = 1` and
`E_{n+1} = ∑_{1 ≤ j ≤ n, j odd} (n choose j) E_j E_{n-j}` for `n ≥ 1`
(see `TauCeti.zigzag_succ`). The terms `E_{2n}` are the secant numbers and the terms `E_{2n+1}`
the tangent numbers. -/
def zigzag : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => ∑ j : Fin (n + 2),
      if Odd (j : ℕ) then (n + 1).choose j * zigzag j * zigzag (n + 1 - j) else 0

@[simp]
theorem zigzag_zero : zigzag 0 = 1 := by
  simp [zigzag]

@[simp]
theorem zigzag_one : zigzag 1 = 1 := by
  simp [zigzag]

/-- **The odd-index recursion** of the zigzag numbers: for `n ≠ 0`,
`E_{n+1} = ∑_{j ≤ n, j odd} (n choose j) E_j E_{n-j}`. -/
theorem zigzag_succ {n : ℕ} (hn : n ≠ 0) :
    zigzag (n + 1) =
      ∑ j ∈ range (n + 1) with Odd j, n.choose j * zigzag j * zigzag (n - j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rw [zigzag, sum_filter, ← Fin.sum_univ_eq_sum_range]

/-- The zigzag numbers are positive. -/
theorem zigzag_pos (n : ℕ) : 0 < zigzag n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp
    · simp
    · rw [zigzag_succ n.succ_ne_zero]
      refine sum_pos (fun j hj => ?_) ⟨1, by simp⟩
      have hj' : j ≤ n + 1 := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hj).1)
      exact Nat.mul_pos (Nat.mul_pos (Nat.choose_pos hj') (ih j (by omega))) (ih _ (by omega))

/-! ### Odd and even parts of the exponential generating function -/

/-- For `k ≤ n`, a product of an odd-supported term at `k` and an even-supported term at `n - k`
vanishes unless `n` is odd. -/
private theorem ite_odd_mul_ite_even_sub {M : Type*} [MulZeroClass M] {n k : ℕ} (hk : k ≤ n)
    (a b : M) :
    (if Odd k then a else 0) * (if Even (n - k) then b else 0) =
      if Odd n then (if Odd k then a * b else 0) else 0 := by
  by_cases hkp : Odd k <;> by_cases hnp : Odd n <;>
    simp_all [Nat.even_sub hk, ← Nat.not_odd_iff_even]

/-- For `k ≤ n`, a product of odd-supported terms at `k` and at `n - k` vanishes unless `n` is
even. -/
private theorem ite_odd_mul_ite_odd_sub {M : Type*} [MulZeroClass M] {n k : ℕ} (hk : k ≤ n)
    (a b : M) :
    (if Odd k then a else 0) * (if Odd (n - k) then b else 0) =
      if Even n then (if Odd k then a * b else 0) else 0 := by
  by_cases hkp : Odd k <;> by_cases hnp : Even n <;>
    simp_all [Nat.odd_sub hk, ← Nat.not_odd_iff_even]

section Parity

variable {A : Type*} [Semiring A]

/-- A binomial convolution of the odd part of the zigzag numbers with a parity part `b`, whose
terms factor as the odd-index terms guarded by a predicate `p n`, is supported on `p` and given
there by the odd-index recursion. -/
private theorem hurwitzMul_odd_of_ite (p : ℕ → Prop) [DecidablePred p] (b : ℕ → A) (n : ℕ)
    (hb : ∀ k ≤ n, (if Odd k then (zigzag k : A) else 0) * b (n - k) =
      if p n then (if Odd k then (zigzag k : A) * zigzag (n - k) else 0) else 0) :
    hurwitzMul (fun k => if Odd k then (zigzag k : A) else 0) b n =
      if p n then
        ((∑ j ∈ range (n + 1) with Odd j, n.choose j * zigzag j * zigzag (n - j) : ℕ) : A)
      else 0 := by
  rw [hurwitzMul_def]
  split_ifs with hn
  · push_cast
    rw [sum_filter]
    refine sum_congr rfl fun k hk => ?_
    rw [hb k (Nat.lt_succ_iff.mp (mem_range.mp hk)), ite_eq_left hn, nsmul_eq_mul, mul_ite,
      mul_zero, mul_assoc]
  · refine sum_eq_zero fun k hk => ?_
    rw [hb k (Nat.lt_succ_iff.mp (mem_range.mp hk)), ite_eq_right hn, smul_zero]

/-- The binomial convolution of the odd part of the zigzag numbers with their even part is
supported on odd indices, where it is given by the odd-index recursion. -/
private theorem hurwitzMul_odd_even (n : ℕ) :
    hurwitzMul (fun k => if Odd k then (zigzag k : A) else 0)
        (fun k => if Even k then (zigzag k : A) else 0) n =
      if Odd n then
        ((∑ j ∈ range (n + 1) with Odd j, n.choose j * zigzag j * zigzag (n - j) : ℕ) : A)
      else 0 :=
  hurwitzMul_odd_of_ite _ _ n fun _ hk => ite_odd_mul_ite_even_sub hk _ _

/-- The binomial convolution of the odd part of the zigzag numbers with itself is supported on
even indices, where it is given by the odd-index recursion. -/
private theorem hurwitzMul_odd_odd (n : ℕ) :
    hurwitzMul (fun k => if Odd k then (zigzag k : A) else 0)
        (fun k => if Odd k then (zigzag k : A) else 0) n =
      if Even n then
        ((∑ j ∈ range (n + 1) with Odd j, n.choose j * zigzag j * zigzag (n - j) : ℕ) : A)
      else 0 :=
  hurwitzMul_odd_of_ite _ _ n fun _ hk => ite_odd_mul_ite_odd_sub hk _ _

/-- The exponential generating function of the zigzag numbers is the sum of its even part
`∑ E_{2n} X^{2n}/(2n)!` and its odd part `∑ E_{2n+1} X^{2n+1}/(2n+1)!`. -/
theorem egf_even_zigzag_add_egf_odd_zigzag [Algebra ℚ A] :
    egf (fun n => if Even n then (zigzag n : A) else 0) +
        egf (fun n => if Odd n then (zigzag n : A) else 0) =
      egf fun n => (zigzag n : A) := by
  rw [← egf_add]
  congr 1
  funext n
  by_cases hn : Even n <;> simp [hn, ← Nat.not_even_iff_odd]

end Parity

section Derivative

variable {A : Type*} [CommSemiring A] [Algebra ℚ A]

/-- **The odd-index recursion, formally.** The exponential generating function `y` of the zigzag
numbers satisfies `y′ = O y + 1`, where `O` is the odd part of `y`. -/
theorem derivative_egf_zigzag :
    d⁄dX (egf fun n => (zigzag n : A)) =
      egf (fun n => if Odd n then (zigzag n : A) else 0) * egf (fun n => (zigzag n : A)) + 1 := by
  rw [derivative_egf, egf_mul_egf]
  ext n
  rw [coeff_egf, map_add, coeff_egf, coeff_one, hurwitzMul_def]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ite_eq_right hn, add_zero, zigzag_succ hn, sum_filter]
    push_cast
    congr 1
    refine sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [nsmul_eq_mul, mul_assoc]

/-- **The tangent equation.** The odd part `O = ∑ E_{2n+1} X^{2n+1}/(2n+1)!` of the exponential
generating function of the zigzag numbers satisfies `O′ = 1 + O²`. -/
theorem derivative_egf_odd_zigzag :
    d⁄dX (egf fun n => if Odd n then (zigzag n : A) else 0) =
      1 + egf (fun n => if Odd n then (zigzag n : A) else 0) ^ 2 := by
  rw [derivative_egf, sq, egf_mul_egf]
  ext n
  rw [coeff_egf, map_add, coeff_egf, coeff_one, hurwitzMul_odd_odd, mul_ite, mul_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [filter_singleton]
  · rw [ite_eq_right hn, zero_add, ← zigzag_succ hn]
    simp [Nat.odd_add_one]

/-- **The secant equation.** The even part `E = ∑ E_{2n} X^{2n}/(2n)!` and the odd part
`O = ∑ E_{2n+1} X^{2n+1}/(2n+1)!` of the exponential generating function of the zigzag numbers
satisfy `E′ = O E`. -/
theorem derivative_egf_even_zigzag :
    d⁄dX (egf fun n => if Even n then (zigzag n : A) else 0) =
      egf (fun n => if Odd n then (zigzag n : A) else 0) *
        egf (fun n => if Even n then (zigzag n : A) else 0) := by
  rw [derivative_egf, egf_mul_egf]
  ext n
  rw [coeff_egf, coeff_egf, hurwitzMul_odd_even, mul_ite, mul_zero]
  by_cases hn : Odd n
  · rw [ite_eq_left hn, ← zigzag_succ (by rintro rfl; simp at hn)]
    simp [hn]
  · simp [Nat.even_add_one, Nat.not_odd_iff_even.mp hn, hn]

end Derivative

/-! ### The secant and tangent series -/

section Trigonometric

variable {A : Type*} [CommRing A] [Algebra ℚ A]

/-- **The tangent series.** The odd part `O = ∑ E_{2n+1} X^{2n+1}/(2n+1)!` of the exponential
generating function of the zigzag numbers satisfies `O cos X = sin X`, so `O = tan X`. -/
theorem egf_odd_zigzag_mul_cos :
    egf (fun n => if Odd n then (zigzag n : A) else 0) * cos A = sin A := by
  have : HasUniqueDiv A := .of_module_rat A
  set O := egf fun n => if Odd n then (zigzag n : A) else 0
  -- `v = O cos X - sin X` solves `v′ = O v` with `v(0) = 0`, so it vanishes.
  refine sub_eq_zero.mp (eq_of_mul_derivative_eq_mul (u := 1) (w := O) (Q := 0) (by simp)
    (by simp [O]) ?_ (by simp))
  rw [one_mul, map_sub, Derivation.leibniz, derivative_egf_odd_zigzag, derivative_cos,
    derivative_sin, smul_eq_mul, smul_eq_mul]
  ring

/-- **The secant series.** The even part `E = ∑ E_{2n} X^{2n}/(2n)!` of the exponential
generating function of the zigzag numbers satisfies `E cos X = 1`, so `E = sec X`. -/
theorem egf_even_zigzag_mul_cos :
    egf (fun n => if Even n then (zigzag n : A) else 0) * cos A = 1 := by
  have : HasUniqueDiv A := .of_module_rat A
  -- `E cos X` has derivative `E (O cos X - sin X) = 0` and constant coefficient `1`.
  refine derivative.ext ?_ (by simp)
  rw [Derivation.leibniz, derivative_egf_even_zigzag, derivative_cos, smul_eq_mul, smul_eq_mul,
    derivative_one]
  linear_combination
    (egf fun n => if Even n then (zigzag n : A) else 0) * egf_odd_zigzag_mul_cos (A := A)

/-- **The exponential generating function of the zigzag numbers** is `sec X + tan X`:
`(∑ Eₙ Xⁿ/n!) cos X = 1 + sin X`. -/
theorem egf_zigzag_mul_cos : (egf fun n => (zigzag n : A)) * cos A = 1 + sin A := by
  rw [← egf_even_zigzag_add_egf_odd_zigzag, add_mul, egf_even_zigzag_mul_cos,
    egf_odd_zigzag_mul_cos]

/-- `sec² X - tan² X = 1`: the even part `E` and the odd part `O` of the exponential generating
function of the zigzag numbers satisfy `E² - O² = 1`. -/
theorem egf_even_zigzag_sq_sub_egf_odd_zigzag_sq :
    egf (fun n => if Even n then (zigzag n : A) else 0) ^ 2 -
        egf (fun n => if Odd n then (zigzag n : A) else 0) ^ 2 = 1 := by
  have hcos : IsUnit (cos A ^ 2) := (isUnit_iff_constantCoeff.mpr (by simp)).pow 2
  refine hcos.mul_left_injective ?_
  dsimp only
  rw [one_mul, sub_mul, ← mul_pow, ← mul_pow, egf_even_zigzag_mul_cos, egf_odd_zigzag_mul_cos,
    one_pow, ← cos_sq_add_sin_sq]
  ring

/-- **The Riccati equation of `sec X + tan X`.** The exponential generating function `y` of the
zigzag numbers satisfies `2y′ = y² + 1`. -/
theorem two_mul_derivative_egf_zigzag :
    2 * d⁄dX (egf fun n => (zigzag n : A)) = (egf fun n => (zigzag n : A)) ^ 2 + 1 := by
  rw [derivative_egf_zigzag, ← egf_even_zigzag_add_egf_odd_zigzag]
  linear_combination (-1 : A⟦X⟧) * egf_even_zigzag_sq_sub_egf_odd_zigzag_sq (A := A)

/-- The exponential generating function `y` of the zigzag numbers satisfies `y′′ = y′ y`, the
derivative of its Riccati equation. -/
theorem derivative_derivative_egf_zigzag :
    d⁄dX (d⁄dX (egf fun n => (zigzag n : A))) =
      d⁄dX (egf fun n => (zigzag n : A)) * egf fun n => (zigzag n : A) := by
  rw [derivative_egf_zigzag, map_add, derivative_one, Derivation.leibniz,
    derivative_egf_odd_zigzag, derivative_egf_zigzag, ← egf_even_zigzag_add_egf_odd_zigzag,
    smul_eq_mul, smul_eq_mul]
  linear_combination (-egf fun n => if Odd n then (zigzag n : A) else 0) *
    egf_even_zigzag_sq_sub_egf_odd_zigzag_sq (A := A)

end Trigonometric

/-- **Stanley's symmetric recursion** for the zigzag numbers: for `n ≠ 0`,
`2E_{n+1} = ∑_{k=0}^n (n choose k) E_k E_{n-k}`. -/
theorem two_mul_zigzag_succ {n : ℕ} (hn : n ≠ 0) :
    2 * zigzag (n + 1) = ∑ k ∈ range (n + 1), n.choose k * zigzag k * zigzag (n - k) := by
  have h := congrArg (fun f => (n.factorial : ℚ) * coeff n f)
    (two_mul_derivative_egf_zigzag (A := ℚ))
  simp only [two_mul, derivative_egf, ← egf_add, sq, egf_mul_egf, map_add,
    factorial_mul_coeff_egf, coeff_one, hn, ↓reduceIte, add_zero, Pi.add_apply,
    hurwitzMul_def, nsmul_eq_mul] at h
  exact_mod_cast (two_mul _).trans (h.trans (sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm))

/-- **The zigzag numbers from those of even index**: for `n ≠ 0`,
`E_n = ∑_{k < n, k even} (-1)^⌊(n-1-k)/2⌋ (n choose k) E_k`. In terms of
exponential generating functions, `sec X + tan X = 1 + sec X (1 - cos X + sin X)`. -/
theorem zigzag_eq_sum_even {n : ℕ} (hn : n ≠ 0) :
    (zigzag n : ℤ) =
      ∑ k ∈ range n with Even k, (-1 : ℤ) ^ ((n - 1 - k) / 2) * n.choose k * zigzag k := by
  have hsub : 1 - cos ℚ + sin ℚ = egf fun m => if m = 0 then 0 else (-1) ^ ((m - 1) / 2) := by
    ext m
    simp only [cos_eq_egf, sin_eq_egf, map_add, map_sub, coeff_egf, coeff_one]
    rcases Nat.even_or_odd' m with ⟨j, rfl | rfl⟩
    · cases j with
      | zero => simp
      | succ j => simp [show (2 * (j + 1) - 1) / 2 = j by omega, pow_succ]
    · simp [show (2 * j + 1) / 2 = j by omega]
  have h : egf (fun n => (zigzag n : ℚ)) = 1 +
      egf (fun n => if Even n then (zigzag n : ℚ) else 0) *
        egf fun m => if m = 0 then 0 else (-1) ^ ((m - 1) / 2) := by
    rw [← hsub, ← egf_even_zigzag_add_egf_odd_zigzag]
    linear_combination (1 - egf fun n => if Odd n then (zigzag n : ℚ) else 0) *
      egf_even_zigzag_mul_cos (A := ℚ) +
      (egf fun n => if Even n then (zigzag n : ℚ) else 0) * egf_odd_zigzag_mul_cos (A := ℚ)
  have h' := congrArg (fun f => (n.factorial : ℚ) * coeff n f) h
  simp only [egf_mul_egf, map_add, factorial_mul_coeff_egf, coeff_one, hn, ↓reduceIte,
    mul_zero, zero_add, hurwitzMul_def, sum_range_succ, Nat.sub_self, smul_zero, add_zero] at h'
  rw [← Int.cast_inj (α := ℚ), Int.cast_natCast, h', sum_filter, Int.cast_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [ite_eq_right (Nat.sub_ne_zero_of_lt (mem_range.1 hk)), Nat.sub_right_comm, nsmul_eq_mul]
  split_ifs
  · push_cast
    ring
  · simp

/-! ### The signed Euler numbers -/

/-- The signed Euler numbers `𝐄ₙ` of DLMF §24.2(ii), with
`2eᵗ/(e^{2t} + 1) = ∑ 𝐄ₙ tⁿ/n!`: `𝐄_{2n} = (-1)ⁿ E_{2n}` and `𝐄_{2n+1} = 0`, in terms of the
zigzag numbers `Eₙ`. -/
def eulerNumber (n : ℕ) : ℤ :=
  if Even n then (-1) ^ (n / 2) * zigzag n else 0

/-- The signed Euler number of an even index: `𝐄_{2n} = (-1)ⁿ E_{2n}`. -/
@[simp]
theorem eulerNumber_two_mul (n : ℕ) : eulerNumber (2 * n) = (-1) ^ n * zigzag (2 * n) := by
  simp [eulerNumber]

/-- The signed Euler number of index `0` is `1`. -/
@[simp]
theorem eulerNumber_zero : eulerNumber 0 = 1 := by
  simp [eulerNumber]

/-- The signed Euler numbers of odd index vanish: `𝐄_{2n+1} = 0`. -/
theorem eulerNumber_of_odd {n : ℕ} (hn : Odd n) : eulerNumber n = 0 := by
  simp [eulerNumber, ← Nat.not_odd_iff_even, hn]

/-- The signed Euler numbers of odd index vanish: `𝐄_{2n+1} = 0`. -/
@[simp]
theorem eulerNumber_two_mul_add_one (n : ℕ) : eulerNumber (2 * n + 1) = 0 :=
  eulerNumber_of_odd (odd_two_mul_add_one n)

/-- The cast of a signed Euler number to a ring. -/
theorem cast_eulerNumber {A : Type*} [Ring A] (n : ℕ) :
    (eulerNumber n : A) = if Even n then (-1) ^ (n / 2) * (zigzag n : A) else 0 := by
  rw [eulerNumber]
  split_ifs <;> simp

/-- The terms of the binomial convolution of the signed Euler numbers with the coefficients
`2, 0, 2, 0, …` of `exp X + exp (-X)` are `2 (-1)^{n/2}` times those of the convolution of the
secant numbers with the coefficients of `cos X`. -/
private theorem eulerNumber_mul_ite_even_sub {A : Type*} [CommRing A] {n k : ℕ} (hk : k ≤ n) :
    (eulerNumber k : A) * (if Even (n - k) then 2 else 0) =
      2 * (-1) ^ (n / 2) * ((if Even k then (zigzag k : A) else 0) *
        (if Even (n - k) then (-1) ^ ((n - k) / 2) else 0)) := by
  rw [cast_eulerNumber]
  by_cases hke : Even k
  · by_cases hnk : Even (n - k)
    · obtain ⟨j, rfl⟩ := even_iff_two_dvd.mp hke
      obtain ⟨i, hi⟩ := even_iff_two_dvd.mp hnk
      obtain rfl : n = 2 * (j + i) := by omega
      simp only [hi, even_two_mul, ↓reduceIte, Nat.mul_div_cancel_left _ two_pos]
      linear_combination (-2 * (-1) ^ j * (zigzag (2 * j) : A)) *
        ((even_two_mul i).neg_one_pow : (-1 : A) ^ (2 * i) = 1)
    · simp [hnk]
  · simp [hke]

/-- **The signed Euler numbers** are the coefficients of `sech X` (DLMF (24.2.6)):
`(∑ 𝐄ₙ Xⁿ/n!) (exp X + exp (-X)) = 2`. -/
theorem egf_eulerNumber_mul_exp_add_rescale_neg_one_exp {A : Type*} [CommRing A]
    [Algebra ℚ A] :
    egf (fun n => (eulerNumber n : A)) * (exp A + rescale (-1) (exp A)) = 2 := by
  -- The secant series is the inverse of `cos X`: its convolution with `cos` is `1, 0, 0, …`.
  have hsec := egf_even_zigzag_mul_cos (A := A)
  rw [cos_eq_egf, egf_mul_egf] at hsec
  rw [exp_add_rescale_neg_one_exp_eq_egf, egf_mul_egf]
  ext n
  have hconv := congrArg (fun f => (n.factorial : A) * coeff n f) hsec
  simp only [factorial_mul_coeff_egf, coeff_one, hurwitzMul_def, nsmul_eq_mul] at hconv
  rw [coeff_egf, hurwitzMul_def]
  simp_rw [nsmul_eq_mul]
  rw [sum_congr rfl fun k hk => by
    rw [eulerNumber_mul_ite_even_sub (Nat.lt_succ_iff.mp (mem_range.mp hk)), mul_left_comm],
    ← mul_sum, hconv, show (2 : A⟦X⟧) = C 2 from (map_ofNat C 2).symm, coeff_C]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [hn]

/-- **The signed Euler numbers**, in the form of DLMF (24.2.6): `∑ 𝐄ₙ Xⁿ/n!` is
`2eˣ/(e^{2X} + 1)`, that is `(∑ 𝐄ₙ Xⁿ/n!) (exp (2X) + 1) = 2 exp X`. -/
theorem egf_eulerNumber_mul_rescale_two_exp_add_one {A : Type*} [CommRing A] [Algebra ℚ A] :
    egf (fun n => (eulerNumber n : A)) * (rescale 2 (exp A) + 1) = 2 * exp A := by
  have h : exp A * (exp A + rescale (-1) (exp A)) = rescale 2 (exp A) + 1 := by
    rw [mul_add, ← sq, exp_pow_eq_rescale_exp, Nat.cast_ofNat]
    congr 1
    exact exp_mul_exp_neg_eq_one
  rw [← h, mul_left_comm, egf_eulerNumber_mul_exp_add_rescale_neg_one_exp, mul_comm]

/-- **Sign of the signed Euler numbers** (DLMF (24.2.7)): `(-1)ⁿ 𝐄_{2n} > 0`. -/
theorem neg_one_pow_mul_eulerNumber_two_mul_pos (n : ℕ) :
    0 < (-1) ^ n * eulerNumber (2 * n) := by
  rw [eulerNumber_two_mul, ← mul_assoc, ← mul_pow]
  simpa using zigzag_pos (2 * n)

/-! ### Examples -/

/-- The first zigzag numbers. -/
example : (List.range 9).map zigzag = [1, 1, 1, 2, 5, 16, 61, 272, 1385] := by
  simp [zigzag_succ, sum_filter, sum_range_succ, List.range_succ, Nat.choose, Nat.odd_iff]

/-- The signed Euler number `𝐄₂` is `-1`, while the zigzag number `E₂` is `1`. -/
example : eulerNumber 2 = -1 ∧ zigzag 2 = 1 := by
  simp [eulerNumber, zigzag_succ, sum_filter, sum_range_succ, Nat.odd_iff]

end TauCeti
