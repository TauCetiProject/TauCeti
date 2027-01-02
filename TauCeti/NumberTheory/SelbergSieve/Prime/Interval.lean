/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk, OpenAI Codex
-/
module

public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.NumberTheory.Primorial
public import Mathlib.NumberTheory.SelbergSieve
public import TauCeti.NumberTheory.SelbergSieve.Level
import TauCeti.Data.Nat.Interval
import TauCeti.NumberTheory.PrimeCounting
import TauCeti.NumberTheory.SelbergSieve.UnitWeight

/-!
# The prime-interval sieve and its remainder

Sift the positive integers in the half-open interval `(x, x + y]` by primes at most `z`.
Their local density is `1 / d`: this is the unit-weight sieve `BoundingSieve.unitWeight` of the
interval. For `0 ≤ x` and `0 ≤ y`, the multiple count is a difference of floors and the remainder
has absolute value less than one, uniformly in the interval's position and in every natural
index. Primes lost by sifting are counted by `π(⌊z⌋₊)`.

These are the interval-counting inputs to the classical Selberg prime-interval upper bound.
The uniform remainder bound also shows that the sieves of intervals `(a(t), a(t) + t]` of varying
length `t`, with `a(t) ≥ 0`, form a family of level of distribution one
(`TauCeti.hasSieveLevel_primeInterval`).

The construction and prime comparison are adapted from
[Arend Mellendijk, PNT+, BrunTitchmarsh.lean]
(https://github.com/TauCetiProject/PrimeNumberTheoremAnd/blob/7c7892801a0937aa6925e531a5e2c105bd20690b/PrimeNumberTheoremAnd/BrunTitchmarsh.lean).
-/

public noncomputable section

open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

namespace BoundingSieve

/-- Sift the positive integers in `(x, x + y]` by primes at most `z`, with unit weights and local
density `1 / d` at the index `d`: the unit-weight sieve of the interval. -/
def primeInterval (x y z : ℝ) : BoundingSieve :=
  unitWeight (Ioc ⌊x⌋₊ ⌊x + y⌋₊) (primorial ⌊z⌋₊) (squarefree_primorial _) y

/-- The interval sieve is supported on the natural numbers between its floored endpoints. -/
@[simp]
theorem primeInterval_support (x y z : ℝ) :
    (primeInterval x y z).support = Ioc ⌊x⌋₊ ⌊x + y⌋₊ :=
  unitWeight_support _ _ _ _

/-- The interval sieve removes all primes at most its cutoff. -/
@[simp]
theorem primeInterval_prodPrimes (x y z : ℝ) :
    (primeInterval x y z).prodPrimes = primorial ⌊z⌋₊ :=
  unitWeight_prodPrimes _ _ _ _

/-- Every member of an interval sieve has unit weight. -/
@[simp]
theorem primeInterval_weights (x y z : ℝ) :
    (primeInterval x y z).weights = fun _ ↦ 1 :=
  unitWeight_weights _ _ _ _

/-- The main-term mass of an interval sieve is its interval length. -/
@[simp]
theorem primeInterval_totalMass (x y z : ℝ) :
    (primeInterval x y z).totalMass = y :=
  unitWeight_totalMass _ _ _ _

/-- The local density is the reciprocal of the natural index, including zero. -/
@[simp]
theorem primeInterval_nu_apply (x y z : ℝ) (d : ℕ) :
    (primeInterval x y z).nu d = (d : ℝ)⁻¹ := by
  rw [primeInterval, unitWeight_nu, reciprocalNu_apply]

/-- The multiple count for an interval sieve is an exact difference of integer quotients. -/
theorem multSum_primeInterval (x y z : ℝ) (d : ℕ) :
    (primeInterval x y z).multSum d = (⌊x + y⌋₊ / d - ⌊x⌋₊ / d : ℕ) := by
  simp only [multSum, primeInterval_support, primeInterval_weights, sum_boole, Nat.cast_inj]
  exact Nat.Ioc_filter_dvd_card _ _ _

/-- On intervals of nonnegative length, the remainder is a difference of floor errors. -/
theorem rem_primeInterval (x y z : ℝ) (hy : 0 ≤ y) (d : ℕ) :
    (primeInterval x y z).rem d =
      (⌊(x + y) / d⌋₊ : ℝ) - ⌊x / d⌋₊ - y / d := by
  rw [rem, multSum_primeInterval, primeInterval_nu_apply, primeInterval_totalMass, Nat.cast_sub
    (Nat.div_le_div_right (Nat.floor_mono (by linarith : x ≤ x + y)))]
  rw [Nat.floor_div_natCast, Nat.floor_div_natCast]
  simp [div_eq_mul_inv, mul_comm]

/-- The interval remainder is strictly less than one at every natural index. -/
theorem abs_rem_primeInterval_lt_one (x y z : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (d : ℕ) : |(primeInterval x y z).rem d| < 1 := by
  have hxy : 0 ≤ (x + y) / d := by positivity
  have hx' : 0 ≤ x / d := by positivity
  have h₁ := Nat.floor_le hxy
  have h₂ := Nat.lt_floor_add_one ((x + y) / d)
  have h₃ := Nat.floor_le hx'
  have h₄ := Nat.lt_floor_add_one (x / d)
  rw [rem_primeInterval x y z hy d, abs_lt]
  constructor <;> linarith [add_div x y (d : ℝ)]

/-- The sifted interval sum counts exactly the integers coprime to its prime product. -/
theorem siftedSum_primeInterval (x y z : ℝ) :
    (primeInterval x y z).siftedSum =
      (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (Nat.Coprime (primorial ⌊z⌋₊))).card : ℝ) :=
  siftedSum_unitWeight _ _ _ _

/-- A prime in the interval either survives sifting or is at most the sieving cutoff. -/
theorem filter_prime_subset_primeInterval_union (x y z : ℝ) :
    (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime ⊆
      (Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter (Nat.Coprime (primorial ⌊z⌋₊)) ∪
        Nat.primesLE ⌊z⌋₊ :=
  filter_prime_subset_filter_coprime_union _ fun _ hp h ↦ hp.dvd_primorial_iff.1 h

/-- Every prime in `(x, x + y]` survives the sieve except for primes at most `z`. -/
theorem card_primes_primeInterval_le (x y z : ℝ) :
    (((Ioc ⌊x⌋₊ ⌊x + y⌋₊).filter Nat.Prime).card : ℝ) ≤
      (primeInterval x y z).siftedSum + Nat.primeCounting ⌊z⌋₊ :=
  card_filter_prime_le_siftedSum_unitWeight_add _ _ _ fun _ hp h ↦ hp.dvd_primorial_iff.1 h

/-- The canonical prime-counting difference is bounded by the sifted interval and the
number of primes at most the sieving cutoff. -/
theorem primeCounting_sub_le_primeInterval (x y z : ℝ) :
    ((Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ) : ℝ) ≤
      (primeInterval x y z).siftedSum + Nat.primeCounting ⌊z⌋₊ := by
  have hcard := card_primes_primeInterval_le x y z
  rwa [← Icc_add_one_left_eq_Ioc, Nat.card_filter_Icc_prime,
    ← Nat.primeCounting_eq_primeCounting'_succ] at hcard

end BoundingSieve

namespace TauCeti

open BoundingSieve

/-- **The interval sieve has level one.** Sifting the integers of the interval `(a(x), a(x) + x]`
with unit weights, density `1 / d`, mass `x` and any prime cutoff `z(x)` gives a sieve family of
level one, provided the left endpoints satisfy `a(x) ≥ 0` for `x ≥ 2`: every remainder is less
than one, so the remainder mass below `x / (log x) ^ A` is at most `x / (log x) ^ A`. -/
theorem hasSieveLevel_primeInterval (a z : ℝ → ℝ) (ha : ∀ x : ℝ, 2 ≤ x → 0 ≤ a x) :
    HasSieveLevel (fun x ↦ primeInterval (a x) x (z x)) 1 :=
  HasSieveLevel.of_abs_rem_le (c := 1) (M := 1) one_pos
    (fun x hx ↦ by rw [primeInterval_totalMass]; linarith)
    (fun x hx d _ ↦ (abs_rem_primeInterval_lt_one _ _ _ (ha x hx) (by linarith) d).le)
    fun x _ ↦ by rw [primeInterval_totalMass, Real.rpow_one]

end TauCeti
