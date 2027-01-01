/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.QuantumInteger.Binomial
public import TauCeti.QuantumGroups.QuantumInteger.Factorial
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Tactic
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.QuantumGroups.QuantumInteger.Transcendental

/-!
# Signed symmetric Laurent Gaussian coefficients

`laurentQuantumBinomial n r` is the symmetric Gaussian coefficient in `ℤ[v, v⁻¹]`.
`signedLaurentQuantumBinomial m r` extends it to every integer upper argument by
`[-a choose r] = (-1)^r [a+r-1 choose r]`. These integral coefficients can be
specialized at every unit, including roots of unity where the quotient of quantum
factorials is undefined.

Evaluation recovers `quantumBinomial` over a field, with no genericity assumption.
At `v = 1`, the signed coefficients recover `Ring.choose` on integers. In particular,
negative weights are retained rather than being truncated to zero.

The identities of `[n choose r]_v` that hold over every field, such as invariance under
`v ↦ v⁻¹`, symmetry and the factorial formula, are deduced from those of
`TauCeti.quantumBinomial` by `TauCeti.eq_of_forall_laurentEval_int_eq`; the second Pascal rule
is the image of the defining one under `v ↦ v⁻¹`. The identities of the signed extension follow
from its product formula `[m choose r]_v [r]_v! = [m]_v [m-1]_v ⋯ [m-r+1]_v`, since `[r]_v! ≠ 0`
in the domain `ℤ[v, v⁻¹]`.

## Main results

* `TauCeti.laurentEval_laurentQuantumBinomial`: at a unit `u` of a field, `[n choose r]_v` takes the
  value `[n choose r]_u`.
* `RingHom.map_laurentEval_laurentQuantumBinomial`: a ring homomorphism `f` to a field sends the
  value of `[n choose r]_v` at a unit `u` of a ring to `[n choose r]_(f u)`.
* `TauCeti.isUnit_laurentQuantumBinomial_iff` and
  `TauCeti.isUnit_laurentEval_laurentQuantumBinomial_iff`: `[n choose r]`, in `v` or in `v^d` for
  an integer `d`, is a unit of `ℤ[v, v⁻¹]` exactly when `r = 0` or `r = n`.
* `TauCeti.laurentQuantumBinomial_succ_succ'`, `TauCeti.invert_laurentQuantumBinomial` and
  `TauCeti.laurentQuantumBinomial_symm`: the second Pascal rule, invariance under `v ↦ v⁻¹`, and
  the symmetry `[n choose n - r]_v = [n choose r]_v` for `r ≤ n`.
* `TauCeti.laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial`:
  `[n choose r]_v [r]_v! [n - r]_v! = [n]_v!` for `r ≤ n`.
* `TauCeti.laurentQuantumBinomial_mul_laurentQuantumBinomial_sub`:
  `[n choose s]_v [n - s choose r]_v = [r + s choose r]_v [n choose r + s]_v`.
* `TauCeti.signedLaurentQuantumBinomial_mul_laurentQuantumFactorial`: the product formula
  `[m choose r]_v [r]_v! = [m]_v [m-1]_v ⋯ [m-r+1]_v`, which determines `[m choose r]_v`.
* `TauCeti.signedLaurentQuantumBinomial_neg`: the reflection
  `[-m choose r]_v = (-1)^r [m + r - 1 choose r]_v` for every integer `m`.
* `TauCeti.signedLaurentQuantumBinomial_succ_succ_mul`: the absorption identity
  `[m + 1 choose r + 1]_v [r + 1]_v = [m + 1]_v [m choose r]_v` for every integer upper argument.
* `TauCeti.signedLaurentQuantumBinomial_succ_succ`: the Pascal rule for every integer upper
  argument.
* `TauCeti.laurentQuantumBinomial_mul_right`:
  `[m n choose n]_v = [m]_(v^n) [m n - 1 choose n - 1]_v` for `n ≠ 0`.
* `TauCeti.algebraMap_laurentEval_prod_laurentQuantumBinomial_eq_zero`: for `m, n ≠ 0`, the
  product `∏_{j < m} [(j + 1) n choose n]` in the parameter `v^d` is zero in an algebra over
  `ℤ[v, v⁻¹]` in which `[m]` in the parameter `v^(d n)` is zero.

The normalization and negative-upper-argument convention are those of G. Lusztig,
*Introduction to Quantum Groups*, Chapters 1 and 34. The symmetric normalization, with
`[n]_v = (v^n - v^(-n)) / (v - v⁻¹)` invariant under `v ↦ v⁻¹`, follows J. C. Jantzen,
*Lectures on Quantum Groups*, Chapter 0.
-/

public section

noncomputable section

open Finset LaurentPolynomial

namespace TauCeti

/-- The symmetric Laurent Gaussian `[n choose r]_v`, defined by the Pascal recurrence
with coefficients `v^(n-r)` and `v^(-(r+1))`. -/
def laurentQuantumBinomial : ℕ → ℕ → ℤ[T;T⁻¹]
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 =>
    T ((n : ℤ) - r) * laurentQuantumBinomial n r +
      T (-((r : ℤ) + 1)) * laurentQuantumBinomial n (r + 1)

/-- The zeroth Laurent Gaussian column is constantly one. -/
@[simp]
theorem laurentQuantumBinomial_zero_right (n : ℕ) : laurentQuantumBinomial n 0 = 1 := by
  cases n <;> rfl

/-- Positive entries of the zeroth row vanish. -/
theorem laurentQuantumBinomial_zero_succ (r : ℕ) :
    laurentQuantumBinomial 0 (r + 1) = 0 := (rfl)

/-- The defining symmetric Pascal recurrence, with integer exponents. -/
theorem laurentQuantumBinomial_succ_succ (n r : ℕ) :
    laurentQuantumBinomial (n + 1) (r + 1) =
      T ((n : ℤ) - r) * laurentQuantumBinomial n r +
        T (-((r : ℤ) + 1)) * laurentQuantumBinomial n (r + 1) := (rfl)

/-- Laurent Gaussian coefficients vanish above the diagonal. -/
@[simp]
theorem laurentQuantumBinomial_eq_zero_of_lt {n r : ℕ} (h : n < r) :
    laurentQuantumBinomial n r = 0 := by
  induction n generalizing r with
  | zero => cases r <;> simp_all [laurentQuantumBinomial_zero_succ]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r => simp [laurentQuantumBinomial_succ_succ, ih (by omega : n < r),
        ih (by omega : n < r + 1)]

/-- Diagonal Laurent Gaussian coefficients are one. -/
@[simp]
theorem laurentQuantumBinomial_self (n : ℕ) : laurentQuantumBinomial n n = 1 := by
  induction n with
  | zero => simp
  | succ n ih => simp [laurentQuantumBinomial_succ_succ, ih]

/-- The first Laurent Gaussian column is the Laurent quantum integer. -/
@[simp]
theorem laurentQuantumBinomial_one_right (n : ℕ) :
    laurentQuantumBinomial n 1 = laurentQuantumInteger n := by
  have key : ∀ n : ℕ, (T 1 - T (-1)) * laurentQuantumBinomial n 1 = T n - T (-(n : ℤ)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [laurentQuantumBinomial_succ_succ]
      simp only [Nat.cast_zero, sub_zero, laurentQuantumBinomial_zero_right, mul_one,
        zero_add]
      calc
        _ = (T 1 - T (-1)) * T (n : ℤ) +
            T (-1) * ((T 1 - T (-1)) * laurentQuantumBinomial n 1) := by ring
        _ = T ((n : ℤ) + 1) - T (-((n : ℤ) + 1)) := by
          rw [ih]
          simp only [sub_mul, mul_sub, ← T_add]
          ring_nf
  apply mul_left_cancel₀ (T_sub_T_ne_zero (by decide : (1 : ℤ) ≠ -1))
  rw [key, T_sub_T_neg_mul_laurentQuantumInteger]

/-- Specialization at an arbitrary field unit agrees with the field-valued Pascal
coefficients, even at roots of unity and at `±1`. -/
@[simp]
theorem laurentEval_laurentQuantumBinomial {K : Type*} [Field K] (u : Kˣ) (n r : ℕ) :
    laurentEval u (laurentQuantumBinomial n r) = quantumBinomial (u : K) n r := by
  induction n generalizing r with
  | zero => cases r <;> simp
  | succ n ih =>
    cases r with
    | zero => simp
    | succ r =>
      rw [laurentQuantumBinomial_succ_succ, quantumBinomial_succ_succ]
      simp only [map_add, map_mul, laurentEval_T, ih, Units.val_zpow_eq_zpow_val]
      rw [← Nat.cast_add_one, zpow_neg, zpow_natCast, inv_pow]
      by_cases h : r ≤ n
      · rw [← Nat.cast_sub h, zpow_natCast]
      · simp [quantumBinomial_eq_zero_of_lt _ (by omega : n < r)]

/-- Let `u` be a unit of a ring `A` and `f : A →+* K` a homomorphism to a field. Then `f` sends the
value of `[n choose r]_v` at `u` to the quantum binomial coefficient `[n choose r]_(f u)`. -/
theorem _root_.RingHom.map_laurentEval_laurentQuantumBinomial {A K : Type*} [Ring A] [Algebra ℤ A]
    [Field K] (f : A →+* K) (u : Aˣ) (n r : ℕ) :
    f (laurentEval u (laurentQuantumBinomial n r)) = quantumBinomial (f u) n r := by
  rw [RingHom.map_laurentEval, laurentEval_laurentQuantumBinomial, Units.coe_map,
    MonoidHom.coe_ofClass]

/-- Substituting `T ↦ T^d` in a Laurent Gaussian and specializing at `u` gives the Gaussian
coefficient at `u ^ d`. -/
theorem laurentEval_mapDomainAlgHom_mulRight_laurentQuantumBinomial {K : Type*} [Field K] (u : Kˣ)
    (d : ℤ) (n r : ℕ) :
    laurentEval u (AddMonoidAlgebra.mapDomainAlgHom ℤ ℤ (AddMonoidHom.mulRight d)
      (laurentQuantumBinomial n r)) = quantumBinomial ((u : K) ^ d) n r := by
  rw [← AlgHom.comp_apply, laurentEval_comp_mapDomainAlgHom_mulRight,
    laurentEval_laurentQuantumBinomial, Units.val_zpow_eq_zpow_val]

/-- Specialization at `1` gives ordinary binomial coefficients over any ring. -/
@[simp]
theorem laurentEval_one_laurentQuantumBinomial {R : Type*} [Ring R] (n r : ℕ) :
    laurentEval (1 : Rˣ) (laurentQuantumBinomial n r) = n.choose r := by
  induction n generalizing r with
  | zero => cases r <;> simp
  | succ n ih => cases r <;> simp [laurentQuantumBinomial_succ_succ, ih,
      Nat.choose_succ_succ]

/-- The Gaussian binomial `[n choose r]` in the parameter `v^d` is a unit of `ℤ[v, v⁻¹]` exactly
when `r = 0` or `r = n`, for every integer `d`: its value at `v = 1` is `n.choose r`. -/
theorem isUnit_laurentEval_laurentQuantumBinomial_iff (d : ℤ) {n r : ℕ} :
    IsUnit (laurentEval (isUnit_T (R := ℤ) d).unit (laurentQuantumBinomial n r)) ↔
      r = 0 ∨ r = n := by
  refine ⟨fun hu => ?_, ?_⟩
  · have h1 : laurentEval (1 : ℤˣ)
        (laurentEval (isUnit_T (R := ℤ) d).unit (laurentQuantumBinomial n r)) = n.choose r := by
      rw [← AlgHom.coe_toRingHom, RingHom.map_laurentEval, ← laurentEval_one_laurentQuantumBinomial]
      congr 2
      ext
      simp
    have h2 := hu.map (laurentEval (1 : ℤˣ))
    rw [h1, Int.isUnit_iff_natAbs_eq, Int.natAbs_natCast, Nat.choose_eq_one_iff] at h2
    omega
  · rintro (rfl | rfl) <;> simp

/-- The Gaussian binomial `[n choose r]_v` is a unit of `ℤ[v, v⁻¹]` exactly when `r = 0` or
`r = n`. -/
theorem isUnit_laurentQuantumBinomial_iff {n r : ℕ} :
    IsUnit (laurentQuantumBinomial n r) ↔ r = 0 ∨ r = n := by
  have h : laurentEval (isUnit_T (R := ℤ) 1).unit (laurentQuantumBinomial n r) =
      laurentQuantumBinomial n r := by
    rw [show (isUnit_T (R := ℤ) 1).unit = genericUnit ℤ from Units.ext (by simp),
      laurentEval_genericUnit_apply]
  rw [← isUnit_laurentEval_laurentQuantumBinomial_iff 1, h]

/-! ### Identities transported from the fraction field -/

/-- The Gaussian binomials are invariant under `v ↦ v⁻¹`. -/
@[simp]
theorem invert_laurentQuantumBinomial (n r : ℕ) :
    invert (laurentQuantumBinomial n r) = laurentQuantumBinomial n r := by
  refine eq_of_forall_laurentEval_int_eq fun K _ u _ => ?_
  simp [Units.val_inv_eq_inv_val]

/-- The second Pascal rule
`[n+1 choose r+1]_v = v^(-(n-r)) [n choose r]_v + v^(r+1) [n choose r+1]_v`, the image of the
defining rule under `v ↦ v⁻¹`. -/
theorem laurentQuantumBinomial_succ_succ' (n r : ℕ) :
    laurentQuantumBinomial (n + 1) (r + 1) =
      T (-((n : ℤ) - r)) * laurentQuantumBinomial n r +
        T ((r : ℤ) + 1) * laurentQuantumBinomial n (r + 1) := by
  simpa using congrArg invert (laurentQuantumBinomial_succ_succ n r)

/-- The symmetry `[n choose n - r]_v = [n choose r]_v` for `r ≤ n`. -/
theorem laurentQuantumBinomial_symm {n r : ℕ} (h : r ≤ n) :
    laurentQuantumBinomial n (n - r) = laurentQuantumBinomial n r := by
  refine eq_of_forall_laurentEval_int_eq fun K _ u _ => ?_
  simp [quantumBinomial_symm _ h]

/-- The absorption identity `[n choose r + 1]_v [r + 1]_v = [n choose r]_v [n - r]_v`. -/
theorem laurentQuantumBinomial_succ_right_eq (n r : ℕ) :
    laurentQuantumBinomial n (r + 1) * laurentQuantumInteger (r + 1) =
      laurentQuantumBinomial n r * laurentQuantumInteger (n - r) := by
  refine eq_of_forall_laurentEval_int_eq fun K _ u hu => ?_
  simpa [laurentEval_laurentQuantumInteger hu.isGenericQuantumParameter.sub_inv_ne_zero] using
    quantumBinomial_succ_right_eq (u : K) n r

/-- The Gaussian binomial times the two complementary quantum factorials is the quantum
factorial: `[n choose r]_v [r]_v! [n - r]_v! = [n]_v!` for `r ≤ n`. -/
theorem laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    {n r : ℕ} (h : r ≤ n) :
    laurentQuantumBinomial n r * laurentQuantumFactorial r * laurentQuantumFactorial (n - r) =
      laurentQuantumFactorial n := by
  refine eq_of_forall_laurentEval_int_eq fun K _ u hu => ?_
  simpa [laurentEval_laurentQuantumFactorial hu.isGenericQuantumParameter.sub_inv_ne_zero] using
    quantumBinomial_mul_quantumFactorial_mul_quantumFactorial (u : K) h

/-- The product of Gaussian binomials that governs products of divided powers:
`[n choose s] [n - s choose r] = [r + s choose r] [n choose r + s]`. -/
theorem laurentQuantumBinomial_mul_laurentQuantumBinomial_sub (n r s : ℕ) :
    laurentQuantumBinomial n s * laurentQuantumBinomial (n - s) r =
      laurentQuantumBinomial (r + s) r * laurentQuantumBinomial n (r + s) := by
  rcases lt_or_ge n (r + s) with h | h
  · rw [laurentQuantumBinomial_eq_zero_of_lt h, mul_zero]
    rcases lt_or_ge n s with hs | hs
    · rw [laurentQuantumBinomial_eq_zero_of_lt hs, zero_mul]
    · rw [laurentQuantumBinomial_eq_zero_of_lt (by omega : n - s < r), mul_zero]
  have h₁ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (show s ≤ n by omega)
  have h₂ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (show r ≤ n - s by omega)
  have h₃ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial
    (show r ≤ r + s by omega)
  have h₄ := laurentQuantumBinomial_mul_laurentQuantumFactorial_mul_laurentQuantumFactorial h
  rw [Nat.add_sub_cancel_left] at h₃
  rw [show n - s - r = n - (r + s) by omega] at h₂
  have h0 := mul_ne_zero (mul_ne_zero (laurentQuantumFactorial_ne_zero r)
    (laurentQuantumFactorial_ne_zero s)) (laurentQuantumFactorial_ne_zero (n - (r + s)))
  refine mul_right_cancel₀ h0 ?_
  linear_combination laurentQuantumBinomial n s * laurentQuantumFactorial s * h₂ + h₁ - h₄ -
    laurentQuantumBinomial n (r + s) * laurentQuantumFactorial (n - (r + s)) * h₃

/-- The Laurent Gaussian with signed upper argument. For `a > 0`, its value at `-a`
is `(-1)^r [a+r-1 choose r]_v`. -/
def signedLaurentQuantumBinomial : ℤ → ℕ → ℤ[T;T⁻¹]
  | .ofNat n, r => laurentQuantumBinomial n r
  | .negSucc n, r => (-1) ^ r * laurentQuantumBinomial (n + r) r

/-- At nonnegative upper arguments, the signed extension is the ordinary Laurent Gaussian. -/
@[simp]
theorem signedLaurentQuantumBinomial_natCast (n r : ℕ) :
    signedLaurentQuantumBinomial n r = laurentQuantumBinomial n r := (rfl)

/-- The negative-upper-argument reflection formula, without natural subtraction. -/
theorem signedLaurentQuantumBinomial_neg_succ (n r : ℕ) :
    signedLaurentQuantumBinomial (-((n : ℤ) + 1)) r =
      (-1) ^ r * laurentQuantumBinomial (n + r) r := (rfl)

/-- The zeroth signed Laurent Gaussian column is constantly one. -/
@[simp]
theorem signedLaurentQuantumBinomial_zero_right (m : ℤ) :
    signedLaurentQuantumBinomial m 0 = 1 := by
  cases m <;> simp [signedLaurentQuantumBinomial]

/-- Every coefficient in the row with upper argument `-1` is a sign. -/
@[simp]
theorem signedLaurentQuantumBinomial_neg_one (r : ℕ) :
    signedLaurentQuantumBinomial (-1) r = (-1) ^ r := by
  simpa only [Nat.cast_zero, zero_add, laurentQuantumBinomial_self, mul_one] using
    signedLaurentQuantumBinomial_neg_succ 0 r

/-- The first signed Laurent Gaussian column agrees with the Laurent quantum
integer at every integer index. -/
@[simp]
theorem signedLaurentQuantumBinomial_one_right (m : ℤ) :
    signedLaurentQuantumBinomial m 1 = laurentQuantumInteger m := by
  cases m with
  | ofNat n => simp
  | negSucc n =>
    simp only [signedLaurentQuantumBinomial, pow_one, neg_one_mul,
      laurentQuantumBinomial_one_right, Int.negSucc_eq]
    rw [← Nat.cast_add_one, laurentQuantumInteger_neg]

/-- Reflecting a product of `r` consecutive quantum integers through zero:
`[-m]_v [-m-1]_v ⋯ [-m-r+1]_v = (-1)^r [m+r-1]_v [m+r-2]_v ⋯ [m]_v`. -/
private theorem prod_laurentQuantumInteger_neg_sub (m : ℤ) (r : ℕ) :
    ∏ j ∈ range r, laurentQuantumInteger (-m - j) =
      (-1) ^ r * ∏ j ∈ range r, laurentQuantumInteger (m + r - 1 - j) := by
  have h : ∀ j ∈ range r, laurentQuantumInteger (-m - j) =
      -laurentQuantumInteger (m + r - 1 - ((r - 1 - j : ℕ) : ℤ)) := by
    intro j hj
    have := mem_range.mp hj
    rw [← laurentQuantumInteger_neg]
    congr 1
    omega
  rw [prod_congr rfl h, prod_neg, card_range,
    prod_range_reflect (fun j : ℕ => laurentQuantumInteger (m + r - 1 - j)) r]

/-- The product formula `[m choose r]_v [r]_v! = [m]_v [m-1]_v ⋯ [m-r+1]_v` for every integer
`m`. Since `[r]_v! ≠ 0` in the domain `ℤ[v, v⁻¹]`, it determines `[m choose r]_v`. -/
theorem signedLaurentQuantumBinomial_mul_laurentQuantumFactorial (m : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial m r * laurentQuantumFactorial r =
      ∏ j ∈ range r, laurentQuantumInteger (m - j) := by
  -- For a natural upper argument this follows from the absorption identity by induction on `r`.
  have hnat (n : ℕ) : laurentQuantumBinomial n r * laurentQuantumFactorial r =
      ∏ j ∈ range r, laurentQuantumInteger ((n : ℤ) - j) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [laurentQuantumFactorial_succ, prod_range_succ, ← ih]
      linear_combination laurentQuantumFactorial r * laurentQuantumBinomial_succ_right_eq n r
  cases m with
  | ofNat n => exact hnat n
  | negSucc a =>
    rw [Int.negSucc_eq, signedLaurentQuantumBinomial_neg_succ, mul_assoc, hnat,
      prod_laurentQuantumInteger_neg_sub]
    congr 1
    refine prod_congr rfl fun j _ => ?_
    congr 1
    push_cast
    ring

/-- The absorption identity `[m choose r + 1]_v [r + 1]_v = [m choose r]_v [m - r]_v`, for every
integer `m`. -/
theorem signedLaurentQuantumBinomial_succ_right_eq (m : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial m (r + 1) * laurentQuantumInteger (r + 1) =
      signedLaurentQuantumBinomial m r * laurentQuantumInteger (m - r) := by
  refine mul_right_cancel₀ (laurentQuantumFactorial_ne_zero r) ?_
  have h := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial m (r + 1)
  rw [prod_range_succ, ← signedLaurentQuantumBinomial_mul_laurentQuantumFactorial,
    laurentQuantumFactorial_succ] at h
  linear_combination h

/-- The reflection identity `[-m choose r]_v = (-1)^r [m + r - 1 choose r]_v` for every integer
`m`. -/
theorem signedLaurentQuantumBinomial_neg (m : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial (-m) r =
      (-1) ^ r * signedLaurentQuantumBinomial (m + r - 1) r := by
  refine mul_right_cancel₀ (laurentQuantumFactorial_ne_zero r) ?_
  rw [mul_assoc, signedLaurentQuantumBinomial_mul_laurentQuantumFactorial,
    signedLaurentQuantumBinomial_mul_laurentQuantumFactorial, prod_laurentQuantumInteger_neg_sub]

/-- `[m+1]_v [m]_v ⋯ [m-r+1]_v = ([m]_v ⋯ [m-r+1]_v) [m+1]_v`. -/
private theorem prod_laurentQuantumInteger_add_one_sub (m : ℤ) (r : ℕ) :
    ∏ j ∈ range (r + 1), laurentQuantumInteger (m + 1 - j) =
      (∏ j ∈ range r, laurentQuantumInteger (m - j)) * laurentQuantumInteger (m + 1) := by
  rw [prod_range_succ']
  simp only [Nat.cast_add_one, Nat.cast_zero, sub_zero, add_sub_add_right_eq_sub]

/-- The absorption identity `[m + 1 choose r + 1]_v [r + 1]_v = [m + 1]_v [m choose r]_v`, for every
integer upper argument `m`. -/
theorem signedLaurentQuantumBinomial_succ_succ_mul (m : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial (m + 1) (r + 1) * laurentQuantumInteger (r + 1) =
      laurentQuantumInteger (m + 1) * signedLaurentQuantumBinomial m r := by
  refine mul_right_cancel₀ (laurentQuantumFactorial_ne_zero r) ?_
  have h₁ := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial m r
  have h₂ := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial (m + 1) (r + 1)
  rw [laurentQuantumFactorial_succ, prod_laurentQuantumInteger_add_one_sub] at h₂
  linear_combination h₂ - laurentQuantumInteger (m + 1) * h₁

/-- The absorption identity `[n + 1 choose r + 1]_v [r + 1]_v = [n + 1]_v [n choose r]_v`. -/
theorem laurentQuantumBinomial_succ_succ_mul (n r : ℕ) :
    laurentQuantumBinomial (n + 1) (r + 1) * laurentQuantumInteger (r + 1) =
      laurentQuantumInteger (n + 1) * laurentQuantumBinomial n r := by
  simpa only [← Nat.cast_add_one, signedLaurentQuantumBinomial_natCast] using
    signedLaurentQuantumBinomial_succ_succ_mul n r

/-- The Pascal rule
`[m+1 choose r+1]_v = v^(m-r) [m choose r]_v + v^(-(r+1)) [m choose r+1]_v`, for every integer
upper argument `m`. -/
theorem signedLaurentQuantumBinomial_succ_succ (m : ℤ) (r : ℕ) :
    signedLaurentQuantumBinomial (m + 1) (r + 1) =
      T (m - r) * signedLaurentQuantumBinomial m r +
        T (-((r : ℤ) + 1)) * signedLaurentQuantumBinomial m (r + 1) := by
  refine mul_right_cancel₀ (laurentQuantumFactorial_ne_zero (r + 1)) ?_
  -- Both sides become multiples of `P = [m]_v ⋯ [m-r+1]_v`; the coefficients agree by the
  -- addition formula `[m + 1]_v = v^(m-r) [r+1]_v + v^(-(r+1)) [m-r]_v`.
  have hadd := laurentQuantumInteger_add (m - r) (r + 1)
  rw [show m - r + (r + 1) = m + 1 by ring] at hadd
  have h₁ := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial m r
  have h₂ := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial m (r + 1)
  have h₃ := signedLaurentQuantumBinomial_mul_laurentQuantumFactorial (m + 1) (r + 1)
  rw [laurentQuantumFactorial_succ, prod_range_succ] at h₂
  rw [laurentQuantumFactorial_succ, prod_laurentQuantumInteger_add_one_sub] at h₃
  rw [laurentQuantumFactorial_succ]
  linear_combination h₃ - T (m - r) * laurentQuantumInteger (r + 1) * h₁ -
    T (-((r : ℤ) + 1)) * h₂ + (∏ j ∈ range r, laurentQuantumInteger (m - j)) * hadd

/-- The signed Gaussian binomials are invariant under `v ↦ v⁻¹`. -/
@[simp]
theorem invert_signedLaurentQuantumBinomial (m : ℤ) (r : ℕ) :
    invert (signedLaurentQuantumBinomial m r) = signedLaurentQuantumBinomial m r := by
  cases m <;> simp [signedLaurentQuantumBinomial]

/-- `[m n choose n]_v = [m]_(v^n) [m n - 1 choose n - 1]_v` for `n ≠ 0`. -/
theorem laurentQuantumBinomial_mul_right (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    laurentQuantumBinomial (m * n) n =
      laurentEval (genericUnit ℤ ^ n) (laurentQuantumInteger m) *
        laurentQuantumBinomial (m * n - 1) (n - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  rcases m with _ | m
  · simp
  obtain ⟨N, hN⟩ : ∃ N, (m + 1) * (r + 1) = N + 1 := ⟨m * (r + 1) + r, by ring⟩
  refine mul_right_cancel₀ (laurentQuantumInteger_ne_zero (n := r + 1) (by omega)) ?_
  have h : laurentQuantumInteger ((N + 1 : ℕ) : ℤ) =
      laurentEval (genericUnit ℤ ^ (r + 1)) (laurentQuantumInteger (m + 1 : ℕ)) *
        laurentQuantumInteger (r + 1 : ℕ) := by
    rw [← hN, mul_comm (m + 1), Nat.cast_mul, mul_comm _ (laurentQuantumInteger (r + 1 : ℕ)),
      ← zpow_natCast (genericUnit ℤ) (r + 1)]
    -- The `ℤ`-algebra structures of `ℤ[v, v⁻¹]` as a ring and as a Laurent polynomial ring over `ℤ`
    -- agree by definition, but `simp` does not identify them.
    exact (LaurentPolynomial.laurentEval_genericUnit_apply _).symm.trans
      (((genericUnit ℤ).laurentEval_laurentQuantumInteger_mul (r + 1 : ℕ) (m + 1 : ℕ)).trans
        (congrArg (· * _) (LaurentPolynomial.laurentEval_genericUnit_apply _)))
  push_cast at h
  rw [Nat.succ_eq_add_one, hN, laurentQuantumBinomial_succ_succ_mul, h, Nat.add_sub_cancel,
    Nat.add_sub_cancel]
  push_cast
  ring

/-- **Vanishing of a Gaussian multinomial coefficient with equal blocks.** The product
`∏_{j < m} [(j + 1) n choose n]` in the parameter `v^d` is zero in an algebra `R` over `ℤ[v, v⁻¹]`
if the quantum integer `[m]` in the parameter `v^(d n)` is zero in `R`, for `m, n ≠ 0`. -/
theorem algebraMap_laurentEval_prod_laurentQuantumBinomial_eq_zero {R : Type*} [Semiring R]
    [Algebra ℤ[T;T⁻¹] R] (d : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ (d * n))
      (laurentQuantumInteger m)) = 0) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d)
      (∏ j ∈ range m, laurentQuantumBinomial ((j + 1) * n) n)) = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have h' : algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d)
      (laurentEval (genericUnit ℤ ^ n) (laurentQuantumInteger (m + 1 : ℕ)))) = 0 := by
    refine (congrArg _ ((genericUnit ℤ ^ d).laurentEval_laurentEval_genericUnit_pow n _)).trans ?_
    rw [← pow_mul]
    exact h
  rw [Nat.succ_eq_add_one, prod_range_succ, laurentQuantumBinomial_mul_right _ hn, map_mul, map_mul,
    map_mul, map_mul, h', zero_mul, mul_zero]

/-- The signed Laurent Gaussian specializes at `1` to the integer-valued binomial
coefficient, also for negative upper arguments. -/
@[simp]
theorem laurentEval_one_signedLaurentQuantumBinomial {R : Type*} [Ring R] (m : ℤ) (r : ℕ) :
    laurentEval (1 : Rˣ) (signedLaurentQuantumBinomial m r) = (Ring.choose m r : ℤ) := by
  cases m with
  | ofNat n => simp [Ring.choose_natCast]
  | negSucc n =>
    rw [Int.negSucc_eq, signedLaurentQuantumBinomial_neg_succ, map_mul, map_pow,
      map_neg, map_one, laurentEval_one_laurentQuantumBinomial, Ring.choose_neg]
    have he : (n : ℤ) + 1 + r - 1 = (n + r : ℕ) := by omega
    rw [he, Ring.choose_natCast, Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul]
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Int.cast_natCast]

-- Small normalization witnesses: these are symmetric, not the polynomial `1 + v²`.
example : laurentQuantumBinomial 2 1 = T 1 + T (-1) := by
  norm_num [laurentQuantumBinomial_succ_succ]

example : signedLaurentQuantumBinomial (-2) 1 = -(T 1 + T (-1)) := by
  have h := signedLaurentQuantumBinomial_neg_succ 1 1
  norm_num [laurentQuantumBinomial_succ_succ] at h
  simpa only [signedLaurentQuantumBinomial_one_right, laurentQuantumInteger_neg,
    neg_add_rev] using h

/-- The image of the Laurent Gaussian `[n choose r]` in a `ℤ[v, v⁻¹]`-algebra field `K` is the
Gaussian binomial in `v = laurentParameter K`. -/
theorem algebraMap_laurentQuantumBinomial {K : Type*} [Field K] [Algebra ℤ[T;T⁻¹] K] (n r : ℕ) :
    algebraMap ℤ[T;T⁻¹] K (laurentQuantumBinomial n r) =
      quantumBinomial (laurentParameter K) n r := by
  rw [algebraMap_eq_laurentEval_laurentParameter, laurentEval_laurentQuantumBinomial,
    val_laurentParameterUnit]

end TauCeti
