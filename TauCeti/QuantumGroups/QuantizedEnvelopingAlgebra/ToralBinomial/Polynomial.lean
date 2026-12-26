/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Laurent.Binomial

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The Laurent polynomials of the toral binomials

For a parameter `u` in a field `K`, an integer `c` and `m : ℕ`, this file defines the Laurent
polynomial

`toralBinomialPolynomial u c m = ∏_{s=1}^m (u^(c-s+1) T - u^(-c+s-1) T⁻¹) / (u^s - u^(-s))`

in `K[T;T⁻¹]`, whose value at a unit `K_y` of the quantized enveloping algebra is the toral
binomial `[K_y; c choose m]_u` of Lusztig's integral form (`ToralBinomial.lean`), and proves the
identities among these polynomials, evaluated at units of `K`-algebras.

## Main definitions

* `TauCeti.toralBinomialPolynomial u c m`: the Laurent polynomial above.

## Main results

* `toralBinomialPolynomial_add_one`: the shift `[T; c+1 choose t+1] = u^(t+1) [T; c choose t+1] +
  u^(t-c) T⁻¹ [T; c choose t]`.
* `invert_toralBinomialPolynomial`: `[T⁻¹; c choose m] = (-1)^m [T; m-1-c choose m]`.
* `toralBinomialPolynomial_succ'`: peeling the first factor off `[T; c choose s+1]`, and
  `C_quantumInteger_mul_toralBinomialPolynomial_succ`: the identity
  `[b+1] [T; c choose s+1] = [b-s] [T; c-1 choose s+1] + [T; c-1 choose s] [T; c+b-s choose 1]`
  for integers `b`, `c`, when `u^(s+1) ≠ u^(-(s+1))`.
* `toralBinomialPolynomial_mul_toralBinomialPolynomial_sub`:
  `[T; c choose m] [T; c-m choose n] = [m+n choose m]_u [T; c choose m+n]`, and
  `T_neg_one_mul_toralBinomialPolynomial`, `T_one_mul_T_one_mul_toralBinomialPolynomial`: the
  products `T⁻¹ [T; c choose n]` and `T² [T; c choose n]` in terms of `[T; c choose n]`,
  `T [T; c choose n]` and `[T; c choose n+1]`.
* `laurentEval_one_toralBinomialPolynomial`, `laurentEval_zpow_toralBinomialPolynomial`: for a
  unit parameter `u`, the value of `[T; c choose m]_u` at `T = u^N` is the signed Gaussian
  `[N + c choose m]` evaluated at `u`; for `u = v = laurentParameter K` it is the image of
  `[N + c choose m]_v ∈ ℤ[v, v⁻¹]` (`laurentEval_zpow_toralBinomialPolynomial_laurentParameter`),
  and for `u = v^d` the image of `[N + c choose m]` in `v^d`
  (`laurentEval_zpow_toralBinomialPolynomial_laurentParameter_pow`).
* `laurentEval_toralBinomialPolynomial_succ`: the value at a unit `x`, one factor at a time, and
  `smul_laurentEval_toralBinomialPolynomial_succ`, the same with the denominator cleared.
* `laurentEval_zpow_smul_toralBinomialPolynomial`: for a unit `x` of a `K`-algebra,
  `[u^d x; c choose m]_u = [x; c + d choose m]_u`.
* `laurentEval_mul_toralBinomialPolynomial`: the `q`-Vandermonde identity
  `[xy; c choose m]_u = ∑_{a+b=m} u^(cb) [x; c choose a]_u x^b y^(-a) [y; 0 choose b]_u` for units
  `x`, `y` of a commutative `K`-algebra, when `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`, and
  `laurentEval_mul_toralBinomialPolynomial_add`, the same with two shifts:
  `[xy; c+d choose m]_u = ∑_{a+b=m} u^(cb-da) [x; c choose a]_u x^b y^(-a) [y; d choose b]_u`.

## References

* G. Lusztig, *Quantum groups at roots of 1*, Geom. Dedicata 35 (1990), 89--113, §§2.3, 3.1.
* G. Lusztig, *Introduction to Quantum Groups*, Progress in Math. 110, Birkhäuser, 1993, §1.3.
-/

public section

open Finset LaurentPolynomial

namespace TauCeti

section Polynomial

variable {K : Type*} [Field K]

/-- The Laurent polynomial
`∏_{s=1}^m (u^(c-s+1) T - u^(-c+s-1) T⁻¹) / (u^s - u^(-s))` in `K[T;T⁻¹]`, written with the index
`s + 1` for `s ∈ range m`. Its value at a unit `K_y` is the toral binomial `[K_y; c choose m]_u`. -/
noncomputable def toralBinomialPolynomial (u : K) (c : ℤ) (m : ℕ) : K[T;T⁻¹] :=
  ∏ s ∈ range m, C (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
    (C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1))

@[simp] theorem toralBinomialPolynomial_zero (u : K) (c : ℤ) :
    toralBinomialPolynomial u c 0 = 1 := by
  simp [toralBinomialPolynomial]

theorem toralBinomialPolynomial_succ (u : K) (c : ℤ) (m : ℕ) :
    toralBinomialPolynomial u c (m + 1) = toralBinomialPolynomial u c m *
      (C (u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ *
        (C (u ^ (c - m)) * T 1 - C (u ^ ((m : ℤ) - c)) * T (-1))) :=
  prod_range_succ _ _

/-- The toral binomial polynomial as a constant times the product of its numerators. -/
theorem toralBinomialPolynomial_eq_C_mul_prod (u : K) (c : ℤ) (m : ℕ) :
    toralBinomialPolynomial u c m =
      C (∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹) *
        ∏ s ∈ range m, (C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1)) := by
  rw [toralBinomialPolynomial, prod_mul_distrib, map_prod]

/-- The toral binomial polynomial vanishes as soon as one of its denominators does, by the
convention `0⁻¹ = 0`. -/
theorem toralBinomialPolynomial_eq_zero_of_lt {u : K} {s m : ℕ} (hs : s < m)
    (h : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) = 0) (c : ℤ) :
    toralBinomialPolynomial u c m = 0 :=
  prod_eq_zero (mem_range.mpr hs) (by rw [h, inv_zero, map_zero, zero_mul])

/-- The toral binomial polynomial `[T; c choose m]_u` vanishes when `[m]_u! = 0`, as one of its
inverted denominators is then `0⁻¹ = 0`. -/
theorem toralBinomialPolynomial_eq_zero_of_quantumFactorial_eq_zero {u : K} {m : ℕ}
    (hm : quantumFactorial u m = 0) (c : ℤ) : toralBinomialPolynomial u c m = 0 := by
  obtain ⟨s, hs, h⟩ := quantumFactorial_eq_zero_iff.mp hm
  rw [quantumInteger_def, div_eq_zero_iff] at h
  rcases h with h | h
  · exact toralBinomialPolynomial_eq_zero_of_lt hs h c
  · exact toralBinomialPolynomial_eq_zero_of_lt (Nat.zero_lt_of_lt hs) (by simpa using h) c

/-- The reflection `T ↦ T⁻¹` sends `[T; c choose m]` to `(-1)^m [T; m-1-c choose m]`. -/
theorem invert_toralBinomialPolynomial (u : K) (c : ℤ) (m : ℕ) :
    invert (toralBinomialPolynomial u c m) =
      (-1) ^ m * toralBinomialPolynomial u (m - 1 - c) m := by
  rw [toralBinomialPolynomial_eq_C_mul_prod, toralBinomialPolynomial_eq_C_mul_prod, map_mul,
    invert_C, map_prod (invert (R := K)), mul_left_comm]
  congr 1
  have hm : (-1 : K[T;T⁻¹]) ^ m = (-1) ^ #(range m) := by rw [card_range]
  rw [← prod_range_reflect (fun s : ℕ =>
      C (u ^ ((m : ℤ) - 1 - c - s)) * T 1 - C (u ^ ((s : ℤ) - (m - 1 - c))) * T (-1)) m, hm,
    ← prod_neg]
  refine prod_congr rfl fun s hs => ?_
  have hs := mem_range.mp hs
  have h₁ : (m : ℤ) - 1 - c - ((m - 1 - s : ℕ) : ℤ) = s - c := by omega
  have h₂ : ((m - 1 - s : ℕ) : ℤ) - (m - 1 - c) = c - s := by omega
  simp only [h₁, h₂, map_sub, map_mul, invert_C, invert_T, neg_neg]
  ring

/-- The shift of the toral binomial polynomial in its integer argument:
`[T; c+1 choose t+1] = u^(t+1) [T; c choose t+1] + u^(t-c) T⁻¹ [T; c choose t]`, provided
`u^(t+1) ≠ u^(-(t+1))`. -/
theorem toralBinomialPolynomial_add_one {u : K} {t : ℕ}
    (ht : u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)) ≠ 0) (c : ℤ) :
    toralBinomialPolynomial u (c + 1) (t + 1) =
      C (u ^ ((t : ℤ) + 1)) * toralBinomialPolynomial u c (t + 1) +
        C (u ^ ((t : ℤ) - c)) * T (-1) * toralBinomialPolynomial u c t := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact ht (by rw [zero_zpow _ (by omega), zero_zpow _ (by omega), sub_zero])
  set N : ℤ → ℕ → K[T;T⁻¹] := fun c s => C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1)
  have hshift : ∀ s : ℕ, N (c + 1) (s + 1) = N c s := fun s => by
    simp only [N, Nat.cast_add_one, add_sub_add_right_eq_sub]
  have e₁ : C (u ^ ((t : ℤ) + 1)) * C (u ^ (c - t)) = C (u ^ (c + 1)) := by
    rw [← map_mul, ← zpow_add₀ hu]; ring_nf
  have e₂ : C (u ^ (-((t : ℤ) + 1))) * C (u ^ ((t : ℤ) - c)) = C (u ^ (-(c + 1))) := by
    rw [← map_mul, ← zpow_add₀ hu]; ring_nf
  -- The one-factor relation: the new first numerator `N (c + 1) 0` is `u^(t+1)` times the old last
  -- numerator `N c t` plus `(u^(t+1) - u^(-(t+1))) u^(t-c) T⁻¹`.
  have hone : N (c + 1) 0 = C (u ^ ((t : ℤ) + 1)) * N c t +
      (C (u ^ ((t : ℤ) + 1)) - C (u ^ (-((t : ℤ) + 1)))) * C (u ^ ((t : ℤ) - c)) * T (-1) := by
    simp only [N, Nat.cast_zero, sub_zero, zero_sub]
    linear_combination -(e₁ * T 1) + e₂ * T (-1)
  have hinv : C (u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)))⁻¹ *
      (C (u ^ ((t : ℤ) + 1)) - C (u ^ (-((t : ℤ) + 1)))) = 1 := by
    rw [← map_sub, ← map_mul, inv_mul_cancel₀ ht, map_one]
  rw [toralBinomialPolynomial_eq_C_mul_prod, toralBinomialPolynomial_eq_C_mul_prod,
    toralBinomialPolynomial_eq_C_mul_prod, prod_range_succ' (fun s => N (c + 1) s),
    prod_range_succ (fun s => N c s), prod_range_succ _ t, map_mul]
  simp only [hshift]
  -- Multiply the one-factor relation by the common factor `C (∏ s < t, dₛ⁻¹) · ∏ s < t, N c s`.
  linear_combination (C (∏ s ∈ range t, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹) *
      C (u ^ ((t : ℤ) + 1) - u ^ (-((t : ℤ) + 1)))⁻¹ * ∏ s ∈ range t, N c s) * hone +
    (C (u ^ ((t : ℤ) - c)) * T (-1) *
      C (∏ s ∈ range t, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹) *
      ∏ s ∈ range t, N c s) * hinv

/-- The value of the toral binomial polynomial at a unit `a`. -/
@[simp] theorem laurentEval_toralBinomialPolynomial (u : K) (c : ℤ) (m : ℕ) (a : Kˣ) :
    laurentEval a (toralBinomialPolynomial u c m) =
      ∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
        (u ^ (c - s) * a - u ^ ((s : ℤ) - c) * (a : K)⁻¹) := by
  simp [toralBinomialPolynomial, map_prod, Units.val_inv_eq_inv_val]

/-- The value of `toralBinomialPolynomial u c (m + 1)` at a unit `x`, one factor at a time. -/
theorem laurentEval_toralBinomialPolynomial_succ {A : Type*} [Ring A] [Algebra K A]
    (u : K) (c : ℤ) (m : ℕ) (x : Aˣ) :
    laurentEval x (toralBinomialPolynomial u c (m + 1)) =
      laurentEval x (toralBinomialPolynomial u c m) *
        ((u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)))⁻¹ •
          (u ^ (c - m) • (x : A) - u ^ ((m : ℤ) - c) • ((x⁻¹ : Aˣ) : A))) := by
  rw [toralBinomialPolynomial_succ, map_mul]
  simp [Algebra.smul_def, mul_sub]

/-- `laurentEval_toralBinomialPolynomial_succ` with the denominator cleared:
`(u^(m+1) - u^(-(m+1))) [x; c choose m+1]_u = [x; c choose m]_u (u^(c-m) x - u^(m-c) x⁻¹)`. -/
theorem smul_laurentEval_toralBinomialPolynomial_succ {A : Type*} [Ring A] [Algebra K A] {u : K}
    {m : ℕ} (hm : u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1)) ≠ 0) (c : ℤ) (x : Aˣ) :
    (u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1))) •
        laurentEval x (toralBinomialPolynomial u c (m + 1)) =
      laurentEval x (toralBinomialPolynomial u c m) *
        (u ^ (c - m) • (x : A) - u ^ ((m : ℤ) - c) • ((x⁻¹ : Aˣ) : A)) := by
  rw [laurentEval_toralBinomialPolynomial_succ, mul_smul_comm, smul_inv_smul₀ hm]

/-- The product formula `[T; c choose m] [T; c-m choose n] = [m+n choose m]_u [T; c choose m+n]`,
provided `[m+n]_u! ≠ 0`. -/
theorem toralBinomialPolynomial_mul_toralBinomialPolynomial_sub {u : K} (c : ℤ) (m n : ℕ)
    (h : quantumFactorial u (m + n) ≠ 0) :
    toralBinomialPolynomial u c m * toralBinomialPolynomial u (c - m) n =
      C (quantumBinomial u (m + n) m) * toralBinomialPolynomial u c (m + n) := by
  rcases Nat.eq_zero_or_pos (m + n) with h0 | hpos
  · obtain ⟨rfl, rfl⟩ : m = 0 ∧ n = 0 := by omega
    simp
  have hu := sub_inv_ne_zero_of_quantumFactorial_ne_zero hpos.ne' h
  have hB := quantumBinomial_mul_quantumFactorial_mul_quantumFactorial u (Nat.le_add_right m n)
  rw [Nat.add_sub_cancel_left] at hB
  have hm : quantumFactorial u m ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
  have hn : quantumFactorial u n ≠ 0 := quantumFactorial_ne_zero_of_le (by omega) h
  have hconst : (∏ s ∈ range m, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹) *
      ∏ s ∈ range n, (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ =
        quantumBinomial u (m + n) m *
          ∏ s ∈ range (m + n), (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ := by
    rw [prod_inv_distrib, prod_inv_distrib, prod_inv_distrib, prod_range_zpow_sub_zpow_neg_eq,
      prod_range_zpow_sub_zpow_neg_eq, prod_range_zpow_sub_zpow_neg_eq, ← hB, pow_add]
    have hB0 : quantumBinomial u (m + n) m ≠ 0 := fun h0 => h (by rw [← hB, h0]; ring)
    field_simp [hu]
  have hnum : ∏ s ∈ range (m + n), (C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1)) =
      (∏ s ∈ range m, (C (u ^ (c - s)) * T 1 - C (u ^ ((s : ℤ) - c)) * T (-1))) *
        ∏ s ∈ range n, (C (u ^ (c - m - s)) * T 1 - C (u ^ ((s : ℤ) - (c - m))) * T (-1)) := by
    rw [prod_range_add]
    congr 1
    exact prod_congr rfl fun s _ => by push_cast; ring_nf
  rw [toralBinomialPolynomial_eq_C_mul_prod, toralBinomialPolynomial_eq_C_mul_prod,
    toralBinomialPolynomial_eq_C_mul_prod, hnum, ← mul_assoc (C _) (C _), ← map_mul, ← hconst,
    map_mul]
  ring

/-- The product formula for `[T; c choose n+1]` with the denominator cleared. -/
theorem C_mul_toralBinomialPolynomial_succ {u : K} {n : ℕ}
    (hn : u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)) ≠ 0) (c : ℤ) :
    C (u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1))) * toralBinomialPolynomial u c (n + 1) =
      toralBinomialPolynomial u c n * (C (u ^ (c - n)) * T 1 - C (u ^ ((n : ℤ) - c)) * T (-1)) := by
  rw [toralBinomialPolynomial_succ, mul_left_comm, ← mul_assoc (C _), ← map_mul,
    mul_inv_cancel₀ hn, map_one, one_mul]

/-- `T⁻¹ [T; c choose n] = u^(2(c-n)) T [T; c choose n] - u^(c-n)(u^(n+1) - u^(-(n+1)))
[T; c choose n+1]`. -/
theorem T_neg_one_mul_toralBinomialPolynomial {u : K} {n : ℕ}
    (hn : u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)) ≠ 0) (c : ℤ) :
    T (-1) * toralBinomialPolynomial u c n =
      C (u ^ (c - n) * u ^ (c - n)) * (T 1 * toralBinomialPolynomial u c n) -
        C (u ^ (c - n) * (u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)))) *
          toralBinomialPolynomial u c (n + 1) := by
  have h := C_mul_toralBinomialPolynomial_succ hn c
  have hab := C_zpow_mul_C_zpow_neg (ne_zero_of_zpow_sub_zpow_neg_ne_zero hn) (c - n)
  rw [neg_sub] at hab
  simp only [map_mul]
  linear_combination C (u ^ (c - n)) * h - T (-1) * toralBinomialPolynomial u c n * hab

/-- `T² [T; c choose n] = u^(2(n-c)) [T; c choose n] + u^(n-c)(u^(n+1) - u^(-(n+1)))
T [T; c choose n+1]`. -/
theorem T_one_mul_T_one_mul_toralBinomialPolynomial {u : K} {n : ℕ}
    (hn : u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)) ≠ 0) (c : ℤ) :
    T 1 * (T 1 * toralBinomialPolynomial u c n) =
      C (u ^ ((n : ℤ) - c) * u ^ ((n : ℤ) - c)) * toralBinomialPolynomial u c n +
        C (u ^ ((n : ℤ) - c) * (u ^ ((n : ℤ) + 1) - u ^ (-((n : ℤ) + 1)))) *
          (T 1 * toralBinomialPolynomial u c (n + 1)) := by
  have h := C_mul_toralBinomialPolynomial_succ hn c
  have hab := C_zpow_mul_C_zpow_neg (ne_zero_of_zpow_sub_zpow_neg_ne_zero hn) ((n : ℤ) - c)
  rw [neg_sub] at hab
  have hT : (T 1 : K[T;T⁻¹]) * T (-1) = 1 := by rw [← T_add]; simp
  simp only [map_mul]
  linear_combination -(C (u ^ ((n : ℤ) - c)) * T 1) * h -
    T 1 * T 1 * toralBinomialPolynomial u c n * hab +
    C (u ^ ((n : ℤ) - c)) * C (u ^ ((n : ℤ) - c)) * toralBinomialPolynomial u c n * hT

theorem laurentEval_neg_toralBinomialPolynomial (w : Kˣ) (u : K) (c : ℤ) (n : ℕ) :
    laurentEval (-w) (toralBinomialPolynomial u c n) =
      (-1) ^ n * laurentEval w (toralBinomialPolynomial u c n) := by
  have hn : (-1 : K) ^ n = (-1) ^ #(range n) := by rw [card_range]
  rw [laurentEval_toralBinomialPolynomial, laurentEval_toralBinomialPolynomial, hn, ← prod_neg]
  refine prod_congr rfl fun s _ => ?_
  simp only [Units.val_neg, inv_neg]
  ring

/-- **The shift of the toral binomial**: multiplying the point of evaluation by `u^d` adds `d` to
`c`, that is, `[u^d x; c choose m]_u = [x; c + d choose m]_u`. -/
theorem laurentEval_zpow_smul_toralBinomialPolynomial {A : Type*} [Ring A] [Algebra K A]
    (u : Kˣ) (d c : ℤ) (m : ℕ) (x : Aˣ) :
    laurentEval (u ^ d • x) (toralBinomialPolynomial (u : K) c m) =
      laurentEval x (toralBinomialPolynomial (u : K) (c + d) m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [laurentEval_toralBinomialPolynomial_succ, laurentEval_toralBinomialPolynomial_succ, ih]
    simp only [Units.smul_inv, ← zpow_neg, Units.val_smul, Units.smul_def,
      Units.val_zpow_eq_zpow_val, smul_smul, ← zpow_add₀ u.ne_zero]
    ring_nf

variable {R : Type*} [CommRing R] [Algebra K R]

/-- The summand `u^(cb) [x; c choose a]_u x^b y^(-a) [y; 0 choose b]_u` of the `q`-Vandermonde
identity for toral binomials, at `p = (a, b)`. -/
private noncomputable def vandermondeTerm (u : K) (c : ℤ) (x y : Rˣ) (p : ℕ × ℕ) : R :=
  u ^ (c * p.2) • (laurentEval x (toralBinomialPolynomial u c p.1) * (x : R) ^ p.2 *
    ((y⁻¹ : Rˣ) : R) ^ p.1 * laurentEval y (toralBinomialPolynomial u 0 p.2))

/-- One step of the `q`-Vandermonde recursion: multiplying the `(a, b)` summand by the next
numerator `u^(c-a-b) x y - u^(a+b-c) x⁻¹ y⁻¹` splits it between the `(a + 1, b)` and `(a, b + 1)`
summands. -/
private theorem vandermondeTerm_mul {u : K} {a b : ℕ}
    (ha : u ^ ((a : ℤ) + 1) - u ^ (-((a : ℤ) + 1)) ≠ 0)
    (hb : u ^ ((b : ℤ) + 1) - u ^ (-((b : ℤ) + 1)) ≠ 0) (c : ℤ) (x y : Rˣ) :
    vandermondeTerm u c x y (a, b) * (u ^ (c - ((a : ℤ) + b)) • ((x : R) * y) -
        u ^ ((a : ℤ) + b - c) • (((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R))) =
      (u ^ (b : ℤ) * (u ^ ((a : ℤ) + 1) - u ^ (-((a : ℤ) + 1)))) •
          vandermondeTerm u c x y (a + 1, b) +
        (u ^ (-(a : ℤ)) * (u ^ ((b : ℤ) + 1) - u ^ (-((b : ℤ) + 1)))) •
          vandermondeTerm u c x y (a, b + 1) := by
  have hu : u ≠ 0 := by
    rintro rfl
    exact ha (by rw [zero_zpow _ (by omega), zero_zpow _ (by omega), sub_zero])
  -- The next numerator splits as `u^b y⁻¹ N_a(x) + u^(c-a) x N_b(y)`, with `N_a(x)` and `N_b(y)`
  -- the numerators that extend `[x; c choose a]_u` and `[y; 0 choose b]_u` by one factor.
  have hsplit : u ^ (c - ((a : ℤ) + b)) • ((x : R) * y) -
      u ^ ((a : ℤ) + b - c) • (((x⁻¹ : Rˣ) : R) * ((y⁻¹ : Rˣ) : R)) =
        u ^ (b : ℤ) • (((y⁻¹ : Rˣ) : R) *
          (u ^ (c - a) • (x : R) - u ^ ((a : ℤ) - c) • ((x⁻¹ : Rˣ) : R))) +
        u ^ (c - a) • ((x : R) * (u ^ (-(b : ℤ)) • (y : R) - u ^ (b : ℤ) • ((y⁻¹ : Rˣ) : R))) := by
    simp only [mul_sub, mul_smul_comm, smul_sub, smul_smul, ← zpow_add₀ hu]
    ring_nf
  have hE := smul_laurentEval_toralBinomialPolynomial_succ ha c x
  have hF := smul_laurentEval_toralBinomialPolynomial_succ hb 0 y
  have hs : u ^ (c * b) * u ^ (c - a) = u ^ (-(a : ℤ)) * u ^ (c * ((b : ℤ) + 1)) := by
    simp only [← zpow_add₀ hu]; ring_nf
  replace hs := congrArg (algebraMap K R) hs
  rw [hsplit, mul_add]
  simp only [vandermondeTerm, zero_sub, sub_zero, Algebra.smul_def, map_mul, map_sub] at hE hF hs ⊢
  push_cast
  set E := laurentEval x (toralBinomialPolynomial u c a)
  set F := laurentEval y (toralBinomialPolynomial u 0 b)
  congr 1
  · linear_combination -(algebraMap K R (u ^ (b : ℤ)) * algebraMap K R (u ^ (c * b)) *
      (x : R) ^ b * ((y⁻¹ : Rˣ) : R) ^ (a + 1) * F) * hE
  · linear_combination -(algebraMap K R (u ^ (-(a : ℤ))) *
      algebraMap K R (u ^ (c * ((b : ℤ) + 1))) * E * (x : R) ^ (b + 1) *
      ((y⁻¹ : Rˣ) : R) ^ a) * hF + (E * (x : R) ^ (b + 1) * ((y⁻¹ : Rˣ) : R) ^ a * F *
      (algebraMap K R (u ^ (-(b : ℤ))) * y - algebraMap K R (u ^ (b : ℤ)) * ((y⁻¹ : Rˣ) : R))) * hs

/-- **`q`-Vandermonde identity for toral binomials.** For units `x`, `y` of a commutative
`K`-algebra and a parameter `u` with `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`,
`[xy; c choose m]_u = ∑_{a+b=m} u^(cb) [x; c choose a]_u x^b y^(-a) [y; 0 choose b]_u`. -/
theorem laurentEval_mul_toralBinomialPolynomial {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (c : ℤ) (x y : Rˣ) :
    laurentEval (x * y) (toralBinomialPolynomial u c m) =
      ∑ p ∈ antidiagonal m, u ^ (c * p.2) •
        (laurentEval x (toralBinomialPolynomial u c p.1) * (x : R) ^ p.2 *
          ((y⁻¹ : Rˣ) : R) ^ p.1 * laurentEval y (toralBinomialPolynomial u 0 p.2)) := by
  -- The summand is `vandermondeTerm u c x y p` by definition; the induction works with that form.
  change _ = ∑ p ∈ antidiagonal m, vandermondeTerm u c x y p
  induction m with
  | zero => simp [vandermondeTerm]
  | succ m ih =>
    have hd := hm m m.lt_succ_self
    have hu : u ≠ 0 := by rintro rfl; exact hm 0 (by omega) (by simp)
    -- Split `u^(a+b) - u^(-(a+b)) = u^b (u^a - u^(-a)) + u^(-a) (u^b - u^(-b))` into two sums.
    let δ : ℕ → K := fun n => u ^ (n : ℤ) - u ^ (-(n : ℤ))
    let A : ℕ × ℕ → R := fun p => (u ^ (p.2 : ℤ) * δ p.1) • vandermondeTerm u c x y p
    let B : ℕ × ℕ → R := fun p => (u ^ (-(p.1 : ℤ)) * δ p.2) • vandermondeTerm u c x y p
    -- Multiplying the `m`-th sum by the next numerator gives the shifted sums of `A` and `B`.
    have hstep : (∑ p ∈ antidiagonal m, vandermondeTerm u c x y p) *
        (u ^ (c - m) • (((x * y : Rˣ)) : R) - u ^ ((m : ℤ) - c) • (((x * y)⁻¹ : Rˣ) : R)) =
          ∑ p ∈ antidiagonal m, A (p.1 + 1, p.2) + ∑ p ∈ antidiagonal m, B (p.1, p.2 + 1) := by
      rw [sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun ⟨a, b⟩ hp => ?_
      rw [mem_antidiagonal] at hp
      subst hp
      simp only [A, B, δ, Units.val_mul, mul_inv, Nat.cast_add, Nat.cast_one]
      exact vandermondeTerm_mul (hm a (by omega)) (hm b (by omega)) c x y
    -- The shifted sums are the full sums over `antidiagonal (m + 1)`: the missing terms vanish.
    have hA : ∑ p ∈ antidiagonal m, A (p.1 + 1, p.2) = ∑ p ∈ antidiagonal (m + 1), A p := by
      rw [Nat.sum_antidiagonal_succ]; simp [A, δ]
    have hB : ∑ p ∈ antidiagonal m, B (p.1, p.2 + 1) = ∑ p ∈ antidiagonal (m + 1), B p := by
      rw [Nat.sum_antidiagonal_succ']; simp [B, δ]
    -- And `A p + B p = (u^(m+1) - u^(-(m+1))) • vandermondeTerm u c x y p` on that antidiagonal.
    have hAB : ∑ p ∈ antidiagonal (m + 1), (A p + B p) =
        (u ^ ((m : ℤ) + 1) - u ^ (-((m : ℤ) + 1))) •
          ∑ p ∈ antidiagonal (m + 1), vandermondeTerm u c x y p := by
      rw [smul_sum]
      refine sum_congr rfl fun p hp => ?_
      rw [mem_antidiagonal] at hp
      simp only [A, B, δ, ← add_smul]
      congr 1
      have hp' : (m : ℤ) + 1 = p.1 + p.2 := by omega
      rw [hp']
      simp only [mul_sub, ← zpow_add₀ hu]
      ring_nf
    rw [laurentEval_toralBinomialPolynomial_succ, ih fun s hs => hm s (by omega), mul_smul_comm,
      hstep, hA, hB, ← sum_add_distrib, hAB, inv_smul_smul₀ hd]

/-- **The `q`-Vandermonde identity for toral binomials, with two shifts**: for units `x`, `y` of a
commutative `K`-algebra and integers `c`, `d`, if `u^s ≠ u^(-s)` for `1 ≤ s ≤ m`, then
`[xy; c+d choose m]_u = ∑_{a+b=m} u^(cb-da) [x; c choose a]_u x^b y^(-a) [y; d choose b]_u`. -/
theorem laurentEval_mul_toralBinomialPolynomial_add {u : K} {m : ℕ}
    (hm : ∀ s < m, u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (c d : ℤ) (x y : Rˣ) :
    laurentEval (x * y) (toralBinomialPolynomial u (c + d) m) =
      ∑ p ∈ antidiagonal m, u ^ (c * p.2 - d * p.1) •
        (laurentEval x (toralBinomialPolynomial u c p.1) * (x : R) ^ p.2 *
          ((y⁻¹ : Rˣ) : R) ^ p.1 * laurentEval y (toralBinomialPolynomial u d p.2)) := by
  rcases m.eq_zero_or_pos with rfl | hpos
  · simp
  obtain ⟨u, rfl⟩ : IsUnit u :=
    isUnit_iff_ne_zero.mpr (by rintro rfl; exact hm 0 hpos (by simp))
  -- This is the identity with the shifts `c` and `0` at the units `x` and `u^d y`.
  have hxy : x * u ^ d • y = u ^ d • (x * y) :=
    Units.ext (by simp only [Units.val_mul, Units.val_smul, mul_smul_comm])
  have hy : (((u ^ d • y)⁻¹ : Rˣ) : R) = (u : K) ^ (-d) • ((y⁻¹ : Rˣ) : R) := by
    simp only [Units.smul_inv, ← zpow_neg, Units.val_smul, Units.smul_def,
      Units.val_zpow_eq_zpow_val]
  have h := laurentEval_mul_toralBinomialPolynomial hm c x (u ^ d • y)
  rw [hxy, laurentEval_zpow_smul_toralBinomialPolynomial] at h
  refine h.trans (sum_congr rfl fun p _ => ?_)
  rw [laurentEval_zpow_smul_toralBinomialPolynomial, zero_add, hy]
  simp only [sub_eq_add_neg, ← neg_mul, zpow_add₀ u.ne_zero, zpow_mul, zpow_natCast, smul_pow,
    mul_smul, mul_smul_comm, smul_mul_assoc]

/-- Peeling the first factor off `[K; c choose s+1]`:
`[K; c choose s+1] = [K; c-1 choose s] (u^c T - u^(-c) T⁻¹) / (u^(s+1) - u^(-(s+1)))`. -/
theorem toralBinomialPolynomial_succ' (u : K) (c : ℤ) (s : ℕ) :
    toralBinomialPolynomial u c (s + 1) = toralBinomialPolynomial u (c - 1) s *
      (C (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ *
        (C (u ^ c) * T 1 - C (u ^ (-c)) * T (-1))) := by
  induction s generalizing c with
  | zero => simp [toralBinomialPolynomial_succ]
  | succ s ih =>
    rw [toralBinomialPolynomial_succ, ih, toralBinomialPolynomial_succ (m := s)]
    have h1 : c - 1 - (s : ℤ) = c - ((s + 1 : ℕ) : ℤ) := by push_cast; ring
    have h2 : (s : ℤ) - (c - 1) = ((s + 1 : ℕ) : ℤ) - c := by push_cast; ring
    rw [h1, h2]
    push_cast
    ring

/-- The toral binomial identity behind Lusztig's commutation formula:
`[b+1] [K; c choose s+1] = [b-s] [K; c-1 choose s+1] + [K; c-1 choose s] [K; c+b-s choose 1]`
for all integers `b` and `c`, provided `u^(s+1) ≠ u^(-(s+1))`. -/
theorem C_quantumInteger_mul_toralBinomialPolynomial_succ {u : K} {s : ℕ}
    (hs : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) ≠ 0) (b c : ℤ) :
    C (quantumInteger u (b + 1)) * toralBinomialPolynomial u c (s + 1) =
      C (quantumInteger u (b - s)) * toralBinomialPolynomial u (c - 1) (s + 1) +
        toralBinomialPolynomial u (c - 1) s * toralBinomialPolynomial u (c + b - s) 1 := by
  have hu : u ≠ 0 := ne_zero_of_zpow_sub_zpow_neg_ne_zero hs
  -- `u^(s+1) - u^(-(s+1)) = (u - u⁻¹) [s+1]`
  have hd : u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)) =
      (u - u⁻¹) * quantumInteger u ((s : ℤ) + 1) := by
    rw [← Nat.cast_succ, sub_inv_mul_quantumInteger_natCast, zpow_neg, zpow_natCast, inv_pow]
  -- The two scalar identities, for the coefficients of `T` and `T⁻¹`.
  have e1 : quantumInteger u (b + 1) * u ^ c =
      quantumInteger u (b - s) * u ^ (c - 1 - s) +
        quantumInteger u ((s : ℤ) + 1) * u ^ (c + b - s) := by
    rw [show b + 1 = (b - s) + ((s : ℤ) + 1) by ring, quantumInteger_add,
      show c - 1 - (s : ℤ) = -((s : ℤ) + 1) + c by ring,
      show c + b - (s : ℤ) = (b - s) + c by ring, zpow_add₀ hu (-((s : ℤ) + 1)) c,
      zpow_add₀ hu (b - s) c]
    ring
  have e2 : quantumInteger u (b + 1) * u ^ (-c) =
      quantumInteger u (b - s) * u ^ ((s : ℤ) - (c - 1)) +
        quantumInteger u ((s : ℤ) + 1) * u ^ (-(c + b - s)) := by
    rw [show b + 1 = ((s : ℤ) + 1) + (b - s) by ring, quantumInteger_add,
      show (s : ℤ) - (c - 1) = ((s : ℤ) + 1) + -c by ring,
      show -(c + b - (s : ℤ)) = -(b - s) + -c by ring, zpow_add₀ hu ((s : ℤ) + 1) (-c),
      zpow_add₀ hu (-(b - s)) (-c)]
    ring
  have hinv : (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹ * quantumInteger u ((s : ℤ) + 1) =
      (u - u⁻¹)⁻¹ := by
    rw [hd, mul_inv, mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul (hd ▸ hs)), mul_one]
  rw [toralBinomialPolynomial_succ', toralBinomialPolynomial_succ (m := s),
    show (1 : ℕ) = 0 + 1 from rfl, toralBinomialPolynomial_succ, toralBinomialPolynomial_zero]
  simp only [Nat.cast_zero, zero_add, sub_zero, zero_sub, one_mul, zpow_one, zpow_neg_one]
  set d := (u ^ ((s : ℤ) + 1) - u ^ (-((s : ℤ) + 1)))⁻¹
  have e1' := congrArg (fun x => C (d * x)) e1
  have e2' := congrArg (fun x => C (d * x)) e2
  simp only [mul_add, ← mul_assoc, hinv] at e1' e2'
  simp only [map_add, map_mul] at e1' e2'
  linear_combination (toralBinomialPolynomial u (c - 1) s * T 1) * e1' -
    (toralBinomialPolynomial u (c - 1) s * T (-1)) * e2'

end Polynomial

section Value

variable {K : Type*} [Field K]

/-- The value of `[T; c choose m]_u` at `T = 1` is the signed Gaussian `[c choose m]` evaluated at
`u`, provided `[m]_u! ≠ 0`. -/
theorem laurentEval_one_toralBinomialPolynomial (u : Kˣ) (c : ℤ) {m : ℕ}
    (hm : quantumFactorial (u : K) m ≠ 0) :
    laurentEval (1 : Kˣ) (toralBinomialPolynomial (u : K) c m) =
      laurentEval u (signedLaurentQuantumBinomial c m) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm₀
  · simp
  have hu := sub_inv_ne_zero_of_quantumFactorial_ne_zero hm₀.ne' hm
  have hprod := congrArg (laurentEval u)
    (signedLaurentQuantumBinomial_mul_laurentQuantumFactorial c m)
  rw [map_mul, map_prod, laurentEval_laurentQuantumFactorial hu] at hprod
  simp only [laurentEval_laurentQuantumInteger hu] at hprod
  rw [laurentEval_toralBinomialPolynomial, eq_div_of_mul_eq hm hprod, quantumFactorial_def,
    ← prod_div_distrib]
  refine prod_congr rfl fun s _ => ?_
  simp only [Units.val_one, inv_one, mul_one]
  rw [quantumInteger_def, quantumInteger_def, div_div_div_cancel_right₀ hu,
    div_eq_inv_mul, neg_sub]

/-- The value of `[T; c choose m]_u` at `T = u^N` is the signed Gaussian `[N + c choose m]`
evaluated at `u`, provided `[m]_u! ≠ 0`. -/
theorem laurentEval_zpow_toralBinomialPolynomial (u : Kˣ) (N c : ℤ) {m : ℕ}
    (hm : quantumFactorial (u : K) m ≠ 0) :
    laurentEval (u ^ N) (toralBinomialPolynomial (u : K) c m) =
      laurentEval u (signedLaurentQuantumBinomial (N + c) m) := by
  rw [← laurentEval_one_toralBinomialPolynomial u _ hm, laurentEval_toralBinomialPolynomial,
    laurentEval_toralBinomialPolynomial]
  refine prod_congr rfl fun s _ => ?_
  simp only [Units.val_zpow_eq_zpow_val, Units.val_one, inv_one, mul_one, ← zpow_neg,
    ← zpow_add₀ u.ne_zero]
  ring_nf

variable [Algebra ℤ[T;T⁻¹] K]

/-- The value of `[T; c choose m]` at `T = 1` is the signed Gaussian `[c choose m]_v`, provided
`[m]_v! ≠ 0`. -/
theorem laurentEval_one_toralBinomialPolynomial_laurentParameter (c : ℤ) {m : ℕ}
    (hm : quantumFactorial (laurentParameter K) m ≠ 0) :
    laurentEval (1 : Kˣ) (toralBinomialPolynomial (laurentParameter K) c m) =
      algebraMap ℤ[T;T⁻¹] K (signedLaurentQuantumBinomial c m) := by
  have h := laurentEval_one_toralBinomialPolynomial (laurentParameterUnit K) c (m := m)
    (by rwa [val_laurentParameterUnit])
  rwa [val_laurentParameterUnit, ← algebraMap_eq_laurentEval_laurentParameter] at h

/-- The value of `[T; c choose m]` at `T = v^N` is the signed Gaussian `[N + c choose m]_v`,
provided `[m]_v! ≠ 0`: on a vector of weight `v^N` for `K_y`, the toral binomial
`[K_y; c choose m]` acts by this element of `ℤ[v, v⁻¹]`. -/
theorem laurentEval_zpow_toralBinomialPolynomial_laurentParameter (N c : ℤ) {m : ℕ}
    (hm : quantumFactorial (laurentParameter K) m ≠ 0) :
    laurentEval (laurentParameterUnit K ^ N) (toralBinomialPolynomial (laurentParameter K) c m) =
      algebraMap ℤ[T;T⁻¹] K (signedLaurentQuantumBinomial (N + c) m) := by
  have h := laurentEval_zpow_toralBinomialPolynomial (laurentParameterUnit K) N c (m := m)
    (by rwa [val_laurentParameterUnit])
  rwa [val_laurentParameterUnit, ← algebraMap_eq_laurentEval_laurentParameter] at h

/-- The value of `[T; c choose m]` in the parameter `v^d` at `T = (v^d)^N` is the signed Gaussian
`[N + c choose m]` in `v^d`, provided `[m]! ≠ 0` in `v^d`. For `d = 1` this is
`laurentEval_zpow_toralBinomialPolynomial_laurentParameter`. -/
theorem laurentEval_zpow_toralBinomialPolynomial_laurentParameter_pow (d : ℕ) (N c : ℤ) {m : ℕ}
    (hm : quantumFactorial (laurentParameter K ^ d) m ≠ 0) :
    laurentEval ((laurentParameterUnit K ^ d) ^ N)
        (toralBinomialPolynomial (laurentParameter K ^ d) c m) =
      algebraMap ℤ[T;T⁻¹] K (laurentEval ((isUnit_T (R := ℤ) d).unit)
        (signedLaurentQuantumBinomial (N + c) m)) := by
  have h := laurentEval_zpow_toralBinomialPolynomial (laurentParameterUnit K ^ d) N c (m := m)
    (by rwa [Units.val_pow_eq_pow_val, val_laurentParameterUnit])
  rwa [Units.val_pow_eq_pow_val, val_laurentParameterUnit, ← algebraMap_laurentEval_T] at h

/-- The value of `[T; 0 choose m]` at `T = v^k`, `k ∈ ℕ`, is the Laurent quantum binomial
`[k choose m]_v`, provided `[m]_v! ≠ 0`. -/
theorem laurentEval_pow_toralBinomialPolynomial_zero_laurentParameter (k : ℕ) {m : ℕ}
    (hm : quantumFactorial (laurentParameter K) m ≠ 0) :
    laurentEval (laurentParameterUnit K ^ k) (toralBinomialPolynomial (laurentParameter K) 0 m) =
      algebraMap ℤ[T;T⁻¹] K (laurentQuantumBinomial k m) := by
  have h := laurentEval_zpow_toralBinomialPolynomial_laurentParameter (k : ℤ) 0 hm
  rwa [zpow_natCast, add_zero, signedLaurentQuantumBinomial_natCast] at h

end Value


end TauCeti
