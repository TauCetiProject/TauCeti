/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Polynomial.Laurent.Basic
public import TauCeti.Algebra.Polynomial.Laurent.Detection
public import TauCeti.Algebra.Polynomial.Laurent.Symmetric
public import TauCeti.QuantumGroups.QuantumInteger.Basic
public import TauCeti.QuantumGroups.QuantumInteger.Chebyshev

import Mathlib.Tactic
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Algebra.Polynomial.Laurent.AlgebraMap
import TauCeti.Algebra.Polynomial.Laurent.Units
import TauCeti.QuantumGroups.QuantumInteger.Transcendental
import TauCeti.RingTheory.Polynomial.Chebyshev.Divisibility

/-!
# Quantum integers as Laurent polynomials

The symmetric quantum integer `[r]_q = (q^r - q^(-r)) / (q - q⁻¹)` of
`TauCeti/QuantumGroups/QuantumInteger/Basic.lean` is the value at `v = q` of a Laurent polynomial
with integer coefficients,

`[n]_v = v^(n-1) + v^(n-3) + ⋯ + v^(1-n)` for `n ≥ 0`, and `[-n]_v = -[n]_v`.

This file defines that Laurent polynomial `TauCeti.laurentQuantumInteger r` in `ℤ[v, v⁻¹]` as
`S_(r-1)(v + v⁻¹)`, where `S` is Mathlib's rescaled Chebyshev polynomial of the second kind
`Polynomial.Chebyshev.S`. It is characterized, without a denominator, by
`(v - v⁻¹) [r]_v = v^r - v^(-r)`. Evaluating it at a unit `q` of a field with `q - q⁻¹ ≠ 0` gives
the field quantum integer `[r]_q`, while evaluating it at `v = 1`, where the quotient formula
degenerates, gives the ordinary integer `r`. Writing matrix coefficients with these Laurent
polynomials therefore describes a family of representations at a generic parameter and its
classical specialization at `v = 1` at the same time.

## Main definitions

* `TauCeti.laurentQuantumInteger r`: the quantum integer `[r]_v` in `ℤ[v, v⁻¹]`.
* `TauCeti.laurentParameter K`: the image of `v` in a `ℤ[v, v⁻¹]`-algebra field `K`, generic
  when `ℤ[v, v⁻¹] → K` is injective (`TauCeti.isGenericQuantumParameter_laurentParameter`), and
  then even transcendental over `ℤ` (`TauCeti.transcendental_laurentParameter`).

## Main results

* `TauCeti.laurentQuantumInteger_neg`: `[-r]_v = -[r]_v`.
* `TauCeti.T_sub_T_neg_mul_laurentQuantumInteger`: `(v - v⁻¹) [r]_v = v^r - v^(-r)`.
* `TauCeti.laurentEval_laurentQuantumInteger`: the value at a unit `q` of a field with
  `q - q⁻¹ ≠ 0` is the quantum integer `[r]_q`.
* `TauCeti.laurentEval_one_laurentQuantumInteger`: the value at `v = 1` is `r`.
* `TauCeti.algebraMap_laurentEval_T`: evaluation at `T^d`, mapped to `K`, is evaluation at the
  power `v^d` of the parameter `v` of `K`.
* `TauCeti.map_algebraMap_laurentPolynomial_int`: a ring endomorphism of `K` which inverts the
  parameter restricts to `v ↦ v⁻¹` on the image of `ℤ[v, v⁻¹]`.
  `TauCeti.map_algebraMap_laurentPolynomial_rat` is the same for `ℚ[v, v⁻¹]`, for a map
  `ℚ[v, v⁻¹] → K` which sends the variable to `v`.
* `TauCeti.map_algebraMap_laurentPolynomial_int_mem_range`,
  `TauCeti.map_algebraMap_laurentPolynomial_rat_mem_range`: under these conditions it preserves the
  images of `ℤ[v, v⁻¹]` and `ℚ[v, v⁻¹]`.
* `TauCeti.laurentQuantumInteger_ne_zero`: `[n]_v` is nonzero for `n ≠ 0`.
* `TauCeti.laurentQuantumInteger_add`: the addition formula `[a + b]_v = v^a [b]_v + v^(-b) [a]_v`.
* `TauCeti.laurentQuantumInteger_sub`: `[a - b]_v = [a]_v [b + 1]_v - [a + 1]_v [b]_v`.
* `Units.laurentEval_laurentQuantumInteger_mul`: the product formula
  `[m n]_u = [m]_u [n]_{u^m}` at a unit `u` of a ring.
* `TauCeti.qInt_add_inv_eq_laurentEval`: the value of `[n]_v` at a unit `u` of a commutative ring
  is the quantum integer `TauCeti.qInt` at the loop parameter `u + u⁻¹`.
* `TauCeti.laurentQuantumInteger_natCast_eq_sum`: the expansion of `[n]_v` in monomials
  with exponents `2j + 1 - n` for `0 ≤ j < n`.
* `TauCeti.laurentQuantumInteger_two_mul_add_one_eq_sum_Icc`: the balanced expansion
  `[2n + 1]_v = ∑_{i=-n}^{n} v^(2i)`.
* `TauCeti.laurentEval_laurentQuantumInteger_of_sq_eq_one`: the value of `[m]_v` at a unit `w` with
  `w² = 1` is `w^(1 - m) m`.
* `TauCeti.qInt_add_inv_eq_sum`: evaluating this sum at a unit `q` gives the quantum integer
  at loop parameter `q + q⁻¹`, including at `q = ±1`.
* `TauCeti.sub_inv_mul_qInt_add_inv`: `(u - u⁻¹) [n] = uⁿ - u⁻ⁿ` at `δ = u + u⁻¹`.
* `TauCeti.qInt_add_inv_eq_quantumInteger`: at `q` in a field with `q - q⁻¹ ≠ 0`, the quantum
  integer at `δ = q + q⁻¹` is the field quantum integer `TauCeti.quantumInteger q n`.

## References

* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, Chapter 0, for
  the symmetric quantum integers as Laurent polynomials.
-/

public section

open LaurentPolynomial Polynomial.Chebyshev

namespace TauCeti

/-- The symmetric quantum integer `[r]_v` as a Laurent polynomial with integer coefficients,
`[r]_v = S_(r-1)(v + v⁻¹)` for the rescaled Chebyshev polynomial `S` of the second kind. Thus
`[n]_v = v^(n-1) + v^(n-3) + ⋯ + v^(1-n)` for `n ≥ 0`, and `[-n]_v = -[n]_v`. -/
noncomputable def laurentQuantumInteger (r : ℤ) : ℤ[T;T⁻¹] :=
  Polynomial.eval₂ C (T 1 + T (-1)) (S ℤ (r - 1))

/-- The Chebyshev expansion of the Laurent quantum integer, for signed indices. -/
theorem _root_.Int.laurentQuantumInteger_def (r : ℤ) :
    laurentQuantumInteger r = Polynomial.eval₂ C (T 1 + T (-1)) (S ℤ (r - 1)) := (rfl)

/-- The symmetric quantum integer is invariant under inversion of the Laurent variable. -/
@[simp]
theorem invert_laurentQuantumInteger (r : ℤ) :
    invert (laurentQuantumInteger r) = laurentQuantumInteger r := by
  rw [laurentQuantumInteger, ← AlgEquiv.coe_toAlgHom, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · ext z
    simp
  · simp [add_comm]

/-- `[0]_v = 0`. -/
@[simp]
theorem laurentQuantumInteger_zero : laurentQuantumInteger 0 = 0 := by
  simp [laurentQuantumInteger]

/-- `[1]_v = 1`. -/
@[simp]
theorem laurentQuantumInteger_one : laurentQuantumInteger 1 = 1 := by
  simp [laurentQuantumInteger]

/-- Negating the index negates the quantum integer: `[-r]_v = -[r]_v`. -/
@[simp]
theorem laurentQuantumInteger_neg (r : ℤ) :
    laurentQuantumInteger (-r) = -laurentQuantumInteger r := by
  rw [laurentQuantumInteger, laurentQuantumInteger, S_neg_sub_one, Polynomial.eval₂_neg]

/-- The quantum integer `[r]_v` is characterized by `(v - v⁻¹) [r]_v = v^r - v^(-r)`. -/
theorem T_sub_T_neg_mul_laurentQuantumInteger (r : ℤ) :
    (T 1 - T (-1)) * laurentQuantumInteger r = T r - T (-r) := by
  -- For a positive index this is the Chebyshev identity; negating the index negates both sides.
  have key : ∀ n : ℕ, (T 1 - T (-1)) * laurentQuantumInteger n = T n - T (-n) := by
    rintro (_ | n)
    · simp
    · simp [laurentQuantumInteger]
  rcases Int.eq_nat_or_neg r with ⟨n, rfl | rfl⟩
  · exact key n
  · rw [laurentQuantumInteger_neg, mul_neg, key, neg_neg, neg_sub]

/-- At `v = 1` the quantum integer `[r]_v` is the integer `r`. -/
@[simp]
theorem laurentEval_one_laurentQuantumInteger {A : Type*} [Ring A] (r : ℤ) :
    laurentEval (1 : Aˣ) (laurentQuantumInteger r) = r := by
  -- Evaluation at `v = 1` sends `v + v⁻¹` to `2`, and `S_n(2) = n + 1`.
  rw [← AlgHom.coe_toRingHom, laurentQuantumInteger, Polynomial.hom_eval₂]
  simp [one_add_one_eq_two, S_eval_two]

/-- The Laurent quantum integer `[n]_v` is nonzero for `n ≠ 0`, since its value at `v = 1` is
`n`. -/
theorem laurentQuantumInteger_ne_zero {n : ℤ} (hn : n ≠ 0) : laurentQuantumInteger n ≠ 0 :=
  fun h => hn (by simpa using congrArg (laurentEval (1 : ℤˣ)) h)

/-- The value of `[r]_v` at a unit `q` of a ring satisfies
`(q - q⁻¹) [r]_q = q^r - q^(-r)`. -/
theorem sub_inv_mul_laurentEval_laurentQuantumInteger {S : Type*} [Ring S] [Algebra ℤ S]
    (u : Sˣ) (r : ℤ) :
    ((u : S) - (u⁻¹ : Sˣ)) * laurentEval u (laurentQuantumInteger r) =
      ((u ^ r : Sˣ) : S) - ((u ^ (-r) : Sˣ) : S) := by
  have h := congrArg (laurentEval (R := ℤ) u) (T_sub_T_neg_mul_laurentQuantumInteger r)
  simpa only [map_mul, map_sub, laurentEval_T, zpow_one, zpow_neg_one] using h

/-- At a unit `q` of a field with `q - q⁻¹ ≠ 0`, the Laurent quantum integer `[r]_v` takes the
value `[r]_q`. -/
theorem laurentEval_laurentQuantumInteger {K : Type*} [Field K] {u : Kˣ}
    (hu : (u : K) - (u : K)⁻¹ ≠ 0) (r : ℤ) :
    laurentEval u (laurentQuantumInteger r) = quantumInteger (u : K) r := by
  have h := sub_inv_mul_laurentEval_laurentQuantumInteger u r
  rw [Units.val_inv_eq_inv_val, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val] at h
  rw [quantumInteger_def, eq_div_iff hu, mul_comm, h]

/-- At `δ = u + u⁻¹` for a unit `u`, the quantum integer `[n]` is the value at `u` of the Laurent
quantum integer `[n]_v`. -/
theorem qInt_add_inv_eq_laurentEval {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ) :
    qInt R (u + ↑u⁻¹) n = laurentEval u (laurentQuantumInteger n) := by
  rw [qInt_def, laurentQuantumInteger, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂,
    ← Polynomial.eval_map, map_S]
  simp

/-- The integral Laurent polynomial `[n]` is a sum of `n` monomials with coefficient one. -/
theorem laurentQuantumInteger_natCast_eq_sum (n : ℕ) :
    laurentQuantumInteger n = ∑ j ∈ Finset.range n, T (2 * (j : ℤ) + 1 - n) := by
  refine eq_of_forall_laurentEval_int_eq fun K _ u hu => ?_
  have hu' := hu.isGenericQuantumParameter.sub_inv_ne_zero
  simpa only [laurentEval_laurentQuantumInteger hu', map_sum, laurentEval_T,
    Units.val_zpow_eq_zpow_val] using quantumInteger_natCast_eq_sum hu' n

/-- **The balanced expansion of an odd quantum integer**: `[2n + 1]_v = ∑_{i=-n}^{n} v^(2i)`. -/
theorem laurentQuantumInteger_two_mul_add_one_eq_sum_Icc (n : ℕ) :
    laurentQuantumInteger (2 * n + 1) = ∑ i ∈ Finset.Icc (-(n : ℤ)) n, T (2 * i) := by
  rw [Finset.sum_Icc_neg_natCast_eq_sum_range]
  convert laurentQuantumInteger_natCast_eq_sum (2 * n + 1) using 3 <;> push_cast <;> ring

/-- At a unit `w` of a ring with `w² = 1`, the quantum integer `[m]` is the product of the unit
`w^(1 - m)` and `m`. -/
theorem laurentEval_laurentQuantumInteger_of_sq_eq_one {A : Type*} [Ring A] {w : Aˣ}
    (hw : w ^ 2 = 1) (m : ℤ) :
    laurentEval (R := ℤ) w (laurentQuantumInteger m) = ((w ^ (1 - m) : Aˣ) : A) * m := by
  have key (n : ℕ) : laurentEval (R := ℤ) w (laurentQuantumInteger n) =
      ((w ^ (1 - (n : ℤ)) : Aˣ) : A) * n := by
    have hj (j : ℕ) : laurentEval (R := ℤ) w (T (2 * (j : ℤ) + 1 - n)) =
        ((w ^ (1 - (n : ℤ)) : Aˣ) : A) := by
      rw [laurentEval_T, add_sub_assoc, zpow_add, zpow_mul, zpow_ofNat, hw, one_zpow, one_mul]
    rw [laurentQuantumInteger_natCast_eq_sum, map_sum, Finset.sum_congr rfl fun j _ => hj j,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, (Nat.cast_commute n _).eq]
  rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
  · rw [key, Int.cast_natCast]
  · have h : w ^ (1 - -(n : ℤ)) = w ^ (1 - (n : ℤ)) := by
      rw [show 1 - -(n : ℤ) = 1 - n + 2 * n by ring, zpow_add, zpow_mul, zpow_ofNat, hw, one_zpow,
        mul_one]
    rw [laurentQuantumInteger_neg, map_neg, key, h, Int.cast_neg, Int.cast_natCast, mul_neg]

/-- If `v² = 1` in a ring `R` that is an algebra over `ℤ[v, v⁻¹]`, and the integer `m` is zero in
`R`, then the quantum integer `[m]` in any parameter `v^d` is zero in `R`. -/
theorem algebraMap_laurentEval_laurentQuantumInteger_eq_zero {R : Type*} [Ring R]
    [Algebra ℤ[T;T⁻¹] R] (hq : algebraMap ℤ[T;T⁻¹] R (T 1) ^ 2 = 1) (d : ℕ) {m : ℤ}
    (hm : (m : R) = 0) :
    algebraMap ℤ[T;T⁻¹] R (laurentEval (genericUnit ℤ ^ d) (laurentQuantumInteger m)) = 0 := by
  obtain ⟨u, hu⟩ := (isUnit_T (R := ℤ) 1).map (algebraMap ℤ[T;T⁻¹] R)
  have hu2 : u ^ 2 = 1 := Units.ext (by simpa [hu] using hq)
  rw [algebraMap_eq_laurentEval u hu.symm, Units.laurentEval_laurentEval_genericUnit_pow,
    laurentEval_laurentQuantumInteger_of_sq_eq_one
      (by rw [← pow_mul, mul_comm, pow_mul, hu2, one_pow]), hm, mul_zero]

/-- At a unit of a commutative ring, the quantum integer at loop parameter `q + q⁻¹`
is the sum of the corresponding integer powers of `q`. -/
theorem qInt_add_inv_eq_sum {R : Type*} [CommRing R] (q : Rˣ) (n : ℕ) :
    qInt R (q + ↑q⁻¹) n = ∑ j ∈ Finset.range n, ↑(q ^ (2 * (j : ℤ) + 1 - n)) := by
  rw [qInt_add_inv_eq_laurentEval, laurentQuantumInteger_natCast_eq_sum, map_sum]
  simp only [laurentEval_T]

/-- **The `q`-side characterization of the quantum integers**: at `δ = u + u⁻¹` for a unit `u`,
`(u - u⁻¹) [n] = uⁿ - u⁻ⁿ`. -/
theorem sub_inv_mul_qInt_add_inv {R : Type*} [CommRing R] (u : Rˣ) (n : ℕ) :
    ((u : R) - ↑u⁻¹) * qInt R (u + ↑u⁻¹) n = (u : R) ^ n - (↑u⁻¹ : R) ^ n := by
  simpa [qInt_add_inv_eq_laurentEval] using sub_inv_mul_laurentEval_laurentQuantumInteger u n

/-- At a parameter `q` of a field with `q - q⁻¹ ≠ 0`, the quantum integer at `δ = q + q⁻¹` is the
field quantum integer `[n]_q = (qⁿ - q⁻ⁿ) / (q - q⁻¹)`. -/
theorem qInt_add_inv_eq_quantumInteger {K : Type*} [Field K] {q : K} (hq : q - q⁻¹ ≠ 0)
    (n : ℕ) : qInt K (q + q⁻¹) n = quantumInteger q n := by
  have h := qInt_add_inv_eq_laurentEval (Units.mk0 q (ne_zero_of_sub_inv_ne_zero hq)) n
  rw [laurentEval_laurentQuantumInteger (by simpa using hq)] at h
  simpa using h

/-- The addition formula `[a + b]_v = v^a [b]_v + v^(-b) [a]_v`. -/
theorem laurentQuantumInteger_add (a b : ℤ) :
    laurentQuantumInteger (a + b) =
      T a * laurentQuantumInteger b + T (-b) * laurentQuantumInteger a := by
  refine eq_of_forall_laurentEval_int_eq fun K _ u hu => ?_
  simp only [map_add, map_mul, laurentEval_T,
    laurentEval_laurentQuantumInteger hu.isGenericQuantumParameter.sub_inv_ne_zero,
    Units.val_zpow_eq_zpow_val, quantumInteger_add]

/-- The subtraction formula `[a - b]_v = [a]_v [b + 1]_v - [a + 1]_v [b]_v`. -/
theorem laurentQuantumInteger_sub (a b : ℤ) :
    laurentQuantumInteger (a - b) =
      laurentQuantumInteger a * laurentQuantumInteger (b + 1) -
        laurentQuantumInteger (a + 1) * laurentQuantumInteger b := by
  refine eq_of_forall_laurentEval_int_eq fun K _ u hu => ?_
  simp only [map_sub, map_mul,
    laurentEval_laurentQuantumInteger hu.isGenericQuantumParameter.sub_inv_ne_zero,
    quantumInteger_sub]

/-- **The product formula for quantum integers**: `[m n]_u = [m]_u [n]_{u^m}` at a unit `u` of a
ring. -/
theorem _root_.Units.laurentEval_laurentQuantumInteger_mul {A : Type*} [Ring A] (u : Aˣ)
    (m n : ℤ) :
    laurentEval (R := ℤ) u (laurentQuantumInteger (m * n)) =
      laurentEval (R := ℤ) u (laurentQuantumInteger m) *
        laurentEval (R := ℤ) (u ^ m) (laurentQuantumInteger n) := by
  -- In `ℤ[v, v⁻¹]` this is `S_(mn-1) = S_(m-1) · (S_(n-1) ∘ C_m)`, since
  -- `C_m(v + v⁻¹) = v^m + v^(-m)`.
  have h : laurentQuantumInteger (m * n) = laurentQuantumInteger m *
      Polynomial.eval₂ LaurentPolynomial.C (T m + T (-m)) (S ℤ (n - 1)) := by
    rw [laurentQuantumInteger, laurentQuantumInteger, S_mul_sub_one, Polynomial.eval₂_mul,
      Polynomial.eval₂_comp, eval₂_C_add_T_neg]
  rw [h, map_mul]
  congr 1
  simp only [laurentQuantumInteger, ← AlgHom.coe_toRingHom, Polynomial.hom_eval₂]
  congr 1
  · exact RingHom.ext_int _ _
  · simp

/-! ### The image of `v` in a field -/

section Parameter

variable (K : Type*) [Field K] [Algebra ℤ[T;T⁻¹] K]

/-- The image `v ∈ K` of the variable `T` of `ℤ[v, v⁻¹] = ℤ[T;T⁻¹]` in a `ℤ[T;T⁻¹]`-algebra field,
for instance the field of fractions `ℚ(v)`. -/
noncomputable def laurentParameter : K := algebraMap ℤ[T;T⁻¹] K (T 1)

theorem laurentParameter_def : laurentParameter K = algebraMap ℤ[T;T⁻¹] K (T 1) := (rfl)

/-- The Laurent monomial `T n` maps to `v ^ n`. -/
@[simp] theorem algebraMap_T_eq_laurentParameter_zpow (n : ℤ) :
    algebraMap ℤ[T;T⁻¹] K (T n) = laurentParameter K ^ n :=
  LaurentPolynomial.algebraMap_T_zpow n

theorem laurentParameter_ne_zero : laurentParameter K ≠ 0 :=
  ((LaurentPolynomial.isUnit_T 1).map (algebraMap ℤ[T;T⁻¹] K)).ne_zero

/-- The image `v = laurentParameter K` of the variable, as a unit of `K`. -/
noncomputable def laurentParameterUnit : Kˣ :=
  Units.mk0 (laurentParameter K) (laurentParameter_ne_zero K)

@[simp] theorem val_laurentParameterUnit : (laurentParameterUnit K : K) = laurentParameter K :=
  (rfl)

variable {K}

/-- The map `ℤ[v, v⁻¹] → K` is evaluation at the unit `v = laurentParameter K`. -/
theorem algebraMap_eq_laurentEval_laurentParameter (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] K p = laurentEval (laurentParameterUnit K) p :=
  algebraMap_eq_laurentEval (laurentParameterUnit K)
    (by rw [val_laurentParameterUnit, laurentParameter_def]) p

variable (K) in
/-- When `ℤ[v, v⁻¹] → K` is injective, `v` is transcendental over `ℤ`. -/
theorem transcendental_laurentParameter [FaithfulSMul ℤ[T;T⁻¹] K] :
    Transcendental ℤ (laurentParameter K) := by
  rw [← val_laurentParameterUnit, ← Units.laurentEval_injective_iff_transcendental]
  intro p q h
  exact FaithfulSMul.algebraMap_injective ℤ[T;T⁻¹] K <| by
    simpa only [algebraMap_eq_laurentEval_laurentParameter] using h

variable (K) in
/-- When `ℤ[v, v⁻¹] → K` is injective, `v` is not a root of unity. -/
theorem isGenericQuantumParameter_laurentParameter [FaithfulSMul ℤ[T;T⁻¹] K] :
    IsGenericQuantumParameter (laurentParameter K) :=
  (transcendental_laurentParameter K).isGenericQuantumParameter

/-- A ring endomorphism of `K` which inverts `v` restricts to `v ↦ v⁻¹` on the image of
`ℤ[v, v⁻¹]`. -/
theorem map_algebraMap_laurentPolynomial_int {σ : K →+* K}
    (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹) (a : ℤ[T;T⁻¹]) :
    σ (algebraMap ℤ[T;T⁻¹] K a) = algebraMap ℤ[T;T⁻¹] K (invert a) :=
  map_algebraMap_eq_algebraMap_invert (fun r => by simp) (by simp [hσ]) a

/-- A ring endomorphism of `K` which inverts the parameter preserves the image of `ℤ[v, v⁻¹]`. -/
theorem map_algebraMap_laurentPolynomial_int_mem_range {σ : K →+* K}
    (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹) (a : ℤ[T;T⁻¹]) :
    σ (algebraMap ℤ[T;T⁻¹] K a) ∈ (algebraMap ℤ[T;T⁻¹] K).range :=
  ⟨invert a, (map_algebraMap_laurentPolynomial_int hσ a).symm⟩

/-- A ring endomorphism of `K` which inverts `v` restricts to `v ↦ v⁻¹` on the image of
`ℚ[v, v⁻¹]`, for a map `ℚ[v, v⁻¹] → K` which sends the variable to `v`. -/
theorem map_algebraMap_laurentPolynomial_rat [Algebra ℚ[T;T⁻¹] K] {σ : K →+* K}
    (hT : algebraMap ℚ[T;T⁻¹] K (T 1) = laurentParameter K)
    (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹) (a : ℚ[T;T⁻¹]) :
    σ (algebraMap ℚ[T;T⁻¹] K a) = algebraMap ℚ[T;T⁻¹] K (invert a) :=
  map_algebraMap_eq_algebraMap_invert
    (DFunLike.congr_fun (Subsingleton.elim (σ.comp ((algebraMap ℚ[T;T⁻¹] K).comp C))
      ((algebraMap ℚ[T;T⁻¹] K).comp C)))
    (by rw [algebraMap_T_zpow (-1), hT, hσ, zpow_neg_one]) a

/-- A ring endomorphism of `K` which inverts `v` preserves the image of `ℚ[v, v⁻¹]`, for a map
`ℚ[v, v⁻¹] → K` which sends the variable to `v`. -/
theorem map_algebraMap_laurentPolynomial_rat_mem_range [Algebra ℚ[T;T⁻¹] K] {σ : K →+* K}
    (hT : algebraMap ℚ[T;T⁻¹] K (T 1) = laurentParameter K)
    (hσ : σ (laurentParameter K) = (laurentParameter K)⁻¹) (a : ℚ[T;T⁻¹]) :
    σ (algebraMap ℚ[T;T⁻¹] K a) ∈ (algebraMap ℚ[T;T⁻¹] K).range :=
  ⟨invert a, (map_algebraMap_laurentPolynomial_rat hT hσ a).symm⟩

variable (K) in
/-- Evaluation at `T^d ∈ ℤ[T;T⁻¹]`, mapped to `K`, is evaluation at the power `v^d` of the
parameter `v` of `K`. -/
theorem algebraMap_laurentEval_T (d : ℕ) (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] K (laurentEval ((isUnit_T (R := ℤ) d).unit) p) =
      laurentEval (laurentParameterUnit K ^ d) p := by
  have hu : Units.map ((algebraMap ℤ[T;T⁻¹] K).toIntAlgHom : ℤ[T;T⁻¹] →* K)
      (isUnit_T (R := ℤ) d).unit = laurentParameterUnit K ^ d := Units.ext (by simp)
  rw [← hu, ← comp_laurentEval, AlgHom.comp_apply, RingHom.toIntAlgHom_apply]
  -- The two sides differ in the `ℤ`-algebra structure of `ℤ[T;T⁻¹]`, which is unique.
  congr!

/-- Evaluation at `T^d` in `ℤ[v, v⁻¹]`, followed by `ℤ[v, v⁻¹] → K`, is evaluation at `v^d`. This is
`algebraMap_laurentEval_T` with the unit `T^d` written as a power of `genericUnit ℤ`. -/
theorem algebraMap_laurentEval_genericUnit_pow (d : ℕ) (p : ℤ[T;T⁻¹]) :
    algebraMap ℤ[T;T⁻¹] K (laurentEval (R := ℤ) (genericUnit ℤ ^ d) p) =
      laurentEval (R := ℤ) (laurentParameterUnit K ^ d) p := by
  have h : genericUnit ℤ ^ d = (isUnit_T (R := ℤ) d).unit :=
    Units.ext (by simp [genericUnit_val, T_pow])
  rw [h, algebraMap_laurentEval_T]

/-- All integer powers of `v` come from `R`, if `ℤ[v, v⁻¹] → R → K` is a scalar tower. -/
theorem laurentParameter_zpow_mem_range {R : Type*} [CommSemiring R] [Algebra R K]
    [Algebra ℤ[T;T⁻¹] R] [IsScalarTower ℤ[T;T⁻¹] R K] (n : ℤ) :
    laurentParameter K ^ n ∈ Set.range (algebraMap R K) :=
  ⟨algebraMap ℤ[T;T⁻¹] R (T n), by
    rw [← IsScalarTower.algebraMap_apply, algebraMap_T_eq_laurentParameter_zpow]⟩

/-- All integer powers of `v^d` come from `R`, if `ℤ[v, v⁻¹] → R → K` is a scalar tower. -/
theorem laurentParameter_pow_zpow_mem_range {R : Type*} [CommSemiring R] [Algebra R K]
    [Algebra ℤ[T;T⁻¹] R] [IsScalarTower ℤ[T;T⁻¹] R K] (d : ℕ) (n : ℤ) :
    (laurentParameter K ^ d) ^ n ∈ Set.range (algebraMap R K) := by
  rw [← zpow_natCast, ← zpow_mul]
  exact laurentParameter_zpow_mem_range _

/-- Every `ℤ[v, v⁻¹]`-subalgebra of a `K`-algebra is stable under multiplication by `v^n`. -/
theorem laurentParameter_zpow_smul_mem {B : Type*} [Semiring B] [Algebra K B]
    [Algebra ℤ[T;T⁻¹] B] [IsScalarTower ℤ[T;T⁻¹] K B] {S : Subalgebra ℤ[T;T⁻¹] B} (n : ℤ)
    {x : B} (hx : x ∈ S) : laurentParameter K ^ n • x ∈ S := by
  rw [← algebraMap_T_eq_laurentParameter_zpow, algebraMap_smul]
  exact S.smul_mem hx _

/-- Every `ℤ[v, v⁻¹]`-subalgebra of a `K`-algebra is stable under multiplication by `(v^d)^n`. -/
theorem laurentParameter_pow_zpow_smul_mem {B : Type*} [Semiring B] [Algebra K B]
    [Algebra ℤ[T;T⁻¹] B] [IsScalarTower ℤ[T;T⁻¹] K B] {S : Subalgebra ℤ[T;T⁻¹] B} (d : ℕ)
    (n : ℤ) {x : B} (hx : x ∈ S) : (laurentParameter K ^ d) ^ n • x ∈ S := by
  rw [← zpow_natCast, ← zpow_mul]
  exact laurentParameter_zpow_smul_mem _ hx

end Parameter

end TauCeti
