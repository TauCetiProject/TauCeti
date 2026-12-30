/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Ring.QPochhammer.Polynomial

/-!
# The Cho–Yamauchi weight

For a parameter `q` in a commutative ring and `a : ℕ`, the Cho–Yamauchi weight is the polynomial
`m_q(a; X) = ∏_{i < a} (1 - (-q) ^ i X)`, the `q`-Pochhammer polynomial `(X; -q)_a` with base
`-q`. Over an unramified quadratic extension `F / F₀` with `q = #k_{F₀}`, the normalized local
density polynomial of an integral hermitian lattice `L` is the finite sum over the integral
overlattices `L'` of `L` of `X ^ (2 length(L' / L)) m_q(t(L'); X)`, where `t(L')` is the number of
nonzero fundamental invariants of `L'`; at `X = (-q) ^ (-k)` the weight `m_q(t(L'); X)` is the
primitive part of the density of `L'` in the self-dual lattice of rank `rank L + k`, divided by
the density of the self-dual lattice of rank `rank L` in it. The negative derivative
`-m_q(a; X)'` at `X = 1` is the derivative weight: for a full-rank lattice in a nonsplit space,
where no integral overlattice has type `0`, the central derivative of the density is the sum of
the derivative weights of the types of the integral overlattices. That derivative weight is `0`
for `a = 0` and `∏_{i = 1}^{a - 1} (1 - (-q) ^ i) = (-q; -q)_{a - 1}` for `a ≥ 1`.

The sign of the base is part of the definition: the factors are `1 - (-q) ^ i X`, not
`1 - q ^ i X`. No hypothesis on `q` is needed for the polynomial identities here; the density
interpretation takes `q` to be the residue cardinality.

## Main definitions

* `TauCeti.choYamauchiWeight q a`: the polynomial `m_q(a; X) = (X; -q)_a`.

## Main results

* `TauCeti.choYamauchiWeight_succ`: `m_q(a + 1; X) = m_q(a; X) (1 - (-q) ^ a X)`.
* `TauCeti.map_choYamauchiWeight`: compatibility with coefficient change, so the weight over `ℤ`
  specializes to the weight over any commutative ring.
* `TauCeti.X_pow_mul_choYamauchiWeight_ne_zero`: over a nontrivial ring, `X ^ n m_q(a; X) ≠ 0`.
* `TauCeti.choYamauchiWeight_eval_one`: `m_q(a; 1) = 0` for `a ≠ 0`.
* `TauCeti.choYamauchiWeight_eval_one_eq_ite`: `m_q(a; 1)` is `1` for `a = 0` and `0` otherwise.
* `TauCeti.derivative_choYamauchiWeight_succ_eval_one`: the derivative weight
  `-m_q(a + 1; X)'` at `X = 1` is `(-q; -q)_a = ∏_{i = 1}^{a} (1 - (-q) ^ i)`.

## References

* Sungmun Cho and Takuya Yamauchi, *A reformulation of the Siegel series and intersection
  numbers*, Math. Ann. 377 (2020), §3.
* Chao Li and Wei Zhang, *Kudla–Rapoport cycles and derivatives of local densities*,
  J. Amer. Math. Soc. 35 (2022), §3.5, before Theorem 3.5.1.
-/

public section

namespace TauCeti

open Polynomial Finset

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The Cho–Yamauchi weight `m_q(a; X) = ∏_{i < a} (1 - (-q) ^ i X)`, the `q`-Pochhammer
polynomial `(X; -q)_a` with base `-q`. -/
noncomputable def choYamauchiWeight (q : R) (a : ℕ) : R[X] :=
  qPochhammer X (C (-q)) a

/-- The Cho–Yamauchi weight is the `q`-Pochhammer polynomial `(X; -q)_a`. -/
theorem choYamauchiWeight_eq_qPochhammer (q : R) (a : ℕ) :
    choYamauchiWeight q a = qPochhammer X (C (-q)) a :=
  (rfl)

/-- The product formula `m_q(a; X) = ∏_{i < a} (1 - (-q) ^ i X)`. -/
theorem choYamauchiWeight_def (q : R) (a : ℕ) :
    choYamauchiWeight q a = ∏ i ∈ range a, (1 - C ((-q) ^ i) * X) := by
  simp only [choYamauchiWeight_eq_qPochhammer, qPochhammer_def, C_pow, mul_comm X]

/-- The empty weight is `m_q(0; X) = 1`. -/
@[simp]
theorem choYamauchiWeight_zero (q : R) : choYamauchiWeight q 0 = 1 := by
  simp [choYamauchiWeight_eq_qPochhammer]

/-- `m_q(1; X) = 1 - X`. -/
@[simp]
theorem choYamauchiWeight_one (q : R) : choYamauchiWeight q 1 = 1 - X := by
  simp [choYamauchiWeight_eq_qPochhammer]

/-- Splitting off the last factor: `m_q(a + 1; X) = m_q(a; X) (1 - (-q) ^ a X)`. -/
theorem choYamauchiWeight_succ (q : R) (a : ℕ) :
    choYamauchiWeight q (a + 1) = choYamauchiWeight q a * (1 - C ((-q) ^ a) * X) := by
  simp only [choYamauchiWeight_def, prod_range_succ]

/-- Splitting off the first factor: `m_q(a + 1; X) = (1 - X) ∏_{i < a} (1 - (-q) ^ (i + 1) X)`. -/
theorem choYamauchiWeight_succ' (q : R) (a : ℕ) :
    choYamauchiWeight q (a + 1) = (1 - X) * ∏ i ∈ range a, (1 - C ((-q) ^ (i + 1)) * X) := by
  rw [choYamauchiWeight_def, prod_range_succ']
  simp [mul_comm]

/-- Coefficient change commutes with the Cho–Yamauchi weight. -/
@[simp]
theorem map_choYamauchiWeight (f : R →+* S) (q : R) (a : ℕ) :
    (choYamauchiWeight q a).map f = choYamauchiWeight (f q) a := by
  simp [choYamauchiWeight_eq_qPochhammer]

/-- Evaluating the Cho–Yamauchi weight at `x` gives the `q`-Pochhammer product `(x; -q)_a`. -/
@[simp]
theorem eval_choYamauchiWeight (q x : R) (a : ℕ) :
    (choYamauchiWeight q a).eval x = qPochhammer x (-q) a := by
  simp [choYamauchiWeight_eq_qPochhammer]

/-- Over a nontrivial ring, `X ^ n m_q(a; X)` is nonzero: its coefficient of `X ^ n` is
`m_q(a; 0) = 1`. -/
theorem X_pow_mul_choYamauchiWeight_ne_zero [Nontrivial R] (q : R) (n a : ℕ) :
    X ^ n * choYamauchiWeight q a ≠ 0 := by
  intro h
  have := congrArg (·.coeff n) h
  simp [coeff_X_pow_mul', coeff_zero_eq_eval_zero, qPochhammer_def] at this

/-- A nonempty Cho–Yamauchi weight vanishes at `X = 1`, the root of its first factor. -/
theorem choYamauchiWeight_eval_one (q : R) {a : ℕ} (ha : a ≠ 0) :
    (choYamauchiWeight q a).eval 1 = 0 := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha
  simp

/-- The value of the Cho–Yamauchi weight at `X = 1` is `1` for `a = 0` and `0` otherwise. -/
theorem choYamauchiWeight_eval_one_eq_ite (q : R) (a : ℕ) :
    (choYamauchiWeight q a).eval 1 = if a = 0 then 1 else 0 := by
  split_ifs with ha
  · rw [ha, choYamauchiWeight_zero, eval_one]
  · exact choYamauchiWeight_eval_one q ha

/-- The derivative weight of a nonempty type: `-m_q(a + 1; X)'` at `X = 1` is
`(-q; -q)_a = ∏_{i = 1}^{a} (1 - (-q) ^ i)` (see `TauCeti.qPochhammer_self`). The empty type has
derivative weight `0`, since `m_q(0; X) = 1`. -/
@[simp]
theorem derivative_choYamauchiWeight_succ_eval_one (q : R) (a : ℕ) :
    (derivative (choYamauchiWeight q (a + 1))).eval 1 = -qPochhammer (-q) (-q) a := by
  rw [choYamauchiWeight_eq_qPochhammer, derivative_qPochhammer_X_succ_eval_one]

/-! ### Reference values -/

/-- `m_q(2; X) = (1 - X) (1 + q X)`. -/
example (q : R) : choYamauchiWeight q 2 = (1 - X) * (1 + C q * X) := by
  rw [choYamauchiWeight_succ', prod_range_one]
  simp [sub_eq_add_neg]

/-- The derivative weights of the types `0, 1, 2, 3` are `0, 1, 1 + q` and `(1 + q) (1 - q ^ 2)`. -/
example (q : R) :
    (derivative (choYamauchiWeight q 0)).eval 1 = 0 ∧
      -(derivative (choYamauchiWeight q 1)).eval 1 = 1 ∧
      -(derivative (choYamauchiWeight q 2)).eval 1 = 1 + q ∧
      -(derivative (choYamauchiWeight q 3)).eval 1 = (1 + q) * (1 - q ^ 2) := by
  simp only [derivative_choYamauchiWeight_succ_eval_one, choYamauchiWeight_zero, derivative_one,
    eval_zero, neg_neg, qPochhammer_def, prod_range_succ, prod_range_zero]
  exact ⟨trivial, trivial, by ring, by ring⟩

end TauCeti
