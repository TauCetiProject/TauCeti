/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.BigOperators.Finset.Range
import TauCeti.Algebra.LinearRecurrence.VariableCoefficient
import TauCeti.Algebra.Polynomial.PowChar
import TauCeti.Algebra.Polynomial.Roots
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Hypergeometric terms

A sequence `t : ℕ → K` over a field `K` of characteristic zero is a *hypergeometric term* when
there are polynomials `p ≠ 0` and `q` with `p(k) t(k + 1) = q(k) t(k)` for every `k : ℕ`, so that
the shift quotient `t(k + 1) / t(k)` is the rational function `q / p` wherever `p(k) t(k) ≠ 0`
(Petkovšek–Wilf–Zeilberger, *A = B*, p. 77). The relation is required at every `k`, not only
where the quotient is defined; finitely many exceptional `k` are absorbed by multiplying `p` and
`q` by the descending Pochhammer polynomial `X (X - 1) ⋯ (X - N + 1)`, which vanishes at
`0, …, N - 1` (`isHypergeometricTerm_iff_eventually`).

Hypergeometric terms are the objects of symbolic summation (Gosper's algorithm, Zeilberger's
creative telescoping). This file gives their basic theory:

* `IsHypergeometricTerm` and its eventual form `isHypergeometricTerm_iff_eventually`;
* the dichotomy `IsHypergeometricTerm.eventually_eq_zero_or_eventually_ne_zero`: a hypergeometric
  term is eventually zero or eventually nonzero;
* uniqueness of the shift quotient, `mul_eq_mul_of_shift_relation`;
* closure under products, reciprocals (with `0⁻¹ = 0`), quotients, dilations
  `k ↦ t (u k + v)` (Kauers–Paule, *The Concrete Tetrahedron*, p. 92), rational multiples
  (`IsHypergeometricTerm.of_eval_mul_eq`) and forward differences
  (`IsHypergeometricTerm.fwdDiff`);
* the criterion `IsHypergeometricTerm.isHypergeometricTerm_add_iff`: the sum of two eventually
  nonzero hypergeometric terms is hypergeometric if and only if they are *similar*, that is,
  rational multiples of each other for all sufficiently large indices (Kauers–Paule, p. 93);
* the standard terms `zᵏ`, `P(k)`, `k!`, `(a)ₖ` and `C(n, k)`.

The definition makes sense over every field, but the theory needs characteristic zero: over a
field of characteristic `ℓ > 0` the nonzero polynomial `X ^ ℓ - X` vanishes at every natural
number, so every sequence is a hypergeometric term (`isHypergeometricTerm_of_charP`). The
theorems that need it assume `[CharZero K]`; the closure properties hold over every field,
trivially in positive characteristic (`isHypergeometricTerm_of_charZero_imp`).

## References

* M. Petkovšek, H. S. Wilf, D. Zeilberger, *A = B*, A K Peters, 1996, p. 77.
* M. Kauers, P. Paule, *The Concrete Tetrahedron*, Springer, 2011, Section 5.2, pp. 90–94.
* B. Braams, `lean-COMB` (<https://github.com/bjbraams/lean-COMB>),
  `COMB/Hypergeometric/Gosper.lean`: the predicate `COMB.IsHypergeometricTerm`, the same relation
  over every field, which preceded `IsHypergeometricTerm`.
-/

public section

open Filter Polynomial

namespace TauCeti

variable {K : Type*} [Field K] {s t : ℕ → K}

/-- A sequence `t : ℕ → K` is a *hypergeometric term* if `p(k) t(k + 1) = q(k) t(k)` for every
`k : ℕ`, for some polynomials `p ≠ 0` and `q` (Petkovšek–Wilf–Zeilberger, *A = B*, p. 77).

The notion is meant for fields of characteristic zero, where the theory of this file lives: over
a field of characteristic `ℓ > 0` the nonzero polynomial `X ^ ℓ - X` vanishes at every natural
number, so every sequence is a hypergeometric term (`isHypergeometricTerm_of_charP`).

The same relation is the predicate `COMB.IsHypergeometricTerm` of B. Braams' `lean-COMB`
(<https://github.com/bjbraams/lean-COMB>). -/
def IsHypergeometricTerm (t : ℕ → K) : Prop :=
  ∃ p q : K[X], p ≠ 0 ∧ ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k

/-- Unfolding `IsHypergeometricTerm`. -/
theorem isHypergeometricTerm_iff :
    IsHypergeometricTerm t ↔
      ∃ p q : K[X], p ≠ 0 ∧ ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k :=
  Iff.rfl

/-- The defining relation of a hypergeometric term may be required for large `k` only. -/
theorem isHypergeometricTerm_iff_eventually :
    IsHypergeometricTerm t ↔
      ∃ p q : K[X], p ≠ 0 ∧
        ∀ᶠ k : ℕ in atTop, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k := by
  refine ⟨fun ⟨p, q, hp, h⟩ ↦ ⟨p, q, hp, Eventually.of_forall h⟩, fun ⟨p, q, hp, h⟩ ↦ ?_⟩
  obtain ⟨N, hN⟩ := exists_forall_descPochhammer_mul_of_eventually (f := fun k ↦ t (k + 1)) h
  exact ⟨_, _, mul_ne_zero (monic_descPochhammer N).ne_zero hp, hN⟩

/-- A sequence that eventually agrees with a hypergeometric term is a hypergeometric term. -/
theorem IsHypergeometricTerm.congr_eventually (ht : IsHypergeometricTerm t)
    (hst : ∀ᶠ k : ℕ in atTop, s k = t k) : IsHypergeometricTerm s := by
  obtain ⟨p, q, hp, h⟩ := ht
  refine isHypergeometricTerm_iff_eventually.2 ⟨p, q, hp, ?_⟩
  filter_upwards [hst, (tendsto_add_atTop_nat 1).eventually hst] with k hk hk1
  rw [hk, hk1, h]

/-- An eventually zero sequence is a hypergeometric term. -/
theorem isHypergeometricTerm_of_eventually_eq_zero (ht : ∀ᶠ k : ℕ in atTop, t k = 0) :
    IsHypergeometricTerm t :=
  isHypergeometricTerm_iff_eventually.2 ⟨1, 0, one_ne_zero, by
    filter_upwards [ht, (tendsto_add_atTop_nat 1).eventually ht] with k hk hk1
    simp [hk, hk1]⟩

/-- Over a field of prime characteristic `ℓ` every sequence is a hypergeometric term, with
`p = q = X ^ ℓ - X`, which vanishes at every natural number
(`Polynomial.eval_natCast_X_pow_sub_X`). This is why the theory of hypergeometric terms is
developed in characteristic zero. -/
theorem isHypergeometricTerm_of_charP (ℓ : ℕ) [Fact ℓ.Prime] [CharP K ℓ] (t : ℕ → K) :
    IsHypergeometricTerm t :=
  ⟨X ^ ℓ - X, X ^ ℓ - X, X_pow_sub_X_ne_zero (Fact.out : ℓ.Prime).one_lt,
    fun k ↦ by rw [eval_natCast_X_pow_sub_X ℓ, zero_mul, zero_mul]⟩

/-- To show that a sequence is a hypergeometric term it suffices to do so in characteristic zero:
every field has characteristic zero or prime characteristic, and in the latter case every
sequence is a hypergeometric term (`isHypergeometricTerm_of_charP`). -/
theorem isHypergeometricTerm_of_charZero_imp (h : CharZero K → IsHypergeometricTerm t) :
    IsHypergeometricTerm t := by
  obtain hK | ⟨ℓ, _, _⟩ := CharP.exists' K
  exacts [h hK, isHypergeometricTerm_of_charP ℓ t]

/-- In characteristic zero a hypergeometric term is eventually zero or eventually nonzero. -/
theorem IsHypergeometricTerm.eventually_eq_zero_or_eventually_ne_zero [CharZero K]
    (ht : IsHypergeometricTerm t) :
    (∀ᶠ k : ℕ in atTop, t k = 0) ∨ ∀ᶠ k : ℕ in atTop, t k ≠ 0 := by
  obtain ⟨p, q, hp, h⟩ := ht
  rcases eq_or_ne q 0 with rfl | hq
  · -- `p(k) t(k + 1) = 0` gives `t (k + 1) = 0` for large `k`, hence `t k = 0` for large `k`.
    have h1 := eventually_eq_zero_of_eventually_eval_natCast_mul_eq_zero (t := fun k ↦ t (k + 1))
      hp (.of_forall fun k ↦ (h k).trans (by simp))
    have h2 : ∀ᶠ k in map (· + 1) atTop, t k = 0 := eventually_map.2 h1
    rw [map_add_atTop_eq_nat] at h2
    exact .inl h2
  -- Beyond the natural roots of `p` and `q`, `t (k + 1) = 0 ↔ t k = 0`.
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((eventually_atTop_not_isRoot_natCast hp).and
    (eventually_atTop_not_isRoot_natCast hq))
  have key : ∀ k ≥ N, (t k = 0 ↔ t N = 0) := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← ih, ← mul_eq_zero_iff_left (mt IsRoot.def.2 (hN k hk).1), h k,
        mul_eq_zero_iff_left (mt IsRoot.def.2 (hN k hk).2)]
  by_cases htN : t N = 0
  · exact .inl (eventually_atTop.2 ⟨N, fun k hk ↦ (key k hk).2 htN⟩)
  · exact .inr (eventually_atTop.2 ⟨N, fun k hk ↦ (key k hk).not.2 htN⟩)

/-- In characteristic zero the shift quotient `q / p` of a sequence with infinitely many nonzero
values is unique: two relations `p(k) t(k + 1) = q(k) t(k)` and `p'(k) t(k + 1) = q'(k) t(k)`
holding for large `k` give `p q' = p' q`. -/
theorem mul_eq_mul_of_shift_relation {R : Type*} [CommRing R] [IsDomain R] [CharZero R]
    {t : ℕ → R} {p q p' q' : R[X]} (ht : ∃ᶠ k : ℕ in atTop, t k ≠ 0)
    (h : ∀ᶠ k : ℕ in atTop, p.eval (k : R) * t (k + 1) = q.eval (k : R) * t k)
    (h' : ∀ᶠ k : ℕ in atTop, p'.eval (k : R) * t (k + 1) = q'.eval (k : R) * t k) :
    p * q' = p' * q := by
  rw [← sub_eq_zero]
  refine eq_zero_of_eventually_eval_natCast_mul_eq_zero ht ?_
  filter_upwards [h, h'] with k hk hk'
  simp only [eval_sub, eval_mul]
  linear_combination p'.eval (k : R) * hk - p.eval (k : R) * hk'

/-! ### Closure properties -/

/-- Products of hypergeometric terms are hypergeometric terms (Kauers–Paule, p. 92). -/
theorem IsHypergeometricTerm.mul (hs : IsHypergeometricTerm s) (ht : IsHypergeometricTerm t) :
    IsHypergeometricTerm (s * t) := by
  obtain ⟨p, q, hp, h⟩ := hs
  obtain ⟨p', q', hp', h'⟩ := ht
  refine ⟨p * p', q * q', mul_ne_zero hp hp', fun k ↦ ?_⟩
  simp only [Pi.mul_apply, eval_mul]
  linear_combination p'.eval (k : K) * t (k + 1) * h k + q.eval (k : K) * s k * h' k

/-- Scalar multiples of hypergeometric terms are hypergeometric terms. -/
theorem IsHypergeometricTerm.const_smul (ht : IsHypergeometricTerm t) (c : K) :
    IsHypergeometricTerm (c • t) := by
  obtain ⟨p, q, hp, h⟩ := ht
  refine ⟨p, q, hp, fun k ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  linear_combination c * h k

/-- The reciprocal `t⁻¹` of a hypergeometric term, with Lean's `0⁻¹ = 0`, is a hypergeometric
term (Kauers–Paule, p. 92). -/
theorem IsHypergeometricTerm.inv (ht : IsHypergeometricTerm t) : IsHypergeometricTerm t⁻¹ := by
  refine isHypergeometricTerm_of_charZero_imp fun _ ↦ ?_
  rcases ht.eventually_eq_zero_or_eventually_ne_zero with h0 | h0
  · exact isHypergeometricTerm_of_eventually_eq_zero (by filter_upwards [h0] with k hk; simp [hk])
  obtain ⟨p, q, hp, h⟩ := ht
  have h1 := (tendsto_add_atTop_nat 1).eventually h0
  have hq : q ≠ 0 := by
    rintro rfl
    exact hp (eq_zero_of_eventually_eval_natCast_mul_eq_zero (t := fun k ↦ t (k + 1))
      h1.frequently (.of_forall fun k ↦ (h k).trans (by simp)))
  refine isHypergeometricTerm_iff_eventually.2 ⟨q, p, hq, ?_⟩
  filter_upwards [h0, h1] with k hk hk1
  simp only [Pi.inv_apply]
  field_simp
  linear_combination -h k

/-- The quotient `s / t` of hypergeometric terms, with Lean's `x / 0 = 0`, is a hypergeometric
term. -/
theorem IsHypergeometricTerm.div (hs : IsHypergeometricTerm s)
    (ht : IsHypergeometricTerm t) : IsHypergeometricTerm (s / t) := by
  simpa only [div_eq_mul_inv] using hs.mul ht.inv

/-- The dilations `k ↦ t (u k + v)` of a hypergeometric term are hypergeometric terms, with the
relation `∏_{i<u} p(u k + v + i) · t(u (k + 1) + v) = ∏_{i<u} q(u k + v + i) · t(u k + v)`
(Kauers–Paule, p. 92). For `u = 0` the sequence is constant. -/
theorem IsHypergeometricTerm.comp_mul_add (ht : IsHypergeometricTerm t) (u v : ℕ) :
    IsHypergeometricTerm fun k ↦ t (u * k + v) := by
  refine isHypergeometricTerm_of_charZero_imp fun _ ↦ ?_
  obtain ⟨p, q, hp, h⟩ := ht
  -- the shifts `X ↦ u X + v + i` appearing in the products
  let L : ℕ → K[X] := fun i ↦ C (u : K) * X + C ((v + i : ℕ) : K)
  have hL (k i : ℕ) : (L i).eval (k : K) = ((u * k + v + i : ℕ) : K) := by
    simp only [L, eval_add, eval_mul, eval_C, eval_X]
    push_cast
    ring
  refine ⟨∏ i ∈ Finset.range u, p.comp (L i), ∏ i ∈ Finset.range u, q.comp (L i),
    Finset.prod_ne_zero_iff.2 fun i hi ↦ ?_, fun k ↦ ?_⟩
  · rw [Ne, comp_eq_zero_iff, not_or]
    refine ⟨hp, fun ⟨_, hC⟩ ↦ ?_⟩
    have hu : (u : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.zero_lt_of_lt (Finset.mem_range.1 hi)).ne'
    have hdeg := congrArg natDegree hC
    rw [natDegree_linear hu, natDegree_C] at hdeg
    exact one_ne_zero hdeg
  · simp only [eval_prod, eval_comp, hL]
    have hidx : u * (k + 1) + v = (u * k + v) + u := by ring
    rw [hidx]
    exact prod_range_mul_eq_prod_range_mul h (u * k + v) u

/-! ### Standard terms -/

/-- Geometric sequences `zᵏ` are hypergeometric terms, with `(p, q) = (1, z)`. -/
theorem isHypergeometricTerm_pow (z : K) : IsHypergeometricTerm fun k ↦ z ^ k :=
  ⟨1, C z, one_ne_zero, fun k ↦ by simp [pow_succ, mul_comm]⟩

/-- The values `P(k)` of a polynomial form a hypergeometric term, with
`(p, q) = (P, P(X + 1))` for `P ≠ 0` and `(p, q) = (1, 0)` for `P = 0`. -/
theorem _root_.Polynomial.isHypergeometricTerm_eval (P : K[X]) :
    IsHypergeometricTerm fun k ↦ P.eval (k : K) := by
  rcases eq_or_ne P 0 with rfl | hP
  · exact ⟨1, 0, one_ne_zero, fun k ↦ by simp⟩
  · exact ⟨P, P.comp (X + 1), hP, fun k ↦ by simp [mul_comm]⟩

/-- The sequence `k ↦ 1 / (k + a)ᵐ`, with `0⁻¹ = 0`, is a hypergeometric term. -/
theorem isHypergeometricTerm_inv_add_pow (a : K) (m : ℕ) :
    IsHypergeometricTerm fun k : ℕ ↦ (((k : K) + a) ^ m)⁻¹ := by
  convert ((X + C a) ^ m).isHypergeometricTerm_eval.inv using 1
  ext k
  simp

/-- Factorials `k!` form a hypergeometric term, with `(p, q) = (1, X + 1)`. -/
theorem isHypergeometricTerm_factorial : IsHypergeometricTerm fun k ↦ (k.factorial : K) :=
  ⟨1, X + 1, one_ne_zero, fun k ↦ by simp [Nat.factorial_succ]⟩

/-- Rising factorials `(a)ₖ = a (a + 1) ⋯ (a + k - 1)` form a hypergeometric term, with
`(p, q) = (1, X + a)`. -/
theorem isHypergeometricTerm_ascPochhammer_eval (a : K) :
    IsHypergeometricTerm fun k ↦ (ascPochhammer K k).eval a :=
  ⟨1, X + C a, one_ne_zero, fun k ↦ by simp [ascPochhammer_succ_eval, mul_comm, add_comm]⟩

/-- For fixed `n`, the binomial coefficients `C(n, k)` form a hypergeometric term in `k`, with
`(p, q) = (X + 1, n - X)`: `(k + 1) C(n, k + 1) = (n - k) C(n, k)` for every `k`, both sides
vanishing for `k ≥ n`. -/
theorem _root_.Nat.isHypergeometricTerm_choose (n : ℕ) :
    IsHypergeometricTerm fun k ↦ (n.choose k : K) := by
  refine ⟨X + 1, C (n : K) - X, X_add_C_ne_zero 1, fun k ↦ ?_⟩
  simp only [eval_add, eval_X, eval_one, eval_sub, eval_C]
  rcases le_or_gt k n with hk | hk
  · have := congrArg (Nat.cast : ℕ → K) (Nat.choose_succ_right_eq n k)
    push_cast [hk] at this
    linear_combination this
  · simp [Nat.choose_eq_zero_of_lt hk, Nat.choose_eq_zero_of_lt (hk.trans (Nat.lt_succ_self k))]

/-! ### Rational multiples and forward differences -/

/-- A rational multiple of a hypergeometric term is a hypergeometric term: if `t` is one and
`P(k) s(k) = Q(k) t(k)` for large `k` with `P ≠ 0`, then so is `s`. In characteristic zero, `s` is
eventually `(Q / P) t`; in positive characteristic every sequence is a hypergeometric term
(`isHypergeometricTerm_of_charP`). -/
theorem IsHypergeometricTerm.of_eval_mul_eq (ht : IsHypergeometricTerm t) {P Q : K[X]}
    (hP : P ≠ 0) (h : ∀ᶠ k : ℕ in atTop, P.eval (k : K) * s k = Q.eval (k : K) * t k) :
    IsHypergeometricTerm s := by
  refine isHypergeometricTerm_of_charZero_imp fun _ ↦ ?_
  refine ((Q.isHypergeometricTerm_eval.div P.isHypergeometricTerm_eval).mul
    ht).congr_eventually ?_
  filter_upwards [eventually_atTop_not_isRoot_natCast hP, h] with k hk hk'
  simp only [Pi.mul_apply, Pi.div_apply]
  rw [IsRoot.def] at hk
  field_simp
  linear_combination hk'

/-- The forward difference `k ↦ t (k + h) - t k` of a hypergeometric term `t` is a hypergeometric
term. If `p(k) t(k + 1) = q(k) t(k)`, it is `((Q - P) / P) t` wherever `P(k) ≠ 0`, for
`P = ∏_{i<h} p(X + i)` and `Q = ∏_{i<h} q(X + i)`. -/
theorem IsHypergeometricTerm.fwdDiff (ht : IsHypergeometricTerm t) (h : ℕ) :
    IsHypergeometricTerm (fwdDiff h t) := by
  -- iterating the relation `h` times gives `P(k) t(k + h) = Q(k) t(k)`
  obtain ⟨P, Q, hP, key⟩ : ∃ P Q : K[X], P ≠ 0 ∧
      ∀ k : ℕ, P.eval (k : K) * t (k + h) = Q.eval (k : K) * t k := by
    obtain ⟨p, q, hp, hpq⟩ := ht
    refine ⟨∏ i ∈ Finset.range h, p.comp (X + C (i : K)),
      ∏ i ∈ Finset.range h, q.comp (X + C (i : K)),
      Finset.prod_ne_zero_iff.2 fun i _ ↦ comp_X_add_C_ne_zero_iff.2 hp, fun k ↦ ?_⟩
    simpa only [eval_prod, eval_comp, eval_add, eval_X, eval_C, Nat.cast_add] using
      prod_range_mul_eq_prod_range_mul hpq k h
  refine ht.of_eval_mul_eq (Q := Q - P) hP (.of_forall fun k ↦ ?_)
  simp only [_root_.fwdDiff, eval_sub]
  linear_combination key k

/-! ### Sums and similarity -/

/-- If `t` is a hypergeometric term and `P(k) s(k) = Q(k) t(k)` for large `k` with `P ≠ 0`, then
`s + t` is a hypergeometric term: `P(k) (s + t)(k) = (Q + P)(k) t(k)` for large `k`, so `s + t`
is a rational multiple of `t` (`IsHypergeometricTerm.of_eval_mul_eq`). -/
theorem IsHypergeometricTerm.add_of_eval_mul_eq (ht : IsHypergeometricTerm t)
    {P Q : K[X]} (hP : P ≠ 0)
    (h : ∀ᶠ k : ℕ in atTop, P.eval (k : K) * s k = Q.eval (k : K) * t k) :
    IsHypergeometricTerm (s + t) := by
  refine ht.of_eval_mul_eq (Q := Q + P) hP ?_
  filter_upwards [h] with k hk
  simp only [Pi.add_apply, eval_add]
  linear_combination hk

/-- If two eventually nonzero sequences satisfy the same first-order relation
`p(k) x(k + 1) = q(k) x(k)` for every `k`, with `p ≠ 0`, then they are similar: there are nonzero
polynomials `P`, `Q` with `P(k) s(k) = Q(k) t(k)` for every `k`. -/
private theorem exists_similar_of_shift_relation [CharZero K] {p q : K[X]} (hp : p ≠ 0)
    (hs₀ : ∀ᶠ k : ℕ in atTop, s k ≠ 0) (ht₀ : ∀ᶠ k : ℕ in atTop, t k ≠ 0)
    (hs : ∀ k : ℕ, p.eval (k : K) * s (k + 1) = q.eval (k : K) * s k)
    (ht : ∀ k : ℕ, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k) :
    ∃ P Q : K[X], P ≠ 0 ∧ Q ≠ 0 ∧ ∀ k : ℕ, P.eval (k : K) * s k = Q.eval (k : K) * t k := by
  -- The ratio `s / t` is constant from some `N` with `s N, t N ≠ 0` on.
  obtain ⟨N, key, hsN, htN⟩ := ((eventually_forall_ge_mul_eq_mul_of_mul_eq_mul
    ((eventually_atTop_not_isRoot_natCast hp).mono fun _ ↦ mt IsRoot.def.2)
    (.of_forall hs) (.of_forall ht)).and (hs₀.and ht₀)).exists
  obtain ⟨M, hM⟩ := exists_forall_descPochhammer_mul_of_eventually (P := C (t N)) (Q := C (s N))
    (f := s) (g := t) (eventually_atTop.2 ⟨N, fun k hk ↦ by simpa using key k hk⟩)
  exact ⟨_, _, mul_ne_zero (monic_descPochhammer M).ne_zero (C_ne_zero.2 htN),
    mul_ne_zero (monic_descPochhammer M).ne_zero (C_ne_zero.2 hsN), hM⟩

/-- In characteristic zero the sum of two eventually nonzero hypergeometric terms is a
hypergeometric term if and only if they are *similar*: `P(k) s(k) = Q(k) t(k)` for every `k`,
for some polynomials `P, Q ≠ 0` (Kauers–Paule, p. 93). -/
theorem IsHypergeometricTerm.isHypergeometricTerm_add_iff [CharZero K]
    (hs : IsHypergeometricTerm s) (ht : IsHypergeometricTerm t)
    (hs₀ : ∀ᶠ k : ℕ in atTop, s k ≠ 0) (ht₀ : ∀ᶠ k : ℕ in atTop, t k ≠ 0) :
    IsHypergeometricTerm (s + t) ↔
      ∃ P Q : K[X], P ≠ 0 ∧ Q ≠ 0 ∧ ∀ k : ℕ, P.eval (k : K) * s k = Q.eval (k : K) * t k := by
  refine ⟨fun hst ↦ ?_, fun ⟨P, Q, hP, _, h⟩ ↦
    ht.add_of_eval_mul_eq hP (.of_forall h)⟩
  obtain ⟨p, q, hp, h⟩ := hs
  obtain ⟨p', q', hp', h'⟩ := ht
  obtain ⟨p'', q'', hp'', h''⟩ := hst
  -- Comparing the three relations gives `A(k) s(k) = B(k) t(k)` for every `k`.
  have key (k : ℕ) : (p' * (p'' * q - q'' * p)).eval (k : K) * s k =
      (p * (q'' * p' - p'' * q')).eval (k : K) * t k := by
    have := h'' k
    simp only [Pi.add_apply] at this
    simp only [eval_mul, eval_sub]
    linear_combination p.eval (k : K) * p'.eval (k : K) * this -
      p'.eval (k : K) * p''.eval (k : K) * h k - p.eval (k : K) * p''.eval (k : K) * h' k
  by_cases hA : p' * (p'' * q - q'' * p) = 0 <;> by_cases hB : p * (q'' * p' - p'' * q') = 0
  · -- `A = B = 0`: the three shift quotients agree, and `s / t` is eventually constant.
    rw [mul_eq_zero, sub_eq_zero] at hA hB
    have hA := hA.resolve_left hp'
    have hB := hB.resolve_left hp
    have hqp : q * p' = q' * p := by
      refine mul_left_cancel₀ hp'' ?_
      linear_combination p' * hA + p * hB
    refine exists_similar_of_shift_relation (mul_ne_zero hp hp') hs₀ ht₀ (q := q * p')
      (fun k ↦ ?_) fun k ↦ ?_
    · simp only [eval_mul]
      linear_combination p'.eval (k : K) * h k
    · rw [hqp]
      simp only [eval_mul]
      linear_combination p.eval (k : K) * h' k
  · exact absurd (eq_zero_of_eventually_eval_natCast_mul_eq_zero ht₀.frequently
      (.of_forall fun k ↦ by rw [← key, hA, eval_zero, zero_mul])) hB
  · exact absurd (eq_zero_of_eventually_eval_natCast_mul_eq_zero hs₀.frequently
      (.of_forall fun k ↦ by rw [key, hB, eval_zero, zero_mul])) hA
  · exact ⟨_, _, hA, hB, key⟩

/-- Let `p(k) t(k + 1) = q(k) t(k)` eventually, where `deg p ≠ deg q` and `t` has infinitely many
nonzero values. Then `k ↦ t(k) + R(k)` is not a hypergeometric term for any polynomial `R ≠ 0`. -/
theorem not_isHypergeometricTerm_add_eval [CharZero K] {p q R : K[X]}
    (h : ∀ᶠ k : ℕ in atTop, p.eval (k : K) * t (k + 1) = q.eval (k : K) * t k)
    (ht : ∃ᶠ k : ℕ in atTop, t k ≠ 0) (hdeg : p.natDegree ≠ q.natDegree) (hR : R ≠ 0) :
    ¬IsHypergeometricTerm fun k : ℕ ↦ t k + R.eval (k : K) := by
  intro hsum
  have hp : p ≠ 0 := by
    rintro rfl
    have hq : q ≠ 0 := by
      rintro rfl
      exact hdeg rfl
    exact ht ((eventually_eq_zero_of_eventually_eval_natCast_mul_eq_zero hq
      (h.mono fun _ hk ↦ by simpa using hk.symm)).mono fun _ ↦ not_not.2)
  have hth : IsHypergeometricTerm t :=
    isHypergeometricTerm_iff_eventually.2 ⟨p, q, hp, h⟩
  have ht₀ : ∀ᶠ k : ℕ in atTop, t k ≠ 0 :=
    hth.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h0 ↦ ht (h0.mono fun _ ↦ by simp)
  -- `t` would be the rational function `Q R / P`
  obtain ⟨P, Q, hP, hQ, hPQ⟩ := (hth.isHypergeometricTerm_add_iff R.isHypergeometricTerm_eval ht₀
    ((eventually_atTop_not_isRoot_natCast hR).mono fun _ ↦ mt IsRoot.def.2)).1 hsum
  set S := Q * R
  have hS : S ≠ 0 := mul_ne_zero hQ hR
  have hrel : p * P * taylor 1 S = taylor 1 P * q * S := by
    refine eq_of_eventually_eval_natCast_eq (h.mono fun k hk ↦ ?_)
    have h1 := hPQ (k + 1)
    push_cast at h1
    simp only [S, eval_mul, taylor_eval]
    linear_combination -p.eval (k : K) * P.eval (k : K) * h1 +
      P.eval ((k : K) + 1) * P.eval (k : K) * hk + P.eval ((k : K) + 1) * q.eval (k : K) * hPQ k
  have hT {F : K[X]} (hF : F ≠ 0) : taylor 1 F ≠ 0 := by simpa using hF
  have hq : q ≠ 0 := by
    rintro rfl
    exact mul_ne_zero (mul_ne_zero hp hP) (hT hS) (by simpa using hrel)
  have hd := congrArg natDegree hrel
  rw [natDegree_mul (mul_ne_zero hp hP) (hT hS), natDegree_mul hp hP,
    natDegree_mul (mul_ne_zero (hT hP) hq) hS, natDegree_mul (hT hP) hq, natDegree_taylor,
    natDegree_taylor] at hd
  lia

end TauCeti
