/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import TauCeti.Algebra.MvPolynomial.Funext

/-!
# Representing polynomials and the degree of a Boolean function

A real polynomial `p` in the variables of `ι` *represents* a Boolean function
`f : (ι → Bool) → Bool` when, at every point `x` of the cube, encoded in `ℝ^ι` by the `0`/`1`
vector `bit x`, the value of `p` is `1` where `f` is `true` and `0` where `f` is `false`. The
*degree* `deg(f)` of `f` is the least total degree of a polynomial that represents `f`.

Lowering every positive exponent of a polynomial to `1` does not change its values on the cube
and does not raise its total degree, so every value of the degree is attained by a multilinear
polynomial, that is one of degree at most `1` in each variable (Mathlib's
`MvPolynomial.restrictDegree ι ℝ 1`). On a finite cube a multilinear polynomial is determined by
its values there (by the combinatorial Nullstellensatz), so each Boolean function has exactly one
multilinear representing polynomial, and the total degree of that polynomial is `deg(f)`. In
particular `deg(f)` is at most the number of variables, and it vanishes exactly on the constant
functions.

The degree is one of the complexity measures of Boolean functions that are polynomially related
to the decision-tree complexity; the coefficients of the multilinear representative carry the
information used by the polynomial method.

## Main definitions

* `TauCeti.Represents p f`: the polynomial `p` represents the Boolean function `f`.
* `TauCeti.degree f`: the least total degree of a polynomial representing `f`.

## Main results

* `MvPolynomial.exists_mem_restrictDegree_totalDegree_le_eval_bit_eq`: every polynomial agrees on
  the cube with a multilinear polynomial of no larger total degree.
* `TauCeti.eq_zero_of_mem_restrictDegree_of_eval_bit_eq_zero`: a multilinear polynomial in
  finitely many variables that vanishes on the cube is zero.
* `TauCeti.existsUnique_represents`: on a finite cube exactly one multilinear polynomial
  represents a given Boolean function.
* `TauCeti.totalDegree_eq_degree`: the total degree of the multilinear representing polynomial
  of `f` is `deg(f)`.
* `TauCeti.degree_le_iff`, `TauCeti.degree_le_card`, `TauCeti.degree_eq_zero_iff`: the degree
  is attained, is at most the number of variables, and vanishes exactly on constant functions.
* `TauCeti.degree_not`: negating a Boolean function does not change its degree.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Definitions 3 and 4 and Lemma 1.
-/

public section

open MvPolynomial

variable {ι : Type*}

/-! ### Multilinear polynomials on the cube -/

namespace MvPolynomial

/-- Every real polynomial agrees on the cube with a multilinear polynomial of no larger total
degree: the polynomial obtained by lowering every positive exponent to `1`. -/
theorem exists_mem_restrictDegree_totalDegree_le_eval_bit_eq (q : MvPolynomial ι ℝ) :
    ∃ p ∈ restrictDegree ι ℝ 1, p.totalDegree ≤ q.totalDegree ∧
      ∀ x, eval (TauCeti.bit x) p = eval (TauCeti.bit x) q := by
  -- Lower every exponent of a monomial to at most `1`.
  let T : (ι →₀ ℕ) → (ι →₀ ℕ) := fun m ↦ m.mapRange (fun k ↦ min k 1) (by simp)
  refine ⟨∑ m ∈ q.support, monomial (T m) (q.coeff m), ?_, ?_, fun x ↦ ?_⟩
  · refine Submodule.sum_mem _ fun m _ ↦ ?_
    rw [restrictDegree, monomial_mem_restrictSupport]
    exact Or.inl fun i ↦ by simp [T]
  · refine totalDegree_finsetSum_le fun m hm ↦ (totalDegree_monomial_le _ _).trans ?_
    refine le_trans ?_ (le_totalDegree hm)
    rw [Finsupp.sum_mapRange_index (by simp)]
    exact Finset.sum_le_sum fun i _ ↦ min_le_left _ _
  · conv_rhs => rw [q.as_sum]
    simp only [map_sum, eval_monomial]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg _ ?_
    rw [Finsupp.prod_mapRange_index (by simp)]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hmi : m i ≠ 0 := Finsupp.mem_support_iff.1 hi
    beta_reduce
    rw [min_eq_right (Nat.one_le_iff_ne_zero.2 hmi), pow_one]
    cases h : x i <;> simp [h, hmi]

end MvPolynomial

namespace TauCeti

/-- A multilinear polynomial in finitely many variables that vanishes at every point of the cube
is zero. -/
theorem eq_zero_of_mem_restrictDegree_of_eval_bit_eq_zero [Finite ι] {p : MvPolynomial ι ℝ}
    (hp : p ∈ restrictDegree ι ℝ 1) (h : ∀ x, eval (bit x) p = 0) : p = 0 := by
  rw [mem_restrictDegree] at hp
  by_contra hne
  obtain ⟨y, hy, hne⟩ := exists_natCast_eval_ne_zero_of_degreeOf_le hne (B := fun _ ↦ 1)
    fun i ↦ degreeOf_le_iff.2 fun m hm ↦ hp m hm i
  have hy' : (fun i ↦ (y i : ℝ)) = bit fun i ↦ decide (y i = 1) := by
    ext i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hy i) with h | h <;> simp [h]
  exact hne (hy' ▸ h _)

/-! ### Representing polynomials -/

/-- A real polynomial `p` *represents* a Boolean function `f` when at every point `x` of the
cube the value of `p` at the `0`/`1` vector `bit x` is `1` if `f x` is `true` and `0` if `f x`
is `false`. -/
def Represents (p : MvPolynomial ι ℝ) (f : (ι → Bool) → Bool) : Prop :=
  ∀ x, eval (bit x) p = if f x then 1 else 0

/-- The defining property of a representing polynomial. -/
theorem represents_iff {p : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool} :
    Represents p f ↔ ∀ x, eval (bit x) p = if f x then 1 else 0 := by
  rw [Represents]

namespace Represents

variable {p q : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool}

/-- The value of a representing polynomial at a point of the cube. -/
theorem eval_bit (h : Represents p f) (x : ι → Bool) :
    eval (bit x) p = if f x then 1 else 0 :=
  represents_iff.1 h x

/-- If `p` represents `f`, then `1 - p` represents the negation of `f`. -/
theorem one_sub (h : Represents p f) : Represents (1 - p) fun x ↦ !f x :=
  represents_iff.2 fun x ↦ by
    rw [map_sub, map_one, h.eval_bit]
    cases f x <;> simp

/-- On a finite cube, two multilinear polynomials that represent the same Boolean function are
equal. -/
theorem unique [Finite ι] (hpf : Represents p f) (hqf : Represents q f)
    (hp : p ∈ restrictDegree ι ℝ 1) (hq : q ∈ restrictDegree ι ℝ 1) : p = q :=
  sub_eq_zero.1 <| eq_zero_of_mem_restrictDegree_of_eval_bit_eq_zero (sub_mem hp hq) fun x ↦ by
    rw [map_sub, hpf.eval_bit, hqf.eval_bit, sub_self]

end Represents

/-- A constant polynomial represents the constant Boolean function with the corresponding
value. -/
theorem represents_C_ite (b : Bool) :
    Represents (C (if b then 1 else 0) : MvPolynomial ι ℝ) fun _ ↦ b :=
  represents_iff.2 fun _ ↦ by rw [eval_C]

/-- Every Boolean function on a finite cube is represented by a polynomial whose total degree is
at most the number of variables. -/
theorem exists_represents_totalDegree_le_card [Fintype ι] (f : (ι → Bool) → Bool) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ Fintype.card ι ∧ Represents p f := by
  classical
  let g : (ι → Bool) → ℝ := fun x ↦ if f x then 1 else 0
  refine ⟨∑ S : Finset ι, C (pseudoBoolCoeff g S) * ∏ i ∈ S, X i, ?_, represents_iff.2 fun x ↦ ?_⟩
  · refine totalDegree_finsetSum_le fun S _ ↦ (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, zero_add]
    refine (totalDegree_finsetProd _ _).trans ?_
    simp only [totalDegree_X, Finset.sum_const, smul_eq_mul, mul_one]
    exact S.card_le_univ
  · simp only [map_sum, map_mul, eval_C, map_prod, eval_X]
    exact sum_pseudoBoolCoeff_mul_prod_bit g x

/-- **Uniqueness of the multilinear representation.** On a finite cube exactly one multilinear
polynomial, that is one of degree at most `1` in each variable, represents a given Boolean
function. -/
theorem existsUnique_represents [Finite ι] (f : (ι → Bool) → Bool) :
    ∃! p : MvPolynomial ι ℝ, p ∈ restrictDegree ι ℝ 1 ∧ Represents p f := by
  cases nonempty_fintype ι
  obtain ⟨q, -, hqf⟩ := exists_represents_totalDegree_le_card f
  obtain ⟨p, hp, -, hpq⟩ := q.exists_mem_restrictDegree_totalDegree_le_eval_bit_eq
  have hpf : Represents p f := represents_iff.2 fun x ↦ (hpq x).trans (hqf.eval_bit x)
  exact ⟨p, ⟨hp, hpf⟩, fun r ⟨hr, hrf⟩ ↦ hrf.unique hpf hr hp⟩

/-! ### The degree -/

/-- The *degree* `deg(f)` of a Boolean function `f`: the least total degree of a real polynomial
that represents `f`. On a finite cube such a polynomial exists
(`TauCeti.exists_represents_totalDegree_le_card`), so the infimum is attained
(`TauCeti.exists_totalDegree_eq_degree`), by the multilinear representing polynomial
(`TauCeti.totalDegree_eq_degree`). If no polynomial represents `f`, which can happen only for
infinite `ι`, the value is `0` by convention, so there `degree f = 0` does not mean that `f` is
constant. -/
noncomputable def degree (f : (ι → Bool) → Bool) : ℕ :=
  sInf {d | ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ Represents p f}

/-- The degree is at most the total degree of any representing polynomial. -/
theorem degree_le_totalDegree {p : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool}
    (h : Represents p f) : degree f ≤ p.totalDegree :=
  Nat.sInf_le ⟨p, le_rfl, h⟩

/-- On a finite cube the degree is attained by a representing polynomial. -/
theorem exists_totalDegree_eq_degree [Finite ι] (f : (ι → Bool) → Bool) :
    ∃ p : MvPolynomial ι ℝ, p.totalDegree = degree f ∧ Represents p f := by
  cases nonempty_fintype ι
  obtain ⟨p, hp, h⟩ := Nat.sInf_mem (s := {d | ∃ p : MvPolynomial ι ℝ,
    p.totalDegree ≤ d ∧ Represents p f}) ⟨_, exists_represents_totalDegree_le_card f⟩
  exact ⟨p, le_antisymm hp (degree_le_totalDegree h), h⟩

/-- On a finite cube, `degree f ≤ d` exactly when some polynomial of total degree at most `d`
represents `f`. -/
theorem degree_le_iff [Finite ι] {f : (ι → Bool) → Bool} {d : ℕ} :
    degree f ≤ d ↔ ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ Represents p f := by
  refine ⟨fun hd ↦ ?_, fun ⟨p, hp, h⟩ ↦ (degree_le_totalDegree h).trans hp⟩
  obtain ⟨p, hp, h⟩ := exists_totalDegree_eq_degree f
  exact ⟨p, hp.trans_le hd, h⟩

/-- **The degree is the total degree of the multilinear representative.** On a finite cube, the
multilinear polynomial that represents a Boolean function `f` has total degree `deg(f)`. -/
theorem totalDegree_eq_degree [Finite ι] {p : MvPolynomial ι ℝ} {f : (ι → Bool) → Bool}
    (hp : p ∈ restrictDegree ι ℝ 1) (hpf : Represents p f) : p.totalDegree = degree f := by
  refine le_antisymm ?_ (degree_le_totalDegree hpf)
  obtain ⟨q, hq, hqf⟩ := exists_totalDegree_eq_degree f
  obtain ⟨r, hr, hrq, hre⟩ := q.exists_mem_restrictDegree_totalDegree_le_eval_bit_eq
  have hrf : Represents r f := represents_iff.2 fun x ↦ (hre x).trans (hqf.eval_bit x)
  rw [hpf.unique hrf hp hr, ← hq]
  exact hrq

/-- On a finite cube the degree is attained by the multilinear representing polynomial. -/
theorem exists_mem_restrictDegree_totalDegree_eq_degree [Finite ι] (f : (ι → Bool) → Bool) :
    ∃ p ∈ restrictDegree ι ℝ 1, p.totalDegree = degree f ∧ Represents p f := by
  obtain ⟨p, ⟨hp, hpf⟩, -⟩ := existsUnique_represents f
  exact ⟨p, hp, totalDegree_eq_degree hp hpf, hpf⟩

/-- The degree of a Boolean function is at most the number of variables. -/
theorem degree_le_card [Fintype ι] (f : (ι → Bool) → Bool) : degree f ≤ Fintype.card ι :=
  degree_le_iff.2 (exists_represents_totalDegree_le_card f)

/-- On a finite cube the degree of `f` is `0` exactly when `f` is constant. -/
theorem degree_eq_zero_iff [Finite ι] {f : (ι → Bool) → Bool} :
    degree f = 0 ↔ ∃ b, f = fun _ ↦ b := by
  constructor
  · intro h0
    obtain ⟨p, hp, h⟩ := exists_totalDegree_eq_degree f
    obtain ⟨c, rfl⟩ : ∃ c, p = C c := ⟨_, totalDegree_eq_zero_iff_eq_C.mp (hp.trans h0)⟩
    refine ⟨decide (c = 1), funext fun x ↦ ?_⟩
    have hx := h.eval_bit x
    rw [eval_C] at hx
    cases hfx : f x <;> simp [hfx] at hx <;> simp [hx]
  · rintro ⟨b, rfl⟩
    exact Nat.eq_zero_of_le_zero
      ((degree_le_totalDegree (represents_C_ite b)).trans_eq (totalDegree_C _))

/-- A constant Boolean function has degree `0`. -/
@[simp]
theorem degree_const (b : Bool) : degree (fun _ : ι → Bool ↦ b) = 0 :=
  Nat.eq_zero_of_le_zero ((degree_le_totalDegree (represents_C_ite b)).trans_eq (totalDegree_C _))

/-- Negating a Boolean function does not change its degree. -/
@[simp]
theorem degree_not (f : (ι → Bool) → Bool) : degree (fun x ↦ !f x) = degree f := by
  -- The sets of degrees of representing polynomials of `f` and of `¬f` are equal.
  have key (g : (ι → Bool) → Bool) :
      {d | ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ Represents p g} ⊆
        {d | ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧ Represents p fun x ↦ !g x} :=
    fun d ⟨p, hp, h⟩ ↦ ⟨1 - p, (totalDegree_sub _ _).trans (by simpa using hp), h.one_sub⟩
  refine congrArg sInf (Set.Subset.antisymm ?_ (key f))
  simpa using key fun x ↦ !f x

end TauCeti
