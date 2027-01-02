/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Combinatorics.BooleanFunction.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Data.Fintype.BoolFun

/-!
# Symmetrization of a real polynomial on the Boolean cube

For a real polynomial `p` in the variables of a finite type `ι`, with `m = Fintype.card ι`, the
sum of `p` over the points of the cube with exactly `k` true variables, encoded in `ℝ^ι` by the
`0`/`1` vector `bit x`, is `q(k)` times `m.choose k` for a single polynomial `q` in one variable
of degree at most the total degree of `p`. So `q(k)` is the average of `p` over the points of
weight `k` when `k ≤ m`; for `k > m` both sides are `0`. This is the symmetrization of Minsky and
Papert, the first step of the polynomial method.

Both sides are linear in `p`, so it suffices to treat a monomial with support `T`. On the cube
it is the product of the bits in `T`, which is `1` on exactly `(m - #T).choose (k - #T)` points
of weight `k`, and `m.choose k * k.choose #T = m.choose #T * (m - #T).choose (k - #T)`. The
polynomial `q` is a combination of the descending Pochhammer polynomials `descPochhammer ℝ #T`,
whose value at `k` is `k.descFactorial #T = (#T)! * k.choose #T`.

## Main statements

* `TauCeti.eval_bit_monomial`: on the cube, a monomial is its coefficient times the product of
  the bits in its support.
* `TauCeti.sum_prod_bit_mul_choose`: the number of points of weight `k` at which all variables
  of `T` are true, times `m.choose #T`, is `m.choose k * k.choose #T`.
* `Fintype.card_filter_card_eq_true_and_forall_mem` (in `TauCeti.Data.Fintype.BoolFun`) counts
  these points.
* `TauCeti.exists_natDegree_le_eval_mul_choose`: the symmetrization of `p` is a polynomial in
  one variable of degree at most the total degree of `p`.
* `TauCeti.exists_natDegree_le_exactDegree_eval_mul_choose`: the symmetrization of a Boolean
  function `g` is a polynomial in one variable of degree at most `deg(g)`.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Lemma 2, p. 4 (due to Minsky and
  Papert, stated there for multilinear `p`).
-/

public section

open Finset MvPolynomial

open scoped Polynomial

namespace TauCeti

variable {ι : Type*}

/-- On the cube, a monomial is its coefficient times the product of the bits in its support:
the positive powers of a `0`/`1` value are equal to it. -/
theorem eval_bit_monomial (x : ι → Bool) (s : ι →₀ ℕ) (c : ℝ) :
    eval (bit x) (monomial s c) = c * ∏ i ∈ s.support, bit x i := by
  rw [eval_monomial, Finsupp.prod]
  refine congrArg _ (prod_congr rfl fun i hi ↦ ?_)
  have hsi : s i ≠ 0 := Finsupp.mem_support_iff.1 hi
  cases h : x i <;> simp [h, hsi]

variable [Fintype ι] [DecidableEq ι]

/-- Sum the product of the bits in `T` over the points of the cube with exactly `k` true
variables: the result times `(card ι).choose #T` is `(card ι).choose k * k.choose #T`. -/
theorem sum_prod_bit_mul_choose (T : Finset ι) (k : ℕ) :
    (∑ x : ι → Bool with #{i | x i = true} = k, ∏ i ∈ T, bit x i) *
        ((Fintype.card ι).choose #T : ℝ) =
      (Fintype.card ι).choose k * k.choose #T := by
  have hsum : ∑ x : ι → Bool with #{i | x i = true} = k, ∏ i ∈ T, bit x i =
      #{x : ι → Bool | #{i | x i = true} = k ∧ ∀ i ∈ T, x i = true} := by
    rw [← filter_filter, natCast_card_filter]
    exact sum_congr rfl fun x _ ↦ (prod_bit_eq_ite x T).trans (by split_ifs <;> rfl)
  rw [hsum]
  rcases lt_or_ge k #T with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk, card_eq_zero.2 (filter_eq_empty_iff.2 fun x _ hx ↦ ?_)]
    · simp
    have hT : T ⊆ ({i | x i = true} : Finset ι) := fun i hi ↦ by simpa using hx.2 i hi
    exact hk.not_ge (hx.1 ▸ card_le_card hT)
  rw [Fintype.card_filter_card_eq_true_and_forall_mem T hk, mul_comm]
  exact_mod_cast (Nat.choose_mul hk).symm

/-- **Symmetrization** (Minsky and Papert): for every real polynomial `p` in the variables of a
finite type `ι`, with `m = Fintype.card ι`, there is a polynomial `q` in one variable, of degree
at most the total degree of `p`, such that for every `k`, `q(k)` times `m.choose k` is the sum of
`p` over the points of the cube with exactly `k` true variables. For `k > m` both sides are `0`:
`m.choose k = 0` and no point has weight `k`. -/
theorem exists_natDegree_le_eval_mul_choose (p : MvPolynomial ι ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ p.totalDegree ∧ ∀ k : ℕ,
      q.eval (k : ℝ) * ((Fintype.card ι).choose k : ℝ) =
        ∑ x : ι → Bool with #{i | x i = true} = k, eval (bit x) p := by
  refine ⟨∑ s ∈ p.support, Polynomial.C (p.coeff s / ((#s.support).factorial *
    (Fintype.card ι).choose #s.support : ℝ)) * descPochhammer ℝ #s.support, ?_, fun k ↦ ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [descPochhammer_natDegree, card_eq_sum_ones]
    refine le_trans ?_ (le_totalDegree hs)
    exact sum_le_sum fun i hi ↦ Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hi)
  conv_rhs => rw [p.as_sum]
  simp only [map_sum, eval_bit_monomial]
  rw [sum_comm, Polynomial.eval_finsetSum, sum_mul]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← mul_sum, Polynomial.eval_C_mul, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose]
  have hC : ((Fintype.card ι).choose #s.support : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (card_le_univ _)).ne'
  have hF : ((#s.support).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hN := sum_prod_bit_mul_choose s.support k
  rw [← eq_div_iff hC] at hN
  rw [hN]
  push_cast
  field_simp

/-- **Symmetrization of a Boolean function**: for every Boolean function `g` of the variables in a
finite type `ι`, with `m = Fintype.card ι`, there is a polynomial `r` in one variable, of degree at
most the exact degree of `g`, such that for every `k`, `r(k)` times `m.choose k` is the number of
points of the cube with exactly `k` true variables at which `g` is `true`. So `r(k)` is the
proportion of such points among those of weight `k` when `k ≤ m`; for `k > m` both sides are `0`. -/
theorem exists_natDegree_le_exactDegree_eval_mul_choose (g : (ι → Bool) → Bool) :
    ∃ r : ℝ[X], r.natDegree ≤ exactDegree g ∧ ∀ k : ℕ,
      r.eval (k : ℝ) * ((Fintype.card ι).choose k : ℝ) =
        #{x : ι → Bool | #{i | x i = true} = k ∧ g x = true} := by
  obtain ⟨p, hp, hpg⟩ := exists_totalDegree_eq_exactDegree g
  obtain ⟨r, hr, hrk⟩ := exists_natDegree_le_eval_mul_choose p
  refine ⟨r, hr.trans_eq hp, fun k ↦ (hrk k).trans ?_⟩
  simp only [hpg.eval_bit]
  rw [← filter_filter, natCast_card_filter]

end TauCeti
