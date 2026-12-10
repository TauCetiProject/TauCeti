/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import TauCeti.Combinatorics.Optimization.QuadraticBinary.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.Data.Finset.Powerset

/-!
# Symmetrization of a real polynomial on the Boolean cube

For a real polynomial `p` in `m` variables, the sum of `p` over the points of the cube with
exactly `k` true variables, encoded in `ℝ^m` by the `0`/`1` vector `bit x`, is `q(k)` times
`m.choose k` for a single polynomial `q` in one variable of degree at most the total degree of
`p`. So `q(k)` is the average of `p` over the points of weight `k`. This is the symmetrization
of Minsky and Papert, the first step of the polynomial method.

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
* `TauCeti.exists_natDegree_le_eval_mul_choose`: the symmetrization of `p` is a polynomial in
  one variable of degree at most the total degree of `p`.

## References

* Harry Buhrman and Ronald de Wolf, *Complexity measures and decision tree complexity: a
  survey*, Theoretical Computer Science 288 (2002), 21–43, Lemma 2 (due to Minsky and Papert,
  stated there for multilinear `p`).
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
      #((univ.powersetCard k).filter fun u ↦ #(u ∩ T) = #T) := by
    simp only [prod_bit_eq_ite]
    convert (Finset.sum_boole (R := ℝ) (fun x : ι → Bool ↦ ∀ i ∈ T, x i = true) _).trans ?_
      using 2
    · congr
    rw [filter_filter, Nat.cast_inj]
    refine card_nbij' (fun x : ι → Bool ↦ ({i | x i = true} : Finset ι))
      (fun u i ↦ decide (i ∈ u)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [coe_filter, Set.mem_ofPred_eq] at hx
      have hT : T ⊆ ({i | x i = true} : Finset ι) := fun i hi ↦ by simpa using hx.2.2 i hi
      simp [mem_powersetCard, hx.2.1, inter_eq_right.2 hT]
    · intro u hu
      simp only [coe_filter, Set.mem_ofPred_eq] at hu
      have hTu : T ⊆ u := inter_eq_right.1 (eq_of_subset_of_card_le inter_subset_right hu.2.ge)
      simpa [(mem_powersetCard.1 hu.1).2] using fun i (hi : i ∈ T) ↦ hTu hi
    · intro x _
      ext i
      simp
    · intro u _
      ext i
      simp
  rw [hsum]
  rcases lt_or_ge k #T with hk | hk
  · rw [Nat.choose_eq_zero_of_lt hk, card_eq_zero.2 ?_]
    · simp
    refine filter_eq_empty_iff.2 fun u hu h ↦ ?_
    have := (card_le_card (inter_subset_left : u ∩ T ⊆ u)).trans_eq (mem_powersetCard.1 hu).2
    omega
  rw [card_filter_powersetCard_card_inter _ _ hk, univ_inter, Nat.choose_self, one_mul,
    ← compl_eq_univ_sdiff, card_compl, mul_comm]
  exact_mod_cast (Nat.choose_mul hk).symm

/-- **Symmetrization** (Minsky and Papert): for every real polynomial `p` in `m` variables there
is a polynomial `q` in one variable, of degree at most the total degree of `p`, such that for
every `k`, `q(k)` times `m.choose k` is the sum of `p` over the points of the cube with exactly
`k` true variables. -/
theorem exists_natDegree_le_eval_mul_choose {m : ℕ} (p : MvPolynomial (Fin m) ℝ) :
    ∃ q : ℝ[X], q.natDegree ≤ p.totalDegree ∧ ∀ k : ℕ,
      q.eval (k : ℝ) * (m.choose k : ℝ) =
        ∑ x : Fin m → Bool with #{i | x i = true} = k, eval (bit x) p := by
  refine ⟨∑ s ∈ p.support, Polynomial.C (p.coeff s / ((#s.support).factorial *
    m.choose #s.support : ℝ)) * descPochhammer ℝ #s.support, ?_, fun k ↦ ?_⟩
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
  have hm : #s.support ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
  have hC : (m.choose #s.support : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
  have hF : ((#s.support).factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hN := sum_prod_bit_mul_choose s.support k
  rw [Fintype.card_fin, ← eq_div_iff hC] at hN
  rw [hN]
  push_cast
  field_simp

end TauCeti
