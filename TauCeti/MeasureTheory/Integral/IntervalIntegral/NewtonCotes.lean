/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Polynomial.Integral

/-!
# Closed Newton–Cotes rules

For `n ≥ 1` the closed Newton–Cotes rule with `n + 1` nodes on `[0, 1]` approximates
`∫_0^1 f` by `∑ᵢ wᵢ f(i/n)`, `0 ≤ i ≤ n`, where the weight `wᵢ = newtonCotesWeight n i` is the
integral over `[0, 1]` of the Lagrange basis polynomial `ℓᵢ` of the node `i/n` among the
equally spaced nodes `0, 1/n, …, 1`. For `n = 1` and `n = 2` these are the trapezoidal rule and
Simpson's rule on `[0, 1]`.

Since every polynomial of degree at most `n` is its own Lagrange interpolant at the `n + 1`
nodes, the rule integrates such polynomials exactly. The reflection `y ↦ 1 - y` maps the node
`i/n` to the node `(n - i)/n` and `ℓᵢ` to `ℓ_{n-i}`, so the weights are symmetric:
`w_{n-i} = wᵢ`. For even `n` the rule therefore also integrates `(y - 1/2)^(n+1)` exactly, both
the integral and the rule vanishing by antisymmetry about `1/2`; hence it is exact in degree
`n + 1`. For `n = 0` the single node is `0` with weight `1`, and the rule is exact on constants
only.

## Main definitions

* `TauCeti.newtonCotesWeight n i`: the weight of the node `i/n` in the closed Newton–Cotes rule
  with `n + 1` nodes on `[0, 1]`.

## Main results

* `TauCeti.integral_eq_sum_newtonCotesWeight_of_natDegree_le`: the rule is exact on polynomials
  of degree at most `n`.
* `TauCeti.newtonCotesWeight_rev`: the weights are symmetric, `w_{n-i} = wᵢ`.
* `TauCeti.sum_newtonCotesWeight`: the weights sum to `1`.
* `TauCeti.integral_eq_sum_newtonCotesWeight_of_even`: for even `n ≥ 2` the rule is exact on
  polynomials of degree at most `n + 1`.

## References

* M. Embree, *Numerical Analysis I*, lecture notes, Virginia Tech, lecture 21, Theorem 3.1,
  p. 121 (exactness in degree `n`).
* M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, National Bureau of
  Standards Applied Mathematics Series 55, formulas 25.4.13 to 25.4.20, pp. 886–887.
-/

public section

open Polynomial

namespace TauCeti

/-- The weight of the node `i/n` in the closed Newton–Cotes rule with the `n + 1` equally spaced
nodes `0, 1/n, …, 1` on `[0, 1]`: the integral over `[0, 1]` of the Lagrange basis polynomial of
that node. -/
noncomputable def newtonCotesWeight (n : ℕ) (i : Fin (n + 1)) : ℝ :=
  ∫ y in (0 : ℝ)..1, (Lagrange.basis Finset.univ (fun j : Fin (n + 1) => (j : ℝ) / n) i).eval y

/-- The defining formula of `newtonCotesWeight`. -/
theorem newtonCotesWeight_def (n : ℕ) (i : Fin (n + 1)) :
    newtonCotesWeight n i = ∫ y in (0 : ℝ)..1,
      (Lagrange.basis Finset.univ (fun j : Fin (n + 1) => (j : ℝ) / n) i).eval y :=
  (rfl)

/-- The Newton–Cotes nodes `j/n`, `0 ≤ j ≤ n`, are distinct. For `n = 0` there is one node. -/
private theorem injective_div_natCast (n : ℕ) :
    Function.Injective fun j : Fin (n + 1) => (j : ℝ) / n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact fun i j _ => Subsingleton.elim (α := Fin 1) i j
  · intro i j h
    have hn' : (n : ℝ) ≠ 0 := by positivity
    simp only [div_left_inj₀ hn', Nat.cast_inj] at h
    exact Fin.ext h

/-- For `n ≥ 1` the reflection `y ↦ 1 - y` maps the node `i/n` to the node `(n - i)/n`. -/
private theorem rev_div_natCast {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) :
    ((i.rev : ℕ) : ℝ) / n = 1 - (i : ℝ) / n := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  rw [Fin.val_rev, show n + 1 - (i + 1) = n - i by omega, Nat.cast_sub (by omega)]
  field_simp

/-- For `n ≥ 1` the reflection `y ↦ 1 - y` carries the Lagrange basis polynomial of the node
`i/n` to that of the node `(n - i)/n`. -/
private theorem eval_basis_rev {n : ℕ} (hn : 0 < n) (i : Fin (n + 1)) (y : ℝ) :
    (Lagrange.basis Finset.univ (fun j : Fin (n + 1) => (j : ℝ) / n) i.rev).eval (1 - y) =
      (Lagrange.basis Finset.univ (fun j : Fin (n + 1) => (j : ℝ) / n) i).eval y := by
  simp only [Lagrange.basis, eval_prod, Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X]
  refine Finset.prod_nbij' Fin.rev Fin.rev (by simp [Fin.rev_eq_iff]) (by simp [Fin.rev_eq_iff])
    (by simp) (by simp) fun j _ => ?_
  rw [rev_div_natCast hn, rev_div_natCast hn,
    show 1 - (i : ℝ) / n - (j : ℝ) / n = -((i : ℝ) / n - (1 - (j : ℝ) / n)) by ring,
    show 1 - y - (j : ℝ) / n = -(y - (1 - (j : ℝ) / n)) by ring, inv_neg, neg_mul_neg]

/-- The closed Newton–Cotes rule integrates every polynomial of degree at most `n` exactly over
`[0, 1]`. -/
theorem integral_eq_sum_newtonCotesWeight_of_natDegree_le {n : ℕ} {p : ℝ[X]}
    (hp : p.natDegree ≤ n) :
    ∫ y in (0 : ℝ)..1, p.eval y = ∑ i, newtonCotesWeight n i * p.eval ((i : ℝ) / n) := by
  have hdeg : p.degree < (Finset.univ : Finset (Fin (n + 1))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_of_natDegree_le hp).trans_lt (by exact_mod_cast n.lt_succ_self)
  rw [Lagrange.integral_eval_eq_sum_mul_integral_basis (injective_div_natCast n).injOn hdeg]
  simp_rw [newtonCotesWeight_def, mul_comm]

/-- The weights of the closed Newton–Cotes rule are symmetric: the node `(n - i)/n` has the same
weight as the node `i/n`. -/
@[simp]
theorem newtonCotesWeight_rev (n : ℕ) (i : Fin (n + 1)) :
    newtonCotesWeight n i.rev = newtonCotesWeight n i := by
  rcases n.eq_zero_or_pos with rfl | hn
  · rw [Subsingleton.elim (α := Fin 1) i.rev i]
  · have h := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
      (fun y => (Lagrange.basis Finset.univ (fun j : Fin (n + 1) => (j : ℝ) / n) i.rev).eval y) 1
    simp only [sub_self, sub_zero, eval_basis_rev hn] at h
    rw [newtonCotesWeight_def, newtonCotesWeight_def, ← h]

/-- The weights of the closed Newton–Cotes rule sum to `1`. -/
@[simp]
theorem sum_newtonCotesWeight (n : ℕ) : ∑ i, newtonCotesWeight n i = 1 := by
  simpa using (integral_eq_sum_newtonCotesWeight_of_natDegree_le (n := n) (p := 1) (by simp)).symm

/-- For even `n ≥ 2` the closed Newton–Cotes rule integrates every polynomial of degree at most
`n + 1` exactly over `[0, 1]`. For `n = 0` this fails: the rule with the single node `0` gives
`0` on `X`. -/
theorem integral_eq_sum_newtonCotesWeight_of_even {n : ℕ} (hn : 0 < n) (he : Even n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∫ y in (0 : ℝ)..1, p.eval y = ∑ i, newtonCotesWeight n i * p.eval ((i : ℝ) / n) := by
  -- Split off the odd power `r = (X - 1/2)^(n+1)`, on which both sides vanish.
  set r : ℝ[X] := (X - C (1 / 2 : ℝ)) ^ (n + 1) with hr
  have hodd : Odd (n + 1) := he.add_one
  have hr_int : ∫ y in (0 : ℝ)..1, r.eval y = 0 := by
    simp only [hr, eval_pow, eval_sub, eval_X, eval_C]
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (n + 1)), integral_pow,
      show (0 : ℝ) - 1 / 2 = -(1 - 1 / 2) by norm_num, hodd.add_one.neg_pow, sub_self,
      zero_div]
  have hr_sum : ∑ i, newtonCotesWeight n i * r.eval ((i : ℝ) / n) = 0 := by
    have h := Equiv.sum_comp Fin.revPerm fun i : Fin (n + 1) => newtonCotesWeight n i *
      r.eval ((i : ℝ) / n)
    have hneg (i : Fin (n + 1)) :
        r.eval (1 - (i : ℝ) / n) = -r.eval ((i : ℝ) / n) := by
      simp only [hr, eval_pow, eval_sub, eval_X, eval_C]
      rw [show 1 - (i : ℝ) / n - 1 / 2 = -((i : ℝ) / n - 1 / 2) by ring, hodd.neg_pow]
    simp only [Fin.revPerm_apply, newtonCotesWeight_rev, rev_div_natCast hn, hneg, mul_neg,
      Finset.sum_neg_distrib] at h
    linarith
  have hq : (p - C (p.coeff (n + 1)) * r).natDegree ≤ n := by
    have hr_deg : r.natDegree = n + 1 := by
      rw [hr, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
    have hr_lead : r.coeff (n + 1) = 1 :=
      hr_deg ▸ ((monic_X_sub_C _).pow _ : r.Monic).coeff_natDegree
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [coeff_sub, coeff_C_mul]
    rcases (Nat.lt_iff_add_one_le.mp hN).eq_or_lt with h | hN'
    · rw [← h, hr_lead, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt hN'),
        coeff_eq_zero_of_natDegree_lt (hr_deg.trans_lt hN'), mul_zero, sub_zero]
  have key := integral_eq_sum_newtonCotesWeight_of_natDegree_le hq
  simp only [eval_sub, eval_mul, eval_C] at key
  rw [intervalIntegral.integral_sub ((Polynomial.continuous p).intervalIntegrable _ _)
    (((Polynomial.continuous r).const_mul _).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, hr_int, mul_zero, sub_zero] at key
  rw [key]
  simp_rw [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ (p.coeff (n + 1)), ← Finset.mul_sum,
    hr_sum, mul_zero, sub_zero]

end TauCeti
