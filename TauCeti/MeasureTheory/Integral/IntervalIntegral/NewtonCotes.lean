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

The weights are the unique solution of the moment equations `∑ᵢ wᵢ (i/n)ᵏ = 1/(k + 1)`,
`0 ≤ k ≤ n`, since the Vandermonde matrix of the distinct nodes is invertible. This determines
them explicitly for small `n`: the tables for `n ≤ 10` are recorded below. All weights are
positive for `n ≤ 7` and for `n = 9`, while the rules with nine and with eleven nodes (`n = 8` and
`n = 10`) have negative weights.

## Main definitions

* `TauCeti.newtonCotesWeight n i`: the weight of the node `i/n` in the closed Newton–Cotes rule
  with `n + 1` nodes on `[0, 1]`.

## Main results

* `TauCeti.integral_eq_sum_newtonCotesWeight_of_natDegree_le`: the rule is exact on polynomials
  of degree at most `n`.
* `TauCeti.newtonCotesWeight_rev`: the weights are symmetric, `w_{n-i} = wᵢ`.
* `TauCeti.sum_newtonCotesWeight`: the weights sum to `1`.
* `TauCeti.sum_newtonCotesWeight_mul_pow`: the moment equations `∑ᵢ wᵢ (i/n)ᵏ = 1/(k + 1)`,
  `k ≤ n`.
* `TauCeti.eq_newtonCotesWeight_iff`: the weights are the only solution of the moment equations.
* `TauCeti.integral_eq_sum_newtonCotesWeight_of_even`: for even `n ≥ 2` the rule is exact on
  polynomials of degree at most `n + 1`.
* `TauCeti.newtonCotesWeight_zero`, …, `TauCeti.newtonCotesWeight_ten`: the weights of the rules
  with `1, …, 11` nodes; those with nine nodes are
  `(989, 5888, -928, 10496, -4540, 10496, -928, 5888, 989)/28350`.
* `TauCeti.newtonCotesWeight_pos`: the weights are positive for `n ≤ 7` and for `n = 9`.

## References

* M. Embree, *Numerical Analysis I*, lecture notes, Virginia Tech, lecture 21, Theorem 3.1,
  p. 121 (exactness in degree `n`).
* M. Abramowitz and I. A. Stegun (eds.), *Handbook of Mathematical Functions*, National Bureau of
  Standards Applied Mathematics Series 55, formulas 25.4.13 to 25.4.20, pp. 886–887 (the weights
  for `3 ≤ n ≤ 10`, there with step `h = 1/n`).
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
  rw [rev_div_natCast hn, rev_div_natCast hn, ← neg_neg ((i : ℝ) / n - (1 - (j : ℝ) / n)),
    inv_neg]
  ring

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

/-- The moment equations of the closed Newton–Cotes rule: for `k ≤ n` the rule gives the monomial
`y ^ k` its integral `1 / (k + 1)` over `[0, 1]`. -/
theorem sum_newtonCotesWeight_mul_pow {n k : ℕ} (hk : k ≤ n) :
    ∑ i, newtonCotesWeight n i * ((i : ℝ) / n) ^ k = 1 / (k + 1) := by
  simpa using (integral_eq_sum_newtonCotesWeight_of_natDegree_le (n := n) (p := X ^ k)
    (by simpa using hk)).symm

/-- The weights of the closed Newton–Cotes rule are the only weights on the nodes `i/n`,
`0 ≤ i ≤ n`, that give each monomial `y ^ k`, `k ≤ n`, its integral `1 / (k + 1)` over
`[0, 1]`. -/
theorem eq_newtonCotesWeight_iff {n : ℕ} {c : Fin (n + 1) → ℝ} :
    c = newtonCotesWeight n ↔ ∀ k ≤ n, ∑ i, c i * ((i : ℝ) / n) ^ k = 1 / (k + 1) := by
  refine ⟨fun h k hk => h ▸ sum_newtonCotesWeight_mul_pow hk, fun h => sub_eq_zero.mp ?_⟩
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (injective_div_natCast n) fun k => ?_
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h k k.is_le, sum_newtonCotesWeight_mul_pow k.is_le, sub_self]

/-- For even `n ≥ 2` the closed Newton–Cotes rule integrates every polynomial of degree at most
`n + 1` exactly over `[0, 1]`. For `n = 0` this fails: the rule with the single node `0` gives
`0` on `X`. -/
theorem integral_eq_sum_newtonCotesWeight_of_even {n : ℕ} (hn : 0 < n) (he : Even n) {p : ℝ[X]}
    (hp : p.natDegree ≤ n + 1) :
    ∫ y in (0 : ℝ)..1, p.eval y = ∑ i, newtonCotesWeight n i * p.eval ((i : ℝ) / n) := by
  -- Divide `p` by the monic odd power `r = (X - 1/2)^(n+1)`, on which both sides vanish.
  set r : ℝ[X] := (X - C (1 / 2 : ℝ)) ^ (n + 1) with hr
  have hodd : Odd (n + 1) := he.add_one
  have hr_monic : r.Monic := by
    rw [hr]
    exact (monic_X_sub_C _).pow _
  have hr_deg : r.natDegree = n + 1 := by
    rw [hr, (monic_X_sub_C _).natDegree_pow, natDegree_X_sub_C, mul_one]
  have hr_int : ∫ y in (0 : ℝ)..1, r.eval y = 0 := by
    simp only [hr, eval_pow, eval_sub, eval_X, eval_C]
    rw [intervalIntegral.integral_comp_sub_right (fun x => x ^ (n + 1)), integral_pow]
    norm_num [hodd.add_one.neg_pow]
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
  -- The remainder has degree at most `n` and the quotient is a constant.
  have hr_ne_one : r ≠ 1 := fun h => by simp [h] at hr_deg
  have hrem : (p %ₘ r).natDegree ≤ n := by
    have := natDegree_modByMonic_lt p hr_monic hr_ne_one
    omega
  have hk : p /ₘ r = C ((p /ₘ r).coeff 0) :=
    eq_C_of_natDegree_eq_zero (by rw [natDegree_divByMonic p hr_monic, hr_deg]; omega)
  obtain ⟨q, k, hq, rfl⟩ : ∃ q k, q.natDegree ≤ n ∧ p = q + r * C k :=
    ⟨_, _, hrem, by rw [← hk, modByMonic_add_div]⟩
  simp only [eval_add, eval_mul, eval_C, mul_add, Finset.sum_add_distrib]
  rw [intervalIntegral.integral_add ((Polynomial.continuous q).intervalIntegrable _ _)
    (((Polynomial.continuous r).mul_const _).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, hr_int, zero_mul, add_zero,
    integral_eq_sum_newtonCotesWeight_of_natDegree_le hq]
  simp_rw [← mul_assoc, ← Finset.sum_mul, hr_sum, zero_mul, add_zero]

/-! ### The weights of the rules with at most eleven nodes -/

/-- The closed Newton–Cotes rule with the single node `0` has the weight `1`. -/
@[simp]
theorem newtonCotesWeight_zero : ∀ i : Fin 1, newtonCotesWeight 0 i = 1 := by
  simpa [Fin.forall_fin_one] using sum_newtonCotesWeight 0

/-- The closed Newton–Cotes rule with two nodes, the trapezoidal rule on `[0, 1]`, has the weights
`(1, 1)/2`. -/
@[simp]
theorem newtonCotesWeight_one : ∀ i : Fin 2, newtonCotesWeight 1 i = 1 / 2 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with three nodes, Simpson's rule on `[0, 1]`, has the weights
`(1, 4, 1)/6`. -/
theorem newtonCotesWeight_two : ∀ i : Fin 3, newtonCotesWeight 2 i = ![1, 4, 1] i / 6 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with four nodes on `[0, 1]`, the three-eighths rule, has the
weights `(1, 3, 3, 1)/8`. -/
theorem newtonCotesWeight_three : ∀ i : Fin 4, newtonCotesWeight 3 i = ![1, 3, 3, 1] i / 8 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with five nodes on `[0, 1]`, Boole's rule, has the weights
`(7, 32, 12, 32, 7)/90`. -/
theorem newtonCotesWeight_four :
    ∀ i : Fin 5, newtonCotesWeight 4 i = ![7, 32, 12, 32, 7] i / 90 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with six nodes on `[0, 1]` has the weights
`(19, 75, 50, 50, 75, 19)/288`. -/
theorem newtonCotesWeight_five :
    ∀ i : Fin 6, newtonCotesWeight 5 i = ![19, 75, 50, 50, 75, 19] i / 288 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with seven nodes on `[0, 1]` has the weights
`(41, 216, 27, 272, 27, 216, 41)/840`. -/
theorem newtonCotesWeight_six :
    ∀ i : Fin 7, newtonCotesWeight 6 i = ![41, 216, 27, 272, 27, 216, 41] i / 840 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with eight nodes on `[0, 1]` has the weights
`(751, 3577, 1323, 2989, 2989, 1323, 3577, 751)/17280`. -/
theorem newtonCotesWeight_seven :
    ∀ i : Fin 8, newtonCotesWeight 7 i =
      ![751, 3577, 1323, 2989, 2989, 1323, 3577, 751] i / 17280 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with nine nodes on `[0, 1]` has the weights
`(989, 5888, -928, 10496, -4540, 10496, -928, 5888, 989)/28350`. Three of them are negative,
whereas the rules with fewer nodes have positive weights (`newtonCotesWeight_pos`). -/
theorem newtonCotesWeight_eight :
    ∀ i : Fin 9, newtonCotesWeight 8 i =
      ![989, 5888, -928, 10496, -4540, 10496, -928, 5888, 989] i / 28350 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with ten nodes on `[0, 1]` has the weights
`(2857, 15741, 1080, 19344, 5778, 5778, 19344, 1080, 15741, 2857)/89600`. -/
theorem newtonCotesWeight_nine :
    ∀ i : Fin 10, newtonCotesWeight 9 i =
      ![2857, 15741, 1080, 19344, 5778, 5778, 19344, 1080, 15741, 2857] i / 89600 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The closed Newton–Cotes rule with eleven nodes on `[0, 1]` has the weights
`(16067, 106300, -48525, 272400, -260550, 427368, -260550, 272400, -48525, 106300, 16067)/598752`.
Four of them are negative. -/
theorem newtonCotesWeight_ten :
    ∀ i : Fin 11, newtonCotesWeight 10 i =
      ![16067, 106300, -48525, 272400, -260550, 427368, -260550, 272400, -48525, 106300,
        16067] i / 598752 := by
  refine congrFun (eq_newtonCotesWeight_iff.2 fun k hk => ?_).symm
  interval_cases k <;> norm_num [Fin.sum_univ_succ]

/-- The weights of the closed Newton–Cotes rules with at most eight nodes, and with ten nodes, are
positive. The rules with nine and with eleven nodes have negative weights
(`newtonCotesWeight_eight`, `newtonCotesWeight_ten`). -/
theorem newtonCotesWeight_pos {n : ℕ} (hn : n ≤ 7 ∨ n = 9) (i : Fin (n + 1)) :
    0 < newtonCotesWeight n i := by
  obtain hn | rfl := hn
  · interval_cases n <;> fin_cases i <;>
      norm_num [newtonCotesWeight_two, newtonCotesWeight_three, newtonCotesWeight_four,
        newtonCotesWeight_five, newtonCotesWeight_six, newtonCotesWeight_seven]
  · fin_cases i <;> norm_num [newtonCotesWeight_nine]

end TauCeti
