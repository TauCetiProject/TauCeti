/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.NumberTheory.Harmonic.Defs
public import TauCeti.Analysis.ODE.LinearMultistep.Order
import Mathlib.NumberTheory.Harmonic.Int
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.RingTheory.Polynomial.Pochhammer
import TauCeti.LinearAlgebra.Lagrange

/-!
# Backward differentiation formulas

The `k`-step backward differentiation formula `TauCeti.bdf k` sets the derivative
at the last node `k` of the interpolant of the values at the nodes `0, ..., k` equal to the field
there. Its state coefficient `α j` is the derivative at `k` of the Lagrange basis polynomial of
the node `j`, and its field coefficients are `β k = 1` and `β j = 0` for `j < k`. The root condition
for `1 ≤ k ≤ 6` is in `TauCeti.Analysis.ODE.LinearMultistep.BDF.RootCondition`.

## Main definitions

* `TauCeti.bdf`: the `k`-step backward differentiation formula.

## Main statements

* `TauCeti.sum_bdf_α_mul_eval`: for a real polynomial `P` of degree at most `k`,
  `∑ j, α j P(j) = P'(k)`.
* `TauCeti.bdf_orderConditions`: `bdf k` satisfies the order conditions up to `k`
  and not up to `k + 1`.
* `TauCeti.rho_bdf`: `ρ = ∑ (1 / j) X ^ (k - j) (X - 1) ^ j`, summed over `1 ≤ j ≤ k`.
* `TauCeti.bdf_α_zero`, `TauCeti.bdf_α_last`: `α 0 = (-1) ^ k / k` and
  `α k = 1 + 1 / 2 + ⋯ + 1 / k`.
* `TauCeti.bdf_one`: `bdf 1` is the implicit Euler method, `α = (-1, 1)` and
  `β = (0, 1)`.
* `TauCeti.bdf_two`: `bdf 2` has `α = (1/2, -2, 3/2)` and `β = (0, 0, 1)`.
* `TauCeti.sigma_bdf`: the field polynomial of `bdf k` is `X ^ k`.

## References

* D. Mirzaei, *Lecture notes: numerical solution of ODEs*, arXiv:2412.19959v1, 2024,
  Section 6.3.
* E. Süli, *Numerical solution of ordinary differential equations*, lecture notes, Mathematical
  Institute, University of Oxford, version of 2 March 2022, Section 4.2 and Table 3.
-/

public section

open Polynomial

namespace TauCeti

open LinearMultistepMethod

/-- The `k`-step backward differentiation formula: `α j` is the derivative at `k` of the Lagrange
basis polynomial of the node `j` for the nodes `0, ..., k`, and `β` is `1` at the last index and
`0` elsewhere. The normalisation is `β k = 1`, not `α k = 1`. -/
noncomputable def bdf (k : ℕ) : LinearMultistepMethod k where
  α j := (derivative (Lagrange.basis (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ))).eval
    (k : ℝ)
  β j := if (j : ℕ) = k then 1 else 0

variable {k : ℕ}

/-- The state coefficient `α j` of `bdf k` is the derivative at `k` of the Lagrange basis
polynomial of the node `j` for the nodes `0, ..., k`. -/
theorem bdf_α (j : Fin (k + 1)) :
    (bdf k).α j =
      (derivative (Lagrange.basis (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ)) (j : ℕ))).eval
        (k : ℝ) :=
  (rfl)

/-- The field coefficients of `bdf k` are `1` at the last index and `0` elsewhere. -/
@[simp] theorem bdf_β (j : Fin (k + 1)) : (bdf k).β j = if (j : ℕ) = k then 1 else 0 :=
  (rfl)

/-- The state coefficients of `bdf k` give the derivative at `k` of each real polynomial of degree
at most `k` from its values at `0, ..., k`. -/
theorem sum_bdf_α_mul_eval {P : ℝ[X]} (hP : P.natDegree ≤ k) :
    ∑ j : Fin (k + 1), (bdf k).α j * P.eval ((j : ℕ) : ℝ) = (derivative P).eval (k : ℝ) := by
  have hvs : Set.InjOn (fun i : ℕ ↦ (i : ℝ)) (Finset.range (k + 1) : Set ℕ) :=
    Nat.cast_injective.injOn
  have hdeg : P.degree < (Finset.range (k + 1)).card := by
    rw [Finset.card_range]
    exact (degree_le_of_natDegree_le hP).trans_lt (by exact_mod_cast k.lt_succ_self)
  -- differentiate the Lagrange interpolation formula for `P` and evaluate at `k`
  have h := congrArg (fun Q ↦ (derivative Q).eval (k : ℝ)) (Lagrange.eq_interpolate hvs hdeg)
  simp only [Lagrange.interpolate_apply, derivative_sum, derivative_C_mul, eval_finsetSum,
    eval_mul, eval_C] at h
  rw [h, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [bdf_α, mul_comm]

/-- Summing against the field coefficients of `bdf k` gives the value at the last index. -/
theorem sum_bdf_β_mul (g : Fin (k + 1) → ℝ) : ∑ j, (bdf k).β j * g j = g (Fin.last k) := by
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro j _ hj
    rw [bdf_β, ite_eq_right fun h ↦ hj (Fin.ext (h.trans (Fin.val_last k).symm)), zero_mul]
  · simp

/-- The field polynomial of `bdf k` is `X ^ k`. -/
@[simp] theorem sigma_bdf : (bdf k).sigma = X ^ k :=
  Polynomial.funext fun x ↦ by rw [sigma_eval, sum_bdf_β_mul, Fin.val_last, eval_pow, eval_X]

/-- **Order of the backward differentiation formulas.** The `k`-step backward differentiation
formula has order exactly `k`: it satisfies the order conditions up to `k` and not up to
`k + 1`. -/
theorem bdf_orderConditions (k : ℕ) :
    (bdf k).OrderConditions k ∧ ¬ (bdf k).OrderConditions (k + 1) := by
  simp only [orderConditions_iff_forall_natDegree_le, sum_bdf_β_mul, Fin.val_last]
  refine ⟨fun P hP ↦ sum_bdf_α_mul_eval hP, fun h ↦ ?_⟩
  -- the nodal polynomial of `0, ..., k` vanishes at the nodes, but its derivative does not
  -- vanish at `k`
  have hω := h (Lagrange.nodal (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ)))
    (Lagrange.natDegree_nodal.trans_le (Finset.card_range (k + 1)).le)
  have h0 (j : Fin (k + 1)) :
      (Lagrange.nodal (Finset.range (k + 1)) (fun i : ℕ ↦ (i : ℝ))).eval ((j : ℕ) : ℝ) = 0 :=
    Lagrange.eval_nodal_at_node (Finset.mem_range.2 j.isLt)
  have hk := Lagrange.eval_derivative_nodal_ne_zero (v := fun i : ℕ ↦ (i : ℝ))
    (Finset.mem_range.2 k.lt_succ_self) fun j _ hj ↦ Nat.cast_injective.ne hj.symm
  simp only [h0, mul_zero, Finset.sum_const_zero] at hω
  exact hk hω.symm

/-- The oldest state coefficient of `bdf k` is `(-1) ^ k / k`. -/
theorem bdf_α_zero (k : ℕ) : (bdf k).α 0 = (-1) ^ k / k := by
  rcases k with _ | k
  · simp [bdf_α]
  -- apply the method to `P = (X - 1) ⋯ (X - (k + 1))`, which vanishes at `1, ..., k + 1`
  have h := sum_bdf_α_mul_eval (k := k + 1) (P := (descPochhammer ℝ (k + 1)).comp (X - C 1))
    (by rw [natDegree_comp, natDegree_X_sub_C, mul_one, descPochhammer_natDegree])
  have h0 : (descPochhammer ℝ (k + 1)).eval (-1 : ℝ) = (-1) ^ (k + 1) * (k + 1).factorial := by
    have h1 := ascPochhammer_eval_neg_eq_descPochhammer ℝ (-1 : ℝ) (k + 1)
    rw [neg_neg, ascPochhammer_eval_one] at h1
    rw [h1, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
  have hzero (j : Fin (k + 1)) :
      (descPochhammer ℝ (k + 1)).eval (((j.succ : Fin (k + 2)) : ℕ) - 1 : ℝ) = 0 := by
    rw [Fin.val_succ, Nat.cast_succ, add_sub_cancel_right]
    exact descPochhammer_eval_natCast_of_lt j.isLt
  have hder : (derivative (descPochhammer ℝ (k + 1))).eval (k : ℝ) = k.factorial := by
    rw [descPochhammer_succ_right, derivative_mul, ← C_eq_natCast, derivative_X_sub_C, mul_one,
      eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, mul_zero, zero_add,
      descPochhammer_eval_eq_descFactorial, Nat.descFactorial_self]
  rw [Fin.sum_univ_succ] at h
  simp only [eval_comp, eval_sub, eval_X, eval_C, hzero, mul_zero, Finset.sum_const_zero, add_zero,
    Fin.val_zero, Nat.cast_zero, zero_sub, h0, derivative_comp, derivative_sub, derivative_X,
    derivative_C, sub_zero, one_mul, Nat.cast_succ, add_sub_cancel_right, hder] at h
  have hk : ((k.factorial : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k.factorial_ne_zero
  have hs : ((-1 : ℝ) ^ (k + 1)) * (-1) ^ (k + 1) = 1 := by rw [← mul_pow]; norm_num
  rw [eq_div_iff (Nat.cast_ne_zero.2 k.succ_ne_zero)]
  refine mul_right_cancel₀ hk ?_
  rw [Nat.factorial_succ] at h
  push_cast at h ⊢
  linear_combination (-1) ^ (k + 1) * h - (bdf (k + 1)).α 0 * (k + 1) * k.factorial * hs

/-- **The first characteristic polynomial of the backward differentiation formulas:**
`ρ = ∑ (1 / j) X ^ (k - j) (X - 1) ^ j`, summed over `1 ≤ j ≤ k`. -/
theorem rho_bdf (k : ℕ) :
    (bdf k).rho = ∑ j ∈ Finset.Icc 1 k, C ((j : ℝ)⁻¹) * X ^ (k - j) * (X - 1) ^ j := by
  induction k with
  | zero =>
    ext n
    rcases n with _ | n
    · simpa using ((bdf 0).coeff_rho 0).trans (bdf_α_zero 0)
    · simp
  | succ k ih =>
    -- `bdf (k + 1)` and the shifted `bdf k` have the same `β` and satisfy the order conditions up
    -- to `k`, so `ρ` changes by a multiple of `(X - 1) ^ (k + 1)`
    have hβ : (bdf (k + 1)).β = (bdf k).shift.β := by
      funext j
      refine Fin.cases ?_ (fun i ↦ ?_) j <;> simp
    have hσ : (bdf (k + 1)).sigma = (bdf k).shift.sigma := by
      rw [sigma_eq_sum_monomial, sigma_eq_sum_monomial, hβ]
    obtain ⟨q, hq⟩ := (((bdf_orderConditions (k + 1)).1.mono
      k.le_succ).X_sub_one_pow_dvd_rho_sub_rho_iff
        ((bdf k).orderConditions_shift_iff.2 (bdf_orderConditions k).1)).2 (by simp [hσ])
    rw [rho_shift, sub_eq_iff_eq_add] at hq
    have hmonic : ((X - 1 : ℝ[X]) ^ (k + 1)).Monic := (monic_X_sub_C (1 : ℝ)).pow _
    have hdeg : ((X - 1 : ℝ[X]) ^ (k + 1)).natDegree = k + 1 := by
      rw [← C_1, (monic_X_sub_C (1 : ℝ)).natDegree_pow, natDegree_X_sub_C, mul_one]
    have hqc : q = C (q.coeff 0) := by
      refine eq_C_of_natDegree_eq_zero ?_
      by_contra h0
      have h1 : ((X - 1 : ℝ[X]) ^ (k + 1) * q).natDegree ≤ k + 1 := by
        rw [← sub_eq_iff_eq_add.2 hq]
        refine (natDegree_sub_le _ _).trans
          (max_le (natDegree_rho_le _) (natDegree_mul_le.trans ?_))
        rw [natDegree_X, add_comm]
        exact Nat.add_le_add_right (natDegree_rho_le _) 1
      rw [hmonic.natDegree_mul' (by rintro rfl; simp at h0), hdeg] at h1
      lia
    -- the constant coefficients give the factor
    have hc : q.coeff 0 = ((k + 1 : ℕ) : ℝ)⁻¹ := by
      have h0 := congrArg (eval 0) hq
      rw [← coeff_zero_eq_eval_zero, show (0 : ℕ) = ((0 : Fin (k + 1 + 1)) : ℕ) from rfl,
        coeff_rho, bdf_α_zero, hqc] at h0
      simp only [eval_add, eval_mul, eval_pow, eval_sub, eval_X, eval_one, zero_sub, eval_C,
        zero_mul, add_zero] at h0
      exact mul_left_cancel₀ (pow_ne_zero (k + 1) (neg_ne_zero.2 one_ne_zero))
        (h0.symm.trans (div_eq_mul_inv _ _))
    rw [Finset.sum_Icc_succ_top (by lia), hq, hqc, hc, ih, Finset.mul_sum, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Nat.succ_sub (Finset.mem_Icc.1 hj).2, pow_succ]
      ring
    · rw [Nat.sub_self, pow_zero, mul_one, mul_comm]

/-- The newest state coefficient of `bdf k` is the harmonic number `1 + 1 / 2 + ⋯ + 1 / k`. -/
theorem bdf_α_last (k : ℕ) : (bdf k).α (Fin.last k) = harmonic k := by
  rw [← coeff_rho, rho_bdf, finsetSum_coeff, harmonic_eq_sum_Icc, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hX1 : (X - 1 : ℝ[X]).Monic := monic_X_sub_C 1
  have hdeg : ((X : ℝ[X]) ^ (k - j) * (X - 1) ^ j).natDegree = k := by
    rw [(monic_X_pow _).natDegree_mul (hX1.pow j), natDegree_X_pow, hX1.natDegree_pow, ← C_1,
      natDegree_X_sub_C, mul_one, Nat.sub_add_cancel (Finset.mem_Icc.1 hj).2]
  have h1 := ((monic_X_pow (R := ℝ) (k - j)).mul (hX1.pow j)).coeff_natDegree
  rw [hdeg] at h1
  rw [mul_assoc, coeff_C_mul, Fin.val_last, h1, mul_one, Rat.cast_inv, Rat.cast_natCast]

/-- The newest state coefficient of `bdf k` does not vanish for `k ≠ 0`. -/
theorem bdf_α_last_ne_zero (hk : k ≠ 0) : (bdf k).α (Fin.last k) ≠ 0 := by
  rw [bdf_α_last]
  exact_mod_cast (harmonic_pos hk).ne'

/-- The one-step backward differentiation formula is the implicit Euler method:
`α = (-1, 1)` and `β = (0, 1)`. -/
theorem bdf_one : bdf 1 = ⟨![-1, 1], ![0, 1]⟩ := by
  have h1 := sum_bdf_α_mul_eval (k := 1) (P := 1)
    (natDegree_one.trans_le zero_le_one)
  have hX := sum_bdf_α_mul_eval (k := 1) (P := X) natDegree_X_le
  rw [Fin.sum_univ_two] at h1 hX
  simp only [eval_one, mul_one, derivative_one, eval_zero, eval_X, derivative_X, Fin.val_zero,
    Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero, zero_add] at h1 hX
  refine LinearMultistepMethod.ext (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
    (funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩))
  · simp only [Matrix.cons_val_zero]
    linarith
  · simpa using hX
  · simp
  · simp

/-- The two-step backward differentiation formula has `α = (1/2, -2, 3/2)` and
`β = (0, 0, 1)`. -/
theorem bdf_two : bdf 2 = ⟨![1 / 2, -2, 3 / 2], ![0, 0, 1]⟩ := by
  have h1 := sum_bdf_α_mul_eval (k := 2) (P := 1) (natDegree_one.trans_le (Nat.zero_le 2))
  have hX := sum_bdf_α_mul_eval (k := 2) (P := X) (natDegree_X_le.trans one_le_two)
  have hX2 := sum_bdf_α_mul_eval (k := 2) (P := X ^ 2) (natDegree_X_pow_le 2)
  rw [Fin.sum_univ_three] at h1 hX hX2
  simp only [eval_one, mul_one, derivative_one, eval_zero, eval_X, derivative_X, eval_pow,
    derivative_X_pow, eval_mul, eval_C, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, mul_zero, zero_add, Nat.reduceSub, pow_one] at h1 hX hX2
  refine LinearMultistepMethod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_) <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    linear_combination h1 - 3 / 2 * hX + 1 / 2 * hX2
  · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * hX - hX2
  · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val]
    linear_combination (hX2 - hX) / 2
  all_goals simp

end TauCeti
