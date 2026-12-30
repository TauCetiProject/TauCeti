/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.LinearAlgebra.Lagrange.Nodal
import TauCeti.Order.Fin.Interlacing
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The coefficients of a secular function

For distinct poles `x₀, …, xₙ₋₁` in a field and points `y₀, …, yₙ`, the partial fraction expansion
of the quotient of the nodal polynomials is

`∏ⱼ (X - yⱼ) / ∏ᵢ (X - xᵢ) = X - a - ∑ᵢ cᵢ / (X - xᵢ)`,

with `a = ∑ⱼ yⱼ - ∑ᵢ xᵢ` and `cᵢ = -∏ⱼ (xᵢ - yⱼ) / ∏_{k ≠ i} (xᵢ - xₖ)`. If every `cᵢ` has a square
root `bᵢ` in the field, then the right-hand side is the *secular function* of the symmetric matrix
with corner entry `a`, border entries `bᵢ` and remaining block `diag(x₀, …, xₙ₋₁)`: the `xᵢ` are the
eigenvalues of the block and the `yⱼ` the roots of the characteristic polynomial of the whole
matrix.

This file defines the vector `(a, c₀, …, cₙ₋₁)` of coefficients as `Lagrange.secularCoeff x y`.
For fixed poles it determines the points up to their order.

## Main definitions

* `Lagrange.secularCoeff`: the coefficients `(a, c₀, …, cₙ₋₁)`.

## Main results

* `Lagrange.nodal_univ_eq_mul_nodal_add_interpolate`: the expansion, with the denominators cleared.
* `Lagrange.injOn_secularCoeff`, `Lagrange.injOn_secularCoeff_of_strictInterlacing`: a nonincreasing
  tuple of points is determined by its secular coefficients at distinct poles, in particular a tuple
  that the poles strictly interlace.
* `Lagrange.sum_sq_eq_secularCoeff`: `∑ⱼ yⱼ² = a² + 2 ∑ᵢ cᵢ + ∑ᵢ xᵢ²`.
* `Lagrange.secularCoeff_succ_pos`: the `cᵢ` are positive if the poles strictly interlace the
  points.
* `Lagrange.prod_abs_secularCoeff_succ`: the product of the `|cᵢ|` is
  `∏ᵢ ∏ⱼ |xᵢ - yⱼ| / ∏_{i<j} |xᵢ - xⱼ| ^ 2`.
-/

public section

noncomputable section

open Finset Polynomial

namespace Lagrange

variable {K : Type*} [Field K] {n : ℕ} {x : Fin n → K}

/-- The vector `(a, c₀, …, cₙ₋₁)` with `a = ∑ⱼ yⱼ - ∑ᵢ xᵢ` and
`cᵢ = -∏ⱼ (xᵢ - yⱼ) / ∏_{k ≠ i} (xᵢ - xₖ)`. If the poles `xᵢ` are distinct, these are the
coefficients of the partial fraction expansion
`∏ⱼ (X - yⱼ) / ∏ᵢ (X - xᵢ) = X - a - ∑ᵢ cᵢ / (X - xᵢ)`
(`Lagrange.nodal_univ_eq_mul_nodal_add_interpolate`). -/
def secularCoeff (x : Fin n → K) (y : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.cons (∑ j, y j - ∑ i, x i) fun i ↦ -(nodalWeight univ x i * (nodal univ y).eval (x i))

/-- Defining formula for `Lagrange.secularCoeff`. -/
theorem secularCoeff_def (x : Fin n → K) (y : Fin (n + 1) → K) :
    secularCoeff x y = Fin.cons (∑ j, y j - ∑ i, x i) fun i ↦
      -(nodalWeight univ x i * (nodal univ y).eval (x i)) :=
  (rfl)

@[simp]
theorem secularCoeff_zero (x : Fin n → K) (y : Fin (n + 1) → K) :
    secularCoeff x y 0 = ∑ j, y j - ∑ i, x i :=
  (rfl)

@[simp]
theorem secularCoeff_succ (x : Fin n → K) (y : Fin (n + 1) → K) (i : Fin n) :
    secularCoeff x y i.succ = -(nodalWeight univ x i * (nodal univ y).eval (x i)) :=
  (rfl)

/-- **The secular expansion**, with the denominators cleared: the nodal polynomial of `n + 1` points
is `(X - a) ∏ᵢ (X - xᵢ)`, with `a` the difference of the sums, plus the interpolation polynomial of
its values at the poles. -/
theorem nodal_univ_eq_mul_nodal_add_interpolate (hx : Function.Injective x) (y : Fin (n + 1) → K) :
    nodal univ y = (X - C (∑ j, y j - ∑ i, x i)) * nodal univ x +
      interpolate univ x fun i ↦ (nodal univ y).eval (x i) := by
  set a := ∑ j, y j - ∑ i, x i with ha
  have hy : (nodal univ y).IsMonicOfDegree (n + 1) := ⟨by simp, nodal_monic⟩
  have hX : (nodal univ x).IsMonicOfDegree n := ⟨by simp, nodal_monic⟩
  have hx' : ((X - C a) * nodal univ x).IsMonicOfDegree (n + 1) :=
    add_comm n 1 ▸ (isMonicOfDegree_X_sub_one a).mul hX
  have hdeg : (nodal univ y - (X - C a) * nodal univ x).degree <
      (#(univ : Finset (Fin n)) : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, sub_eq_zero]
    obtain rfl | hm := hm.eq_or_lt
    · -- The coefficients below the leading ones are minus the sums of the roots.
      have hcoeff {p : K[X]} (hp : p.IsMonicOfDegree (n + 1)) : p.coeff n = p.nextCoeff := by
        rw [nextCoeff_of_natDegree_pos (by rw [hp.natDegree_eq]; exact n.succ_pos),
          hp.natDegree_eq, Nat.add_sub_cancel]
      rw [hcoeff hy, hcoeff hx', (monic_X_sub_C a).nextCoeff_mul nodal_monic]
      simp only [nextCoeff_X_sub_C, nodal_eq, prod_X_sub_C_nextCoeff, ha]
      ring
    · exact hy.coeff_eq hx' hm
  refine sub_eq_iff_eq_add'.1 ((eq_interpolate hx.injOn hdeg).trans ?_)
  refine (interpolate_eq_iff_values_eq_on _ _ hx.injOn).2 fun i hi ↦ ?_
  simp [eval_nodal_at_node hi]

/-- A nonincreasing tuple of `n + 1` points is determined by its secular coefficients at `n`
distinct poles. -/
theorem injOn_secularCoeff [PartialOrder K] (hx : Function.Injective x) :
    Set.InjOn (secularCoeff x) {y | Antitone y} := by
  intro y hy z hz hyz
  have h₀ : ∑ j, y j - ∑ i, x i = ∑ j, z j - ∑ i, x i := congrFun hyz 0
  have hpoly : nodal univ y = nodal univ z := by
    have h (i : Fin n) : (nodal univ y).eval (x i) = (nodal univ z).eval (x i) :=
      mul_left_cancel₀ (nodalWeight_ne_zero hx.injOn (mem_univ i))
        (neg_injective (congrFun hyz i.succ))
    rw [nodal_univ_eq_mul_nodal_add_interpolate hx y, nodal_univ_eq_mul_nodal_add_interpolate hx z,
      h₀, funext h]
  -- The roots agree up to a permutation, and both tuples are nonincreasing.
  rw [nodal_eq, nodal_eq] at hpoly
  obtain ⟨σ, hσ⟩ := exists_perm_of_prod_X_sub_C_eq_prod_X_sub_C hpoly
  obtain rfl : z = y ∘ σ := funext hσ
  simpa using Tuple.unique_antitone (f := y) (σ := 1) (by simpa using hy) hz

/-- The points that the poles strictly interlace are determined by their secular coefficients. -/
theorem injOn_secularCoeff_of_strictInterlacing [PartialOrder K] (x : Fin n → K) :
    Set.InjOn (secularCoeff x) {y | ∀ i, y i.succ < x i ∧ x i < y i.castSucc} :=
  fun _ hy _ hz h ↦ injOn_secularCoeff
    (TauCeti.strictAnti_left_of_strictInterlacing hy).injective
    (TauCeti.strictAnti_right_of_strictInterlacing hy).antitone
    (TauCeti.strictAnti_right_of_strictInterlacing hz).antitone h

/-- The second power sum of the points in terms of the poles and the secular coefficients. For the
eigenvalues of a bordered symmetric matrix, it is the trace of its square. -/
theorem sum_sq_eq_secularCoeff (hx : Function.Injective x) (y : Fin (n + 1) → K) :
    ∑ j, y j ^ 2 =
      secularCoeff x y 0 ^ 2 + 2 * ∑ i : Fin n, secularCoeff x y i.succ + ∑ i, x i ^ 2 := by
  match n with
  | 0 => simp
  | 1 =>
    simp only [Fin.sum_univ_succ, Fin.prod_univ_succ, univ_unique, sum_singleton, prod_singleton,
      secularCoeff_zero, secularCoeff_succ, nodalWeight, eval_nodal, erase_singleton, prod_empty,
      Fin.default_eq_zero]
    ring
  | n + 2 =>
    have h := coeff_interpolate_card_sub_one (s := univ) (v := x) fun i ↦ (nodal univ y).eval (x i)
    have hy₂ := two_mul_coeff_nodal_card_sub_two (s := univ) (by simp) y
    have hx₂ := two_mul_coeff_nodal_card_sub_two (s := univ) (by simp) x
    have hx₁ := prod_X_sub_C_coeff_card_pred univ x (by simp)
    rw [← nodal_eq] at hx₁
    rw [← sub_eq_iff_eq_add'.2 (nodal_univ_eq_mul_nodal_add_interpolate hx y)] at h
    simp only [card_univ, Fintype.card_fin, Nat.add_one_sub_one, Nat.add_sub_cancel,
      show n + 2 + 1 - 2 = n + 1 by omega] at h hy₂ hx₂ hx₁
    rw [sub_mul, coeff_sub, coeff_sub, coeff_X_mul, coeff_C_mul, hx₁] at h
    simp only [secularCoeff_zero, secularCoeff_succ, sum_neg_distrib, mul_comm (nodalWeight _ _ _)]
    linear_combination hy₂ - hx₂ - 2 * h

/-- The secular coefficients at the poles are positive if the poles strictly interlace the
points. -/
theorem secularCoeff_succ_pos [LinearOrder K] [IsStrictOrderedRing K] {y : Fin (n + 1) → K}
    (h : ∀ i : Fin n, y i.succ < x i ∧ x i < y i.castSucc) (i : Fin n) :
    0 < secularCoeff x y i.succ := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hy := (TauCeti.strictAnti_right_of_strictInterlacing h).antitone
    -- The points other than the first and the last strictly interlace the poles.
    have hpos := nodalWeight_mul_eval_nodal_pos (x := x) (y := fun k : Fin n ↦ y k.castSucc.succ)
      (fun k ↦ ⟨(h k.succ).2, (h k.castSucc).1⟩) i
    have h₀ : 0 < y 0 - x i := sub_pos.2 ((h i).2.trans_le (hy (Fin.zero_le _)))
    have h₁ : 0 < x i - y (Fin.last (n + 1)) := sub_pos.2 ((hy (Fin.le_last _)).trans_lt (h i).1)
    refine (mul_pos (mul_pos h₀ h₁) hpos).trans_eq ?_
    rw [secularCoeff_succ, eval_nodal, eval_nodal, Fin.prod_univ_succ (n := n + 1),
      Fin.prod_univ_castSucc, Fin.succ_last]
    ring

/-- The product of the absolute values of the secular coefficients at the poles, in terms of the
Vandermonde determinant of the poles. If two poles agree, both sides are zero. -/
theorem prod_abs_secularCoeff_succ [LinearOrder K] [IsStrictOrderedRing K] (x : Fin n → K)
    (y : Fin (n + 1) → K) :
    ∏ i : Fin n, |secularCoeff x y i.succ| =
      (∏ i, ∏ j, |x i - y j|) / |(Matrix.vandermonde x).det| ^ 2 := by
  simp only [secularCoeff_succ, abs_neg, abs_mul, prod_mul_distrib, prod_abs_nodalWeight,
    eval_nodal, abs_prod]
  rw [inv_mul_eq_div]

end Lagrange
