/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.LinearAlgebra.Lagrange
import TauCeti.Order.Fin.Interlacing
import TauCeti.RingTheory.Polynomial.Roots

/-!
# The coefficients of a secular function

For distinct poles `x₀, …, xₙ₋₁` in a field and points `y₀, …, yₙ`, the partial fraction expansion
of the quotient of the nodal polynomials is

`∏ⱼ (X - yⱼ) / ∏ᵢ (X - xᵢ) = X - a - ∑ᵢ cᵢ / (X - xᵢ)`,

with `a = ∑ⱼ yⱼ - ∑ᵢ xᵢ` and `cᵢ = -∏ⱼ (xᵢ - yⱼ) / ∏_{k ≠ i} (xᵢ - xₖ)`. The right-hand side is the
*secular function* of a symmetric matrix with corner entry `a` that is bordered by a row and a
column with squared entries `cᵢ` in an eigenbasis of the remaining block: the `xᵢ` are the
eigenvalues of the block and the `yⱼ` those of the whole matrix.

This file defines the vector `(a, c₀, …, cₙ₋₁)` of coefficients as `Lagrange.secularCoeff x y`.
For fixed poles it determines the points up to their order.

## Main definitions

* `Lagrange.secularCoeff`: the coefficients `(a, c₀, …, cₙ₋₁)`.

## Main results

* `Lagrange.nodal_univ_eq_mul_nodal_add_interpolate`: the expansion, with the denominators cleared.
* `Lagrange.injOn_secularCoeff`: a nonincreasing tuple of points is determined by its secular
  coefficients.
* `Lagrange.sum_sq_eq_secularCoeff`: `∑ⱼ yⱼ² = a² + 2 ∑ᵢ cᵢ + ∑ᵢ xᵢ²`.
* `Lagrange.secularCoeff_succ_pos`: the `cᵢ` are positive if the poles strictly interlace the
  points.
-/

public section

noncomputable section

open Finset Polynomial

namespace Lagrange

variable {K : Type*} [Field K] {n : ℕ} {x : Fin n → K}

/-- The coefficients `(a, c₀, …, cₙ₋₁)` of the partial fraction expansion
`∏ⱼ (X - yⱼ) / ∏ᵢ (X - xᵢ) = X - a - ∑ᵢ cᵢ / (X - xᵢ)`. -/
def secularCoeff (x : Fin n → K) (y : Fin (n + 1) → K) : Fin (n + 1) → K :=
  Fin.cons (∑ j, y j - ∑ i, x i) fun i ↦ -(nodalWeight univ x i * (nodal univ y).eval (x i))

@[simp]
theorem secularCoeff_zero (x : Fin n → K) (y : Fin (n + 1) → K) :
    secularCoeff x y 0 = ∑ j, y j - ∑ i, x i :=
  (rfl)

theorem secularCoeff_succ (x : Fin n → K) (y : Fin (n + 1) → K) (i : Fin n) :
    secularCoeff x y i.succ = -(nodalWeight univ x i * (nodal univ y).eval (x i)) :=
  (rfl)

/-- The two coefficients of a nodal polynomial below the leading one, as power sums of the nodes.
The factor `X ^ 2` avoids subtractions in the degrees. -/
private theorem coeff_X_sq_mul_nodal (x : Fin n → K) :
    (X ^ 2 * nodal univ x).coeff (n + 2) = 1 ∧ (X ^ 2 * nodal univ x).coeff (n + 1) = -∑ i, x i ∧
      2 * (X ^ 2 * nodal univ x).coeff n = (∑ i, x i) ^ 2 - ∑ i, x i ^ 2 := by
  have hlead {m : ℕ} (x : Fin m → K) : (X ^ 2 * nodal univ x).coeff (m + 2) = 1 := by
    have h := (nodal_monic (s := univ) (v := x)).coeff_natDegree
    rwa [natDegree_nodal, card_univ, Fintype.card_fin, ← coeff_X_pow_mul _ 2] at h
  refine ⟨hlead x, ?_⟩
  induction n with
  | zero => simp [nodal_eq, coeff_X_pow]
  | succ n ih =>
    obtain ⟨h₁, h₂⟩ := ih fun i : Fin n ↦ x i.succ
    have h : X ^ 2 * nodal univ x = X * (X ^ 2 * nodal univ fun i : Fin n ↦ x i.succ) -
        C (x 0) * (X ^ 2 * nodal univ fun i : Fin n ↦ x i.succ) := by
      rw [nodal_eq, nodal_eq, Fin.prod_univ_succ]
      ring
    rw [h, coeff_sub, coeff_sub, coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_C_mul, h₁,
      hlead, Fin.sum_univ_succ, Fin.sum_univ_succ]
    exact ⟨by ring, by linear_combination h₂⟩

/-- **The secular expansion**, with the denominators cleared: the nodal polynomial of `n + 1` points
is `(X - a) ∏ᵢ (X - xᵢ)`, with `a` the difference of the sums, plus the interpolation polynomial of
its values at the poles. -/
theorem nodal_univ_eq_mul_nodal_add_interpolate (hx : Function.Injective x) (y : Fin (n + 1) → K) :
    nodal univ y = (X - C (∑ j, y j - ∑ i, x i)) * nodal univ x +
      interpolate univ x fun i ↦ (nodal univ y).eval (x i) := by
  set a := ∑ j, y j - ∑ i, x i with ha
  obtain ⟨hy₂, hy₁, -⟩ := coeff_X_sq_mul_nodal y
  obtain ⟨hx₂, hx₁, -⟩ := coeff_X_sq_mul_nodal x
  have hdeg : (nodal univ y - (X - C a) * nodal univ x).degree <
      (#(univ : Finset (Fin n)) : WithBot ℕ) := by
    rw [card_univ, Fintype.card_fin, degree_lt_iff_coeff_zero]
    intro m hm
    have hhigh {k l : ℕ} (z : Fin k → K) (hl : k < l) :
        (X ^ 2 * nodal univ z).coeff (l + 2) = 0 := by
      rw [coeff_X_pow_mul]
      exact coeff_eq_zero_of_natDegree_lt (by simpa [natDegree_nodal] using hl)
    have h : X ^ 2 * (nodal univ y - (X - C a) * nodal univ x) = X ^ 2 * nodal univ y -
        X * (X ^ 2 * nodal univ x) + C a * (X ^ 2 * nodal univ x) := by ring
    rw [← coeff_X_pow_mul _ 2, h, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul]
    obtain rfl | rfl | hm : m = n ∨ m = n + 1 ∨ n + 1 < m := by omega
    · rw [hy₁, hx₁, hx₂, ha]
      ring
    · rw [hy₂, hx₂, hhigh x (Nat.lt_succ_self _)]
      ring
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hm)
      rw [hhigh y hm, hhigh x (by omega : n < m + 1), show m + 1 + 1 = m + 2 from rfl,
        hhigh x (by omega : n < m)]
      ring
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

/-- The second power sum of the points in terms of the poles and the secular coefficients. For the
eigenvalues of a bordered symmetric matrix, it is the trace of its square. -/
theorem sum_sq_eq_secularCoeff (hx : Function.Injective x) (y : Fin (n + 1) → K) :
    ∑ j, y j ^ 2 =
      secularCoeff x y 0 ^ 2 + 2 * ∑ i : Fin n, secularCoeff x y i.succ + ∑ i, x i ^ 2 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := coeff_interpolate_card_sub_one (s := univ) (v := x) fun i ↦ (nodal univ y).eval (x i)
    rw [← sub_eq_iff_eq_add'.2 (nodal_univ_eq_mul_nodal_add_interpolate hx y), card_univ,
      Fintype.card_fin, Nat.add_sub_cancel, ← coeff_X_pow_mul _ 2] at h
    obtain ⟨-, -, hy₀⟩ := coeff_X_sq_mul_nodal y
    obtain ⟨-, hx₁, hx₀⟩ := coeff_X_sq_mul_nodal x
    have hR : X ^ 2 * (nodal univ y - (X - C (∑ j, y j - ∑ i, x i)) * nodal univ x) =
        X ^ 2 * nodal univ y - X * (X ^ 2 * nodal univ x) +
          C (∑ j, y j - ∑ i, x i) * (X ^ 2 * nodal univ x) := by ring
    rw [hR, coeff_add, coeff_sub, coeff_X_mul, coeff_C_mul, hx₁] at h
    simp only [secularCoeff_zero, secularCoeff_succ, sum_neg_distrib, mul_comm (nodalWeight _ _ _)]
    linear_combination hy₀ - hx₀ - 2 * h

/-- The secular coefficients at the poles are positive if the poles strictly interlace the
points. -/
theorem secularCoeff_succ_pos [LinearOrder K] [IsStrictOrderedRing K] {y : Fin (n + 1) → K}
    (h : ∀ i : Fin n, y i.succ < x i ∧ x i < y i.castSucc) (i : Fin n) :
    0 < secularCoeff x y i.succ := by
  have hx := TauCeti.strictAnti_left_of_strictInterlacing h
  have hy := TauCeti.strictAnti_right_of_strictInterlacing h
  have hcast : i.succ.succAbove i = i.castSucc :=
    Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 le_rfl)
  -- Pair the factor `xᵢ - xₖ` with the point next to `xₖ` on the side away from `xᵢ`. Two points
  -- are left, those next to `xᵢ`, and they contribute the sign.
  rw [secularCoeff_succ, eval_nodal, Fin.prod_univ_succAbove _ i.succ,
    ← mul_prod_erase univ _ (mem_univ i), hcast, nodalWeight,
    show ∀ p q r s : K, -(p * (q * (r * s))) = q * -r * (p * s) from fun p q r s ↦ by ring,
    ← prod_mul_distrib]
  refine mul_pos (mul_pos (by linarith [h i]) (by linarith [h i])) (prod_pos fun k hk ↦ ?_)
  rcases (ne_of_mem_erase hk).lt_or_gt with hki | hki
  · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_succ_iff.2 hki.le)]
    exact mul_pos_of_neg_of_neg (inv_lt_zero.2 (sub_neg.2 (hx hki)))
      (by linarith [h i, hy.antitone (Fin.castSucc_le_castSucc_iff.2 hki.le)])
  · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.succ_le_castSucc_iff.2 hki)]
    exact mul_pos (inv_pos.2 (sub_pos.2 (hx hki))) (by linarith [h k, hx hki])

end Lagrange
