/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Lagrange

/-!
# The kernel identity for Macdonald's first difference operator

Let `K` be a field, `t ∈ K`, and let `x₁, …, x_N` and `y₁, …, y_M` be two families of distinct
elements of `K`. Write
`A_i(x; t) = ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)`
for the coefficients of Macdonald's first difference operator `D_N^1 = ∑ᵢ A_i(x; t) τ_{q, xᵢ}`
(the coefficients `TauCeti.Macdonald.coefficient t {i}` of `TauCeti.Macdonald.difference q t 1`),
and set
`S(x; y) = ∑ᵢ A_i(x; t) ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)`.
For the Cauchy kernel `Π(x; y) = ∏_{i, j} (t xᵢ yⱼ; q)_∞ / (xᵢ yⱼ; q)_∞` of Macdonald's
`(q, t)`-scalar product, the `q`-shift of `xᵢ` multiplies `Π` by `∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)`,
so `D_N^1` applied in the variables `x` sends `Π` to `S(x; y) Π`. The identity `S(x; y) = S(y; x)`
for `N = M` is therefore the statement that `D_N^1` acts in the same way on `Π` through either set
of variables, which makes `D_N^1` self-adjoint for the scalar product with kernel `Π`. This file
proves it as an identity in `K`, together with its form for alphabets of different sizes
`t^M (1 + (t - 1) S(x; y)) = t^N (1 + (t - 1) S(y; x))`.

The coefficient `A_i(x; t)` is the value at `t xᵢ` of the Lagrange basis polynomial of the node
`xᵢ`. Expanding it in powers of `t` and using that the Lagrange coefficients invert the Vandermonde
matrix gives `∑ᵢ A_i(x; t) = 1 + t + ⋯ + t^{N-1}`. The residue identity of Lagrange interpolation
gives the partial fraction expansion of `∏ⱼ (t - w yⱼ) / (1 - w yⱼ)` in `w`, whose residues are
again the `A_j(y; t)`. Taking `w = t xᵢ` and summing against `A_i(x; t)` writes `t^M S(x; y)` as
`t^M ∑ᵢ A_i(x; t)` plus `t - 1` times a double sum that is symmetric in `x` and `y`. At `t = 0`
the equal-size identity is a separate Lagrange interpolation at `0`.

## Main results

* `Lagrange.sum_prod_mul_sub_div_sub_eq_geom_sum`:
  `∑ᵢ ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k) = ∑_{n < N} tⁿ`.
* `Lagrange.prod_sub_mul_div_one_sub_mul`: the partial fraction expansion
  `∏ⱼ (t - w yⱼ) / (1 - w yⱼ) = t^M + (t - 1) ∑ⱼ A_j(y; t) w yⱼ / (1 - w yⱼ)`.
* `Lagrange.pow_card_mul_one_add_sub_one_mul_sum_prod_div_comm`: the kernel identity for alphabets
  of sizes `N` and `M`.
* `Lagrange.sum_prod_div_mul_prod_div_comm`: the kernel identity `S(x; y) = S(y; x)` for alphabets
  of the same size.

## References

* I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Oxford University Press,
  1995, Chapter VI, §2 (the kernel `Π`) and §3, (3.11)–(3.12), pp. 315–318.
-/

public section

open Finset Polynomial

namespace Lagrange

variable {ι κ K : Type*} [Field K] [DecidableEq ι] [DecidableEq κ]

/-- For distinct nodes `x i`, `i ∈ s`, the coefficients `∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)` of
Macdonald's first difference operator sum to `1 + t + ⋯ + t^{#s - 1}`. -/
theorem sum_prod_mul_sub_div_sub_eq_geom_sum {s : Finset ι} {x : ι → K} (hx : Set.InjOn x s)
    (t : K) :
    ∑ i ∈ s, ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) = ∑ n ∈ range #s, t ^ n := by
  have h (i : ι) (hi : i ∈ s) : ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) =
      ∑ n ∈ range #s, t ^ n * ((Lagrange.basis s x i).coeff n * x i ^ n) := by
    rw [← eval_basis, eval_eq_sum_range' (n := #s)]
    · exact sum_congr rfl fun n _ ↦ by ring
    · rw [natDegree_basis hx hi]
      exact Nat.sub_lt (card_pos.2 ⟨i, hi⟩) one_pos
  rw [sum_congr rfl h, sum_comm]
  refine sum_congr rfl fun n hn ↦ ?_
  rw [← mul_sum, sum_coeff_basis_mul_pow hx (mem_range.1 hn)]
  simp

omit [DecidableEq κ] in
/-- The polynomial `∏ₖ (t X - y k) - t ^ #u ∏ₖ (X - y k)` has degree less than `#u`. -/
private theorem degree_prod_C_mul_X_sub_C_sub_lt (u : Finset κ) (y : κ → K) (t : K) :
    (∏ k ∈ u, (C t * X - C (y k)) - C (t ^ #u) * nodal u y).degree < #u := by
  have hle : (∏ k ∈ u, (C t * X - C (y k))).natDegree ≤ #u := by
    refine (natDegree_prod_le _ _).trans
      ((sum_le_sum fun k _ ↦ ?_).trans (by simp : ∑ _ ∈ u, 1 ≤ #u))
    compute_degree
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_C_mul]
  rcases hm.eq_or_lt with rfl | hm
  · have h := coeff_prod_of_natDegree_le (s := u) (fun k ↦ C t * X - C (y k)) 1
      fun k _ ↦ by compute_degree
    rw [mul_one] at h
    rw [h, ← natDegree_nodal (s := u) (v := y), nodal_monic.coeff_natDegree]
    simp
  · rw [coeff_eq_zero_of_natDegree_lt (hle.trans_lt hm),
      coeff_eq_zero_of_natDegree_lt (p := nodal u y) (by rwa [natDegree_nodal]), mul_zero,
      sub_zero]

/-- **Partial fractions for Macdonald's kernel.** For distinct `y j`, `j ∈ u`, and `w` with
`w yⱼ ≠ 1`, the rational function `∏ⱼ (t - w yⱼ) / (1 - w yⱼ)` of `w` is
`t ^ #u + (t - 1) ∑ⱼ A_j(y; t) w yⱼ / (1 - w yⱼ)`, where
`A_j(y; t) = ∏_{k ≠ j} (t yⱼ - y_k) / (yⱼ - y_k)`. -/
theorem prod_sub_mul_div_one_sub_mul {u : Finset κ} {y : κ → K} (hy : Set.InjOn y u) (t : K)
    {w : K} (hw : ∀ j ∈ u, w * y j ≠ 1) :
    ∏ j ∈ u, (t - w * y j) / (1 - w * y j) = t ^ #u + (t - 1) *
      ∑ j ∈ u, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) * (w * y j / (1 - w * y j)) := by
  rcases eq_or_ne w 0 with rfl | hw0
  · simp
  have hw' (j : κ) (hj : j ∈ u) : 1 - w * y j ≠ 0 := sub_ne_zero.2 (hw j hj).symm
  have hc (j : κ) (hj : j ∈ u) : w⁻¹ ≠ y j := fun h ↦
    hw j hj (by rw [← h, mul_inv_cancel₀ hw0])
  have hc' (j : κ) (hj : j ∈ u) : w⁻¹ - y j ≠ 0 := sub_ne_zero.2 (hc j hj)
  have hp : (nodal u y).eval w⁻¹ ≠ 0 := eval_nodal_not_at_node hc
  have key := sum_eval_div_sub_mul_eval_derivative_nodal hy hc
    (degree_prod_C_mul_X_sub_C_sub_lt u y t)
  -- The left side is the value of `∏ₖ (t X - y k) / ∏ₖ (X - y k)` at `w⁻¹`.
  have hprod : ∏ j ∈ u, (t - w * y j) / (1 - w * y j) =
      (∏ k ∈ u, (C t * X - C (y k)) - C (t ^ #u) * nodal u y).eval w⁻¹ /
        (nodal u y).eval w⁻¹ + t ^ #u := by
    rw [eval_sub, eval_mul, eval_C, sub_div, mul_div_assoc, div_self hp, mul_one, sub_add_cancel,
      eval_prod, eval_nodal, ← prod_div_distrib]
    refine prod_congr rfl fun j hj ↦ ?_
    have := hc' j hj
    have := hw' j hj
    simp only [eval_sub, eval_mul, eval_C, eval_X]
    field_simp
  rw [hprod, ← neg_neg (_ / _), ← key, ← sum_neg_distrib, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj ↦ ?_
  -- Each residue is `(t - 1) yⱼ / (yⱼ - w⁻¹)` times `A_j(y; t)`.
  have hd : ∏ k ∈ u.erase j, (y j - y k) ≠ 0 :=
    prod_ne_zero_iff.2 fun k hk ↦ sub_ne_zero.2 fun h ↦
      ne_of_mem_erase hk (hy (mem_of_mem_erase hk) hj h.symm)
  have := hc' j hj
  have := hw' j hj
  rw [eval_sub, eval_mul, eval_C, eval_nodal_at_node hj, mul_zero, sub_zero, eval_prod,
    eval_nodal_derivative_eval_node_eq hj, eval_nodal, ← mul_prod_erase u _ hj, prod_div_distrib,
    show y j - w⁻¹ = -((1 - w * y j) / w) by field_simp; ring]
  simp only [eval_sub, eval_mul, eval_C, eval_X]
  field_simp

/-- Summing the partial fractions of `prod_sub_mul_div_one_sub_mul` at `w = t xᵢ` against the
coefficients `A_i(x; t)`. -/
private theorem pow_card_mul_sum_prod {s : Finset ι} {u : Finset κ} {x : ι → K} {y : κ → K}
    (hy : Set.InjOn y u) (t : K) (hxy : ∀ i ∈ s, ∀ j ∈ u, t * x i * y j ≠ 1) :
    t ^ #u * ∑ i ∈ s, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j) =
      t ^ #u * ∑ i ∈ s, ∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k) + (t - 1) *
        ∑ i ∈ s, ∑ j ∈ u, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
          (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
            (t * x i * y j / (1 - t * x i * y j)) := by
  rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  have h := prod_sub_mul_div_one_sub_mul hy t (w := t * x i) (hxy i hi)
  have h' : ∏ j ∈ u, (t - t * x i * y j) / (1 - t * x i * y j) =
      t ^ #u * ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun j _ ↦ by ring
  rw [h'] at h
  simp only [mul_assoc, ← mul_sum] at h ⊢
  linear_combination (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) * h

/-- The double sum in `pow_card_mul_sum_prod` is symmetric in the two alphabets. -/
private theorem sum_sum_comm_alphabet (s : Finset ι) (u : Finset κ) (x : ι → K) (y : κ → K)
    (t : K) :
    ∑ i ∈ s, ∑ j ∈ u, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) * (t * x i * y j / (1 - t * x i * y j)) =
      ∑ j ∈ u, ∑ i ∈ s, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
        (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
          (t * y j * x i / (1 - t * y j * x i)) := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by ring

/-- **Macdonald's kernel identity for alphabets of different sizes.** For distinct `x i`, `i ∈ s`,
distinct `y j`, `j ∈ u`, and `t xᵢ yⱼ ≠ 1`, write
`S(x; y) = ∑ᵢ A_i(x; t) ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ)` with
`A_i(x; t) = ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)`. Then
`t ^ #u (1 + (t - 1) S(x; y)) = t ^ #s (1 + (t - 1) S(y; x))`. -/
theorem pow_card_mul_one_add_sub_one_mul_sum_prod_div_comm {s : Finset ι} {u : Finset κ}
    {x : ι → K} {y : κ → K} (hx : Set.InjOn x s) (hy : Set.InjOn y u) (t : K)
    (hxy : ∀ i ∈ s, ∀ j ∈ u, t * x i * y j ≠ 1) :
    t ^ #u * (1 + (t - 1) * ∑ i ∈ s, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j)) =
      t ^ #s * (1 + (t - 1) * ∑ j ∈ u, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
        ∏ i ∈ s, (1 - y j * x i) / (1 - t * y j * x i)) := by
  have hyx (j : κ) (hj : j ∈ u) (i : ι) (hi : i ∈ s) : t * y j * x i ≠ 1 := by
    rw [mul_right_comm]
    exact hxy i hi j hj
  have h₁ := pow_card_mul_sum_prod hy t hxy
  have h₂ := pow_card_mul_sum_prod hx t hyx
  rw [sum_prod_mul_sub_div_sub_eq_geom_sum hx] at h₁
  rw [sum_prod_mul_sub_div_sub_eq_geom_sum hy] at h₂
  linear_combination (t - 1) * h₁ - (t - 1) * h₂ + t ^ #u * geom_sum_mul t #s -
    t ^ #s * geom_sum_mul t #u + (t - 1) ^ 2 * sum_sum_comm_alphabet s u x y t

omit [DecidableEq κ] in
/-- The kernel sum at `t = 0` for alphabets of the same size:
`∑ᵢ ∏_{k ≠ i} (-x_k) / (xᵢ - x_k) ∏ⱼ (1 - xᵢ yⱼ) = 1 - ∏ⱼ (-yⱼ) ∏ᵢ (-xᵢ)`, by Lagrange
interpolation of `∏ⱼ (1 - yⱼ X)` at `0`. -/
private theorem sum_prod_div_mul_prod_div_zero {s : Finset ι} {u : Finset κ} {x : ι → K}
    (y : κ → K) (hx : Set.InjOn x s) (hcard : #s = #u) :
    ∑ i ∈ s, (∏ k ∈ s.erase i, (0 * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - 0 * x i * y j) =
      1 - (∏ j ∈ u, -y j) * ∏ i ∈ s, -x i := by
  have hg : (∏ j ∈ u, (1 - C (y j) * X)).natDegree ≤ #s := by
    refine (natDegree_prod_le _ _).trans ((sum_le_sum fun k _ ↦ ?_).trans
      (by simp [hcard] : ∑ _ ∈ u, 1 ≤ #s))
    compute_degree
  have hc : (∏ j ∈ u, (1 - C (y j) * X)).coeff #s = ∏ j ∈ u, -y j := by
    have h := coeff_prod_of_natDegree_le (s := u) (fun j ↦ 1 - C (y j) * X) 1
      fun j _ ↦ by compute_degree
    rw [mul_one, ← hcard] at h
    rw [h]
    refine prod_congr rfl fun j _ ↦ ?_
    rw [coeff_sub, coeff_one, coeff_C_mul_X]
    simp
  -- Subtract the multiple of the nodal polynomial with the same top coefficient.
  have hdeg : (∏ j ∈ u, (1 - C (y j) * X) - C (∏ j ∈ u, -y j) * nodal s x).degree < #s := by
    rw [degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sub, coeff_C_mul]
    rcases hm.eq_or_lt with rfl | hm
    · rw [hc, ← natDegree_nodal (s := s) (v := x), nodal_monic.coeff_natDegree, mul_one, sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt hm),
        coeff_eq_zero_of_natDegree_lt (p := nodal s x) (by rwa [natDegree_nodal]), mul_zero,
        sub_zero]
  have h := congrArg (eval 0) (eq_interpolate hx hdeg)
  rw [interpolate_apply, eval_finsetSum] at h
  have h₀ : (∏ j ∈ u, (1 - C (y j) * X) - C (∏ j ∈ u, -y j) * nodal s x).eval 0 =
      1 - (∏ j ∈ u, -y j) * ∏ i ∈ s, -x i := by
    simp [eval_prod, eval_nodal]
  rw [← h₀, h]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [eval_mul, eval_C, eval_sub, eval_mul, eval_C, eval_nodal_at_node hi, mul_zero, sub_zero,
    eval_basis, mul_comm]
  simp only [zero_mul, sub_zero, div_one, zero_sub, eval_prod, eval_sub, eval_one, eval_mul, eval_C,
    eval_X]
  congr 1
  exact prod_congr rfl fun _ _ ↦ by ring

/-- **Macdonald's kernel identity.** For alphabets of the same size, of distinct `x i`, `i ∈ s`,
and distinct `y j`, `j ∈ u`, with `t xᵢ yⱼ ≠ 1`,
`∑ᵢ A_i(x; t) ∏ⱼ (1 - xᵢ yⱼ) / (1 - t xᵢ yⱼ) = ∑ⱼ A_j(y; t) ∏ᵢ (1 - yⱼ xᵢ) / (1 - t yⱼ xᵢ)`,
where `A_i(x; t) = ∏_{k ≠ i} (t xᵢ - x_k) / (xᵢ - x_k)`. Multiplied by the Cauchy kernel `Π`,
the two sides are Macdonald's first difference operator applied to `Π` in the variables `x` and in
the variables `y`. -/
theorem sum_prod_div_mul_prod_div_comm {s : Finset ι} {u : Finset κ} {x : ι → K} {y : κ → K}
    (hx : Set.InjOn x s) (hy : Set.InjOn y u) (hcard : #s = #u) (t : K)
    (hxy : ∀ i ∈ s, ∀ j ∈ u, t * x i * y j ≠ 1) :
    ∑ i ∈ s, (∏ k ∈ s.erase i, (t * x i - x k) / (x i - x k)) *
        ∏ j ∈ u, (1 - x i * y j) / (1 - t * x i * y j) =
      ∑ j ∈ u, (∏ k ∈ u.erase j, (t * y j - y k) / (y j - y k)) *
        ∏ i ∈ s, (1 - y j * x i) / (1 - t * y j * x i) := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [sum_prod_div_mul_prod_div_zero y hx hcard, sum_prod_div_mul_prod_div_zero x hy hcard.symm,
      mul_comm]
  have hyx (j : κ) (hj : j ∈ u) (i : ι) (hi : i ∈ s) : t * y j * x i ≠ 1 := by
    rw [mul_right_comm]
    exact hxy i hi j hj
  have h₁ := pow_card_mul_sum_prod hy t hxy
  have h₂ := pow_card_mul_sum_prod hx t hyx
  rw [sum_prod_mul_sub_div_sub_eq_geom_sum hx, ← hcard] at h₁
  rw [sum_prod_mul_sub_div_sub_eq_geom_sum hy, ← hcard] at h₂
  refine mul_left_cancel₀ (pow_ne_zero #s ht) ?_
  linear_combination h₁ - h₂ + (t - 1) * sum_sum_comm_alphabet s u x y t

end Lagrange
