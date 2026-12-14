/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Algebra.BigOperators.Finset.Fiber.Basic
import TauCeti.Algebra.MvPolynomial.Eval
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.MeanInequalities.LogSum

/-!
# Baum–Eagon growth transforms of polynomials on products of simplices

For a block map `b : σ → ι` on a finite coordinate type `σ`, the product of probability simplices
`TauCeti.ProdSimplex b` consists of nonnegative vectors `x : σ → ℝ` whose coordinates sum to `1`
on every fiber of `b`. Given a real multivariate polynomial `P : MvPolynomial σ ℝ`, the block total
`TauCeti.blockTotal P b x j` is `∑ k with b k = b j, x k * (∂P/∂X_k)(x)`, and the Baum–Eagon
growth transform `TauCeti.growthTransform P b x` maps `j` to
`x j * (∂P/∂X_j)(x) / blockTotal P b x j` on blocks of nonzero total and leaves `x j` unchanged
on blocks of total `0`.

When `P` has nonnegative coefficients, `growthTransform P b` maps `ProdSimplex b` into itself,
never decreases `P`, and preserves `P(x)` only at fixed points (`eval_le_eval_growthTransform`).
At an interior point (`∀ j, 0 < x j`), the fixed points of `growthTransform P b` are precisely the
critical points of `P` along directions whose block sums vanish (`growthTransform_eq_self_iff`).

## Main definitions

* `TauCeti.ProdSimplex`: the product of simplices determined by a block map `b : σ → ι`.
* `TauCeti.blockTotal`: the sum `∑ k with b k = b j, x k * (∂P/∂X_k)(x)` over the block of `j`.
* `TauCeti.growthTransform`: the Baum–Eagon growth transform on `ProdSimplex b`.

## Main results

* `TauCeti.growthTransform_mem_prodSimplex`: the growth transform preserves `ProdSimplex b`.
* `TauCeti.eval_le_eval_growthTransform`: the Baum–Eagon–Sell growth inequality and strictness at
  non-fixed points.
* `TauCeti.growthTransform_eq_self_iff`: interior fixed points coincide with critical points on
  `ProdSimplex b`.

## References

* L. E. Baum and J. A. Eagon, *An inequality with applications to statistical estimation for
  probabilistic functions of Markov processes and to a model for ecology*, Bull. Amer. Math. Soc.
  73 (1967), 360–363.
* L. E. Baum and G. R. Sell, *Growth transformations for functions on manifolds*, Pacific J. Math.
  27 (1968), 211–227, Theorem 9 and p. 219.
-/

public section

open Finset

namespace TauCeti

section Definitions

variable {σ ι : Type*} [Fintype σ] [DecidableEq ι]

/-- The product of probability simplices cut out by a block map `b : σ → ι`: nonnegative vectors
whose coordinates sum to `1` on every block. -/
def ProdSimplex (b : σ → ι) : Set (σ → ℝ) :=
  {x | (∀ j, 0 ≤ x j) ∧ ∀ j, ∑ k with b k = b j, x k = 1}

/-- Membership in `ProdSimplex b`: all coordinates are nonnegative and each block sums to `1`. -/
@[simp]
theorem mem_prodSimplex_iff {b : σ → ι} {x : σ → ℝ} :
    x ∈ ProdSimplex b ↔ (∀ j, 0 ≤ x j) ∧ ∀ j, ∑ k with b k = b j, x k = 1 :=
  Iff.rfl

/-- The block total `∑ k with b k = b j, x k * (∂P/∂X_k)(x)` over the block of coordinate `j`. -/
noncomputable def blockTotal (P : MvPolynomial σ ℝ) (b : σ → ι) (x : σ → ℝ) (j : σ) : ℝ :=
  ∑ k with b k = b j, x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)

/-- Unfolding lemma for `blockTotal`. -/
theorem blockTotal_def (P : MvPolynomial σ ℝ) (b : σ → ι) (x : σ → ℝ) (j : σ) :
    blockTotal P b x j = ∑ k with b k = b j, x k * MvPolynomial.eval x (MvPolynomial.pderiv k P) :=
  by rfl

/-- Two coordinates in the same block have the same `blockTotal`. -/
theorem blockTotal_congr_of_eq (P : MvPolynomial σ ℝ) (b : σ → ι) (x : σ → ℝ) {j k : σ}
    (h : b j = b k) : blockTotal P b x j = blockTotal P b x k := by
  simp only [blockTotal_def, h]

/-- The Baum–Eagon growth transform of `P` at `x`: on each block of nonzero total,
`x j * (∂P/∂X_j)(x)` divided by the block total; on a block of total `0`, `x j` itself. -/
noncomputable def growthTransform (P : MvPolynomial σ ℝ) (b : σ → ι) (x : σ → ℝ) (j : σ) : ℝ :=
  if blockTotal P b x j = 0 then x j
  else x j * MvPolynomial.eval x (MvPolynomial.pderiv j P) / blockTotal P b x j

/-- Unfolding lemma for `growthTransform`. -/
theorem growthTransform_apply (P : MvPolynomial σ ℝ) (b : σ → ι) (x : σ → ℝ) (j : σ) :
    growthTransform P b x j =
      if blockTotal P b x j = 0 then x j
      else x j * MvPolynomial.eval x (MvPolynomial.pderiv j P) / blockTotal P b x j :=
  by rfl

/-- On a block of total `0`, `growthTransform` leaves the coordinate unchanged. -/
theorem growthTransform_eq_self_of_blockTotal_eq_zero {P : MvPolynomial σ ℝ} {b : σ → ι}
    {x : σ → ℝ} {j : σ} (h : blockTotal P b x j = 0) :
    growthTransform P b x j = x j := by
  simp [growthTransform_apply, h]

/-- On a block of nonzero total, `growthTransform` rescales `x j * (∂P/∂X_j)(x)` by the block
total. -/
theorem growthTransform_eq_div_of_blockTotal_ne_zero {P : MvPolynomial σ ℝ} {b : σ → ι}
    {x : σ → ℝ} {j : σ} (h : blockTotal P b x j ≠ 0) :
    growthTransform P b x j =
      x j * MvPolynomial.eval x (MvPolynomial.pderiv j P) / blockTotal P b x j := by
  simp [growthTransform_apply, h]

end Definitions

section GrowthTransform

variable {σ ι : Type*} [Fintype σ] [DecidableEq ι]

/-- For a polynomial with nonnegative coefficients and a nonnegative vector `x`, every block total
is nonnegative. -/
theorem blockTotal_nonneg {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : ∀ k, 0 ≤ x k) (j : σ) :
    0 ≤ blockTotal P b x j :=
  Finset.sum_nonneg fun k _ ↦ MvPolynomial.mul_eval_pderiv_nonneg hP hx k

/-- The Baum–Eagon growth transform maps `ProdSimplex b` into itself whenever `P` has nonnegative
coefficients. -/
theorem growthTransform_mem_prodSimplex (P : MvPolynomial σ ℝ) (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) :
    growthTransform P b x ∈ ProdSimplex b := by
  refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [growthTransform_apply]
    split_ifs
    · exact hx.1 j
    · exact div_nonneg (MvPolynomial.mul_eval_pderiv_nonneg hP hx.1 j)
        (blockTotal_nonneg hP b hx.1 j)
  · by_cases hW : blockTotal P b x j = 0
    · calc ∑ k with b k = b j, growthTransform P b x k
          = ∑ k with b k = b j, x k := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hbk : b k = b j := (Finset.mem_filter.mp hk).2
            rw [growthTransform_eq_self_of_blockTotal_eq_zero
              ((blockTotal_congr_of_eq P b x hbk).trans hW)]
        _ = 1 := hx.2 j
    · calc ∑ k with b k = b j, growthTransform P b x k
          = ∑ k with b k = b j,
              x k * MvPolynomial.eval x (MvPolynomial.pderiv k P) / blockTotal P b x j := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hbk : b k = b j := (Finset.mem_filter.mp hk).2
            have hWk : blockTotal P b x k = blockTotal P b x j := blockTotal_congr_of_eq P b x hbk
            rw [growthTransform_eq_div_of_blockTotal_ne_zero (hWk.symm ▸ hW), hWk]
        _ = blockTotal P b x j / blockTotal P b x j := by
            simp_rw [div_eq_mul_inv, ← Finset.sum_mul, blockTotal_def]
        _ = 1 := div_self hW

/-- When `P(x) = 0` for a polynomial with nonnegative coefficients at a nonnegative vector `x`,
every coordinate weight `x j * (∂P/∂X_j)(x)` vanishes, so `growthTransform P b x = x`. -/
theorem growthTransform_eq_self_of_eval_eq_zero {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : ∀ j, 0 ≤ x j) (h0 : MvPolynomial.eval x P = 0) :
    growthTransform P b x = x := by
  have hterm : ∀ m ∈ P.support, P.coeff m * ∏ k ∈ m.support, x k ^ m k = 0 := by
    rw [MvPolynomial.eval_eq] at h0
    exact (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      MvPolynomial.coeff_mul_prod_pow_nonneg hP hx m).mp h0
  have hw0 : ∀ j, x j * MvPolynomial.eval x (MvPolynomial.pderiv j P) = 0 := by
    intro j
    rw [P.mul_eval_pderiv_eq_sum]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have htm := hterm m hm
    calc P.coeff m * (m j : ℝ) * ∏ k ∈ m.support, x k ^ m k
        = (m j : ℝ) * (P.coeff m * ∏ k ∈ m.support, x k ^ m k) := by ring
      _ = 0 := by rw [htm, mul_zero]
  funext j
  apply growthTransform_eq_self_of_blockTotal_eq_zero
  simp [blockTotal_def, hw0]

omit [Fintype σ] in
private lemma pos_of_mul_eval_pderiv_pos {P : MvPolynomial σ ℝ} {x : σ → ℝ} (hx : ∀ j, 0 ≤ x j)
    {j : σ} (hw : 0 < x j * MvPolynomial.eval x (MvPolynomial.pderiv j P)) : 0 < x j := by
  by_contra hx0
  have : x j = 0 := le_antisymm (not_lt.mp hx0) (hx j)
  simp [this] at hw

omit [Fintype σ] in
private lemma mul_eval_pderiv_pos_of_mem_active {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    {x : σ → ℝ} (hx : ∀ k, 0 ≤ x k) {m : σ →₀ ℕ} (hm : m ∈ P.support)
    (htm : 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k) {j : σ} (hj : j ∈ m.support) :
    0 < x j * MvPolynomial.eval x (MvPolynomial.pderiv j P) := by
  have hmj : (0 : ℝ) < (m j : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hj))
  rw [P.mul_eval_pderiv_eq_sum]
  have hterm_j : 0 < P.coeff m * (m j : ℝ) * ∏ k ∈ m.support, x k ^ m k := by
    have : P.coeff m * (m j : ℝ) * ∏ k ∈ m.support, x k ^ m k =
        (m j : ℝ) * (P.coeff m * ∏ k ∈ m.support, x k ^ m k) := by ring
    rw [this]; exact mul_pos hmj htm
  exact lt_of_lt_of_le hterm_j (Finset.single_le_sum
    (f := fun n ↦ P.coeff n * (n j : ℝ) * ∏ k ∈ n.support, x k ^ n k)
    (fun n _ ↦ by
      rw [mul_right_comm]
      exact mul_nonneg (MvPolynomial.coeff_mul_prod_pow_nonneg hP hx n) (Nat.cast_nonneg _)) hm)

omit [Fintype σ] in
private lemma coord_pos_of_mem_active {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    {x : σ → ℝ} (hx : ∀ k, 0 ≤ x k) {m : σ →₀ ℕ} (hm : m ∈ P.support)
    (htm : 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k) {j : σ} (hj : j ∈ m.support) :
    0 < x j :=
  pos_of_mul_eval_pderiv_pos hx (mul_eval_pderiv_pos_of_mem_active hP hx hm htm hj)

private lemma growthTransform_pos_of_mem_active {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) {m : σ →₀ ℕ} (hm : m ∈ P.support)
    (htm : 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k) {j : σ} (hj : j ∈ m.support) :
    0 < growthTransform P b x j := by
  have hwj := mul_eval_pderiv_pos_of_mem_active hP hx.1 hm htm hj
  have hW : 0 < blockTotal P b x j := by
    rw [blockTotal_def]
    exact lt_of_lt_of_le hwj (Finset.single_le_sum
      (f := fun k ↦ x k * MvPolynomial.eval x (MvPolynomial.pderiv k P))
      (s := Finset.univ.filter fun k ↦ b k = b j)
      (fun k _ ↦ MvPolynomial.mul_eval_pderiv_nonneg hP hx.1 k)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩))
  rw [growthTransform_eq_div_of_blockTotal_ne_zero hW.ne']
  exact div_pos hwj hW

omit [Fintype σ] in
private lemma active_monomial_x_prod_pos {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    {x : σ → ℝ} (hx : ∀ k, 0 ≤ x k) {m : σ →₀ ℕ} (hm : m ∈ P.support)
    (htm : 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k) :
    0 < ∏ k ∈ m.support, x k ^ m k :=
  Finset.prod_pos fun _ hk ↦ pow_pos (coord_pos_of_mem_active hP hx hm htm hk) _

private lemma active_monomial_growthTransform_prod_pos {P : MvPolynomial σ ℝ}
    (hP : ∀ m, 0 ≤ P.coeff m) (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) {m : σ →₀ ℕ}
    (hm : m ∈ P.support) (htm : 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k) :
    0 < ∏ k ∈ m.support, growthTransform P b x k ^ m k :=
  Finset.prod_pos fun _ hk ↦ pow_pos (growthTransform_pos_of_mem_active hP b hx hm htm hk) _

private lemma sum_weight_log_eq_sum_monomial_log {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    {x T : σ → ℝ} (hx : ∀ j, 0 ≤ x j) :
    ∑ j : σ, (x j * MvPolynomial.eval x (MvPolynomial.pderiv j P)) *
        (Real.log (T j) - Real.log (x j)) =
      ∑ m ∈ P.support.filter (fun m ↦ 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k),
        (P.coeff m * ∏ k ∈ m.support, x k ^ m k) *
          ∑ j ∈ m.support, (m j : ℝ) * (Real.log (T j) - Real.log (x j)) := by
  classical
  set term : (σ →₀ ℕ) → ℝ := fun m ↦ P.coeff m * ∏ k ∈ m.support, x k ^ m k
  set A := P.support.filter fun m ↦ 0 < term m
  have hwA : ∀ j : σ, x j * MvPolynomial.eval x (MvPolynomial.pderiv j P) =
      ∑ m ∈ A, term m * (m j : ℝ) := fun j ↦ by
    rw [P.mul_eval_pderiv_eq_sum]
    have hfilt : ∑ m ∈ A, term m * (m j : ℝ) = ∑ m ∈ P.support, term m * (m j : ℝ) :=
      Finset.sum_filter_of_ne fun m _ hne ↦
        (MvPolynomial.coeff_mul_prod_pow_nonneg hP hx m).lt_of_ne' (left_ne_zero_of_mul hne)
    rw [hfilt]
    exact Finset.sum_congr rfl fun m _ ↦ by simp only [term]; ring
  simp_rw [hwA, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  simp [Finsupp.notMem_support_iff.mp hj]

omit [Fintype σ] in
private lemma sum_active_monomials_eq_eval {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    {x : σ → ℝ} (hx : ∀ k, 0 ≤ x k) :
    ∑ m ∈ P.support.filter (fun m ↦ 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k),
      P.coeff m * ∏ k ∈ m.support, x k ^ m k = MvPolynomial.eval x P := by
  classical
  rw [MvPolynomial.eval_eq]
  exact Finset.sum_filter_of_ne fun m _ hne ↦
    (MvPolynomial.coeff_mul_prod_pow_nonneg hP hx m).lt_of_ne' hne

private lemma active_monomial_ratio_sum_pos {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) (hPx : 0 < MvPolynomial.eval x P) :
    0 < ∑ m ∈ P.support.filter (fun m ↦ 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k),
      ((P.coeff m * ∏ k ∈ m.support, x k ^ m k) / MvPolynomial.eval x P) *
        ((∏ k ∈ m.support, growthTransform P b x k ^ m k) / ∏ k ∈ m.support, x k ^ m k) := by
  classical
  set A := P.support.filter fun m ↦ 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k
  have hsumA : ∑ m ∈ A, P.coeff m * ∏ k ∈ m.support, x k ^ m k = MvPolynomial.eval x P := by
    convert sum_active_monomials_eq_eval hP hx.1
  have hA_ne : A.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    rw [hempty, Finset.sum_empty] at hsumA; linarith
  refine Finset.sum_pos (fun m hm ↦ mul_pos (div_pos (Finset.mem_filter.mp hm).2 hPx)
    (div_pos (active_monomial_growthTransform_prod_pos hP b hx (Finset.mem_of_mem_filter m hm)
        (Finset.mem_filter.mp hm).2)
      (active_monomial_x_prod_pos hP hx.1 (Finset.mem_of_mem_filter m hm)
        (Finset.mem_filter.mp hm).2))) hA_ne

private lemma active_monomial_ratio_sum_le {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) (hPx : 0 < MvPolynomial.eval x P) :
    ∑ m ∈ P.support.filter (fun m ↦ 0 < P.coeff m * ∏ k ∈ m.support, x k ^ m k),
      ((P.coeff m * ∏ k ∈ m.support, x k ^ m k) / MvPolynomial.eval x P) *
        ((∏ k ∈ m.support, growthTransform P b x k ^ m k) / ∏ k ∈ m.support, x k ^ m k) ≤
      MvPolynomial.eval (growthTransform P b x) P / MvPolynomial.eval x P := by
  classical
  set T := growthTransform P b x
  set term : (σ →₀ ℕ) → ℝ := fun m ↦ P.coeff m * ∏ k ∈ m.support, x k ^ m k
  set A := P.support.filter fun m ↦ 0 < term m
  have hTmem : T ∈ ProdSimplex b := growthTransform_mem_prodSimplex P hP b hx
  calc ∑ m ∈ A, (term m / MvPolynomial.eval x P) *
        ((∏ k ∈ m.support, T k ^ m k) / ∏ k ∈ m.support, x k ^ m k)
      = (∑ m ∈ A, term m * ((∏ k ∈ m.support, T k ^ m k) / ∏ k ∈ m.support, x k ^ m k)) /
          MvPolynomial.eval x P := by
        simp_rw [div_mul_eq_mul_div, div_eq_mul_inv]
        rw [← Finset.sum_mul]
    _ = (∑ m ∈ A, P.coeff m * ∏ k ∈ m.support, T k ^ m k) / MvPolynomial.eval x P := by
        congr 1
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hxp := (active_monomial_x_prod_pos hP hx.1 (Finset.mem_of_mem_filter m hm)
          (Finset.mem_filter.mp hm).2).ne'
        simp only [term]; field_simp [hxp]
    _ ≤ MvPolynomial.eval T P / MvPolynomial.eval x P := by
        rw [MvPolynomial.eval_eq]
        exact div_le_div_of_nonneg_right
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun m _ _ ↦
            MvPolynomial.coeff_mul_prod_pow_nonneg hP hTmem.1 m) hPx.le

private lemma eval_growthTransform_pos {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) (hPx : 0 < MvPolynomial.eval x P) :
    0 < MvPolynomial.eval (growthTransform P b x) P := by
  have := lt_of_lt_of_le (active_monomial_ratio_sum_pos hP b hx hPx)
    (active_monomial_ratio_sum_le hP b hx hPx)
  rwa [div_pos_iff_of_pos_right hPx] at this

private lemma sum_weight_log_ratio_le {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) (hPx : 0 < MvPolynomial.eval x P) :
    ∑ j : σ, (x j * MvPolynomial.eval x (MvPolynomial.pderiv j P)) *
        (Real.log (growthTransform P b x j) - Real.log (x j)) ≤
      MvPolynomial.eval x P *
        (Real.log (MvPolynomial.eval (growthTransform P b x) P) -
          Real.log (MvPolynomial.eval x P)) := by
  classical
  set T := growthTransform P b x
  set term : (σ →₀ ℕ) → ℝ := fun m ↦ P.coeff m * ∏ k ∈ m.support, x k ^ m k
  set A := P.support.filter fun m ↦ 0 < term m
  have hPT_pos := eval_growthTransform_pos hP b hx hPx
  rw [sum_weight_log_eq_sum_monomial_log hP hx.1]
  have hp_sum : ∑ m ∈ A, term m / MvPolynomial.eval x P = 1 := by
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, sum_active_monomials_eq_eval hP hx.1, mul_inv_cancel₀ hPx.ne']
  have hJ := strictConcaveOn_log_Ioi.concaveOn.le_map_sum (t := A)
    (w := fun m ↦ term m / MvPolynomial.eval x P)
    (p := fun m ↦ (∏ k ∈ m.support, T k ^ m k) / ∏ k ∈ m.support, x k ^ m k)
    (fun m hm ↦ div_nonneg (Finset.mem_filter.mp hm).2.le hPx.le) hp_sum
    (fun m hm ↦ Set.mem_Ioi.mpr (div_pos
      (active_monomial_growthTransform_prod_pos hP b hx (Finset.mem_of_mem_filter m hm)
        (Finset.mem_filter.mp hm).2)
      (active_monomial_x_prod_pos hP hx.1 (Finset.mem_of_mem_filter m hm)
        (Finset.mem_filter.mp hm).2)))
  have hle1 : ∑ m ∈ A, (term m / MvPolynomial.eval x P) *
      Real.log ((∏ k ∈ m.support, T k ^ m k) / ∏ k ∈ m.support, x k ^ m k) ≤
      Real.log (MvPolynomial.eval T P) - Real.log (MvPolynomial.eval x P) := by
    calc _ ≤ Real.log (∑ m ∈ A, (term m / MvPolynomial.eval x P) *
              ((∏ k ∈ m.support, T k ^ m k) / ∏ k ∈ m.support, x k ^ m k)) := by
            simpa only [smul_eq_mul] using hJ
      _ ≤ Real.log (MvPolynomial.eval T P / MvPolynomial.eval x P) :=
            Real.log_le_log (active_monomial_ratio_sum_pos hP b hx hPx)
              (active_monomial_ratio_sum_le hP b hx hPx)
      _ = Real.log (MvPolynomial.eval T P) - Real.log (MvPolynomial.eval x P) :=
            Real.log_div hPT_pos.ne' hPx.ne'
  have hle2 := mul_le_mul_of_nonneg_left hle1 hPx.le
  rw [Finset.mul_sum] at hle2
  refine le_trans (le_of_eq ?_) hle2
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm_supp := Finset.mem_of_mem_filter m hm
  have htm := (Finset.mem_filter.mp hm).2
  have hlogm : Real.log ((∏ k ∈ m.support, T k ^ m k) / ∏ k ∈ m.support, x k ^ m k) =
      ∑ j ∈ m.support, (m j : ℝ) * (Real.log (T j) - Real.log (x j)) := by
    rw [Real.log_div (active_monomial_growthTransform_prod_pos hP b hx hm_supp htm).ne'
        (active_monomial_x_prod_pos hP hx.1 hm_supp htm).ne',
      Real.log_prod fun k hk ↦
        (pow_pos (growthTransform_pos_of_mem_active hP b hx hm_supp htm hk) _).ne',
      Real.log_prod fun k hk ↦ (pow_pos (coord_pos_of_mem_active hP hx.1 hm_supp htm hk) _).ne',
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [Real.log_pow, Real.log_pow]; ring
  rw [hlogm, ← mul_assoc, mul_div_cancel₀ _ hPx.ne']

private lemma block_contrib_eq_gibbs {P : MvPolynomial σ ℝ} (b : σ → ι) {x : σ → ℝ} {j₀ : σ}
    (hW : 0 < ∑ k with b k = b j₀, x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)) :
    ∑ k with b k = b j₀,
        (x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)) *
          (Real.log (growthTransform P b x k) - Real.log (x k)) =
      ∑ k with b k = b j₀,
        (x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)) *
          (Real.log ((x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)) /
              ∑ l with b l = b j₀, x l * MvPolynomial.eval x (MvPolynomial.pderiv l P)) -
            Real.log (x k)) := by
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hbk : b k = b j₀ := (Finset.mem_filter.mp hk).2
  have hWk : blockTotal P b x k =
      ∑ l with b l = b j₀, x l * MvPolynomial.eval x (MvPolynomial.pderiv l P) := by
    simp only [blockTotal_def, hbk]
  rw [growthTransform_eq_div_of_blockTotal_ne_zero (hWk ▸ hW.ne'), hWk]

private lemma block_contrib_nonneg {P : MvPolynomial σ ℝ} (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) (j₀ : σ) :
    0 ≤ ∑ k with b k = b j₀,
        (x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)) *
          (Real.log (growthTransform P b x k) - Real.log (x k)) := by
  set blk := Finset.univ.filter fun k ↦ b k = b j₀
  by_cases hW : 0 < ∑ k ∈ blk, x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)
  · rw [block_contrib_eq_gibbs b hW]
    exact sum_mul_log_div_sub_log_nonneg blk
      (fun k _ ↦ MvPolynomial.mul_eval_pderiv_nonneg hP hx.1 k) hW
      (fun k _ ↦ hx.1 k) (hx.2 j₀).le (fun _ _ hwk ↦ pos_of_mul_eval_pderiv_pos hx.1 hwk)
  · have hW0 : blockTotal P b x j₀ = 0 :=
      le_antisymm (not_lt.mp hW) (blockTotal_nonneg hP b hx.1 j₀)
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦
      MvPolynomial.mul_eval_pderiv_nonneg hP hx.1 k).mp hW0
    exact le_of_eq (Finset.sum_eq_zero fun k hk ↦ by rw [hzero k hk, zero_mul]).symm

private lemma growthTransform_eq_self_of_block_contrib_eq_zero {P : MvPolynomial σ ℝ}
    (hP : ∀ m, 0 ≤ P.coeff m) (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) {j₀ : σ}
    (h0 : ∑ k with b k = b j₀,
        (x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)) *
          (Real.log (growthTransform P b x k) - Real.log (x k)) = 0) :
    growthTransform P b x j₀ = x j₀ := by
  set blk := Finset.univ.filter fun k ↦ b k = b j₀
  by_cases hW : 0 < ∑ k ∈ blk, x k * MvPolynomial.eval x (MvPolynomial.pderiv k P)
  · have hj₀ : j₀ ∈ blk := Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, rfl⟩
    have hxj := eq_div_sum_of_sum_mul_log_div_sub_log_eq_zero blk
      (fun k _ ↦ MvPolynomial.mul_eval_pderiv_nonneg hP hx.1 k) hW
      (fun k _ ↦ hx.1 k) (hx.2 j₀).le (fun _ _ hwk ↦ pos_of_mul_eval_pderiv_pos hx.1 hwk)
      ((block_contrib_eq_gibbs b hW).symm.trans h0) j₀ hj₀
    rw [growthTransform_eq_div_of_blockTotal_ne_zero (by simpa [blockTotal_def, blk] using hW.ne'),
      blockTotal_def]
    exact hxj.symm
  · exact growthTransform_eq_self_of_blockTotal_eq_zero
      (le_antisymm (not_lt.mp hW) (blockTotal_nonneg hP b hx.1 j₀))

/-- **The Baum–Eagon–Sell growth inequality**: for a polynomial `P` with nonnegative coefficients
and a point `x ∈ ProdSimplex b`, the growth transform maps `x` into `ProdSimplex b`, does not
decrease `P`, and preserves `P(x)` only at a fixed point. -/
theorem eval_le_eval_growthTransform (P : MvPolynomial σ ℝ) (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) :
    growthTransform P b x ∈ ProdSimplex b ∧
      MvPolynomial.eval x P ≤ MvPolynomial.eval (growthTransform P b x) P ∧
      (MvPolynomial.eval (growthTransform P b x) P = MvPolynomial.eval x P →
        growthTransform P b x = x) := by
  classical
  refine ⟨growthTransform_mem_prodSimplex P hP b hx, ?_⟩
  rcases (MvPolynomial.eval_nonneg_of_coeff_nonneg hP hx.1).eq_or_lt with hPx0 | hPx
  · have hfix := growthTransform_eq_self_of_eval_eq_zero hP b hx.1 hPx0.symm
    exact ⟨by rw [hfix], fun _ ↦ hfix⟩
  · set w : σ → ℝ := fun j ↦ x j * MvPolynomial.eval x (MvPolynomial.pderiv j P)
    set T := growthTransform P b x
    have hPT_pos := eval_growthTransform_pos hP b hx hPx
    have hlog_le := sum_weight_log_ratio_le hP b hx hPx
    set contrib : ι → ℝ := fun c ↦
      ∑ k with b k = c, w k * (Real.log (T k) - Real.log (x k))
    have hgroup : ∑ j : σ, w j * (Real.log (T j) - Real.log (x j)) =
        ∑ c ∈ Finset.univ.image b, contrib c :=
      (Finset.sum_fiberwise_of_maps_to (g := b)
        (f := fun j ↦ w j * (Real.log (T j) - Real.log (x j)))
        (fun j _ ↦ Finset.mem_image_of_mem b (Finset.mem_univ j))).symm
    have hcontrib_nn : ∀ c ∈ Finset.univ.image b, 0 ≤ contrib c := by
      intro c hc
      obtain ⟨j₀, -, rfl⟩ := Finset.mem_image.mp hc
      exact block_contrib_nonneg hP b hx j₀
    have hsum_nn : 0 ≤ ∑ j : σ, w j * (Real.log (T j) - Real.log (x j)) :=
      hgroup ▸ Finset.sum_nonneg hcontrib_nn
    have hlog_ge : Real.log (MvPolynomial.eval x P) ≤ Real.log (MvPolynomial.eval T P) := by
      nlinarith
    refine ⟨(Real.log_le_log_iff hPx hPT_pos).mp hlog_ge, fun heq ↦ ?_⟩
    have hsum_zero : ∑ c ∈ Finset.univ.image b, contrib c = 0 := by
      rw [← hgroup]
      have h0 : MvPolynomial.eval x P *
          (Real.log (MvPolynomial.eval T P) - Real.log (MvPolynomial.eval x P)) = 0 := by
        rw [heq, sub_self, mul_zero]
      linarith
    have hcontrib_zero := (Finset.sum_eq_zero_iff_of_nonneg hcontrib_nn).mp hsum_zero
    funext j
    exact growthTransform_eq_self_of_block_contrib_eq_zero hP b hx
      (hcontrib_zero (b j) (Finset.mem_image_of_mem b (Finset.mem_univ j)))

/-- For a polynomial `P` with nonnegative coefficients, at an interior point of `ProdSimplex b` (all
coordinates positive), the Baum–Eagon growth transform fixes `x` if and only if the gradient of `P`
at `x` vanishes along every direction whose block sums are `0`. -/
theorem growthTransform_eq_self_iff (P : MvPolynomial σ ℝ) (hP : ∀ m, 0 ≤ P.coeff m)
    (b : σ → ι) {x : σ → ℝ} (hx : x ∈ ProdSimplex b) (hpos : ∀ j, 0 < x j) :
    growthTransform P b x = x ↔
      ∀ d : σ → ℝ, (∀ j, ∑ k with b k = b j, d k = 0) →
        ∑ j, d j * MvPolynomial.eval x (MvPolynomial.pderiv j P) = 0 := by
  rw [sum_mul_eq_zero_iff_const_on_fibers]
  set g : σ → ℝ := fun j ↦ MvPolynomial.eval x (MvPolynomial.pderiv j P)
  have hg_nn : ∀ j, 0 ≤ g j := fun j ↦ MvPolynomial.eval_pderiv_nonneg_of_coeff_nonneg hP hx.1 j
  constructor
  · intro hfix j k hjk
    have hW_eq : blockTotal P b x k = blockTotal P b x j := blockTotal_congr_of_eq P b x hjk.symm
    by_cases hW : blockTotal P b x j = 0
    · have hsum0 : ∑ l with b l = b j, x l * g l = 0 := by simpa [blockTotal_def, g] using hW
      have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (hx.1 l) (hg_nn l)).mp hsum0
      have hgj : g j = 0 := (mul_eq_zero.mp (hterm0 j (by simp))).resolve_left (hpos j).ne'
      have hgk : g k = 0 :=
        (mul_eq_zero.mp (hterm0 k (by simp [hjk]))).resolve_left (hpos k).ne'
      exact hgj.trans hgk.symm
    · have hfj : x j * g j / blockTotal P b x j = x j := by
        simpa [growthTransform_eq_div_of_blockTotal_ne_zero hW, g] using congrFun hfix j
      have hfk : x k * g k / blockTotal P b x j = x k := by
        have hWk : blockTotal P b x k ≠ 0 := hW_eq.symm ▸ hW
        simpa [growthTransform_eq_div_of_blockTotal_ne_zero hWk, hW_eq, g] using congrFun hfix k
      have hgj : g j = blockTotal P b x j := mul_left_cancel₀ (hpos j).ne' ((div_eq_iff hW).mp hfj)
      have hgk : g k = blockTotal P b x j := mul_left_cancel₀ (hpos k).ne' ((div_eq_iff hW).mp hfk)
      exact hgj.trans hgk.symm
  · intro hconst
    funext j
    have hW : blockTotal P b x j = g j := by
      calc blockTotal P b x j
          = ∑ k with b k = b j, x k * g j :=
            Finset.sum_congr rfl fun k hk ↦ by rw [hconst k j (Finset.mem_filter.mp hk).2]
        _ = (∑ k with b k = b j, x k) * g j := by rw [← Finset.sum_mul]
        _ = g j := by rw [hx.2 j, one_mul]
    by_cases hgj : g j = 0
    · exact growthTransform_eq_self_of_blockTotal_eq_zero (hW.trans hgj)
    · rw [growthTransform_eq_div_of_blockTotal_ne_zero (hW.symm ▸ hgj), hW]
      exact mul_div_cancel_right₀ (x j) hgj

end GrowthTransform

end TauCeti
