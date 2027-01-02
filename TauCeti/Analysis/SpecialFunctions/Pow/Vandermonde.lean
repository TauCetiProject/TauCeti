/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Nat.Choose.Cast
import TauCeti.Algebra.BigOperators.Fin
import TauCeti.LinearAlgebra.Vandermonde

/-!
# Real powers of Vandermonde determinants

For real nodes `x` and a real exponent `β`, the real power `|det V(x)| ^ β` of the absolute
Vandermonde determinant is the product `∏_{i<j} |xᵢ - xⱼ| ^ β` of the powered absolute gaps
(`TauCeti.abs_det_vandermonde_rpow_eq_prod`). This is the pair interaction of the beta gas and of
the beta ensembles.

An affine change `x ↦ c x + d` of all the nodes multiplies it by `|c| ^ (β n (n - 1) / 2)`
(`TauCeti.abs_det_vandermonde_const_mul_add_rpow`).

For distinct nodes and an exponent `tᵢ` for each node, the products over `i` of the powers
`(∏_{j ≠ i} |xᵢ - xⱼ|) ^ tᵢ` regroup by pairs into `∏_{i<j} |xᵢ - xⱼ| ^ (tᵢ + tⱼ)`
(`TauCeti.prod_prod_abs_sub_succAbove_rpow`), and a further factor `|det V(x)| ^ β` adds `β` to
every exponent (`TauCeti.prod_prod_abs_sub_succAbove_rpow_mul_abs_det_vandermonde_rpow`).
-/

public section

namespace TauCeti

/-- The real power of the absolute Vandermonde determinant of real nodes is the product of the
powered absolute gaps over the pairs `i < j`; `TauCeti.abs_det_vandermonde_pow_eq_prod` is the
natural-power form over any linearly ordered commutative ring. -/
theorem abs_det_vandermonde_rpow_eq_prod {n : ℕ} (x : Fin n → ℝ) (β : ℝ) :
    |(Matrix.vandermonde x).det| ^ β = ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ β := by
  rw [Matrix.det_vandermonde, Finset.abs_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Finset.abs_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_sub_comm]

/-- An affine change `x ↦ c x + d` of the `n` nodes multiplies the real power of the absolute
Vandermonde determinant with exponent `β` by `|c| ^ (β n (n - 1) / 2)`. -/
theorem abs_det_vandermonde_const_mul_add_rpow {n : ℕ} (c d : ℝ) (x : Fin n → ℝ) (β : ℝ) :
    |(Matrix.vandermonde fun i ↦ c * x i + d).det| ^ β =
      |c| ^ (β * (n * (n - 1) / 2)) * |(Matrix.vandermonde x).det| ^ β := by
  have h : (Matrix.vandermonde fun i ↦ c * x i + d).det =
      c ^ n.choose 2 * (Matrix.vandermonde x).det := by
    rw [Matrix.det_vandermonde_add fun i ↦ c * x i, det_vandermonde_const_mul]
  rw [h, abs_mul, abs_pow, Real.mul_rpow (pow_nonneg (abs_nonneg c) _) (abs_nonneg _),
    ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg c), Nat.cast_choose_two, mul_comm β]

/-- For distinct real nodes `x` and an exponent `t i` for each node, the products of the powered
gaps from each node to the others regroup by pairs of nodes. -/
theorem prod_prod_abs_sub_succAbove_rpow {n : ℕ} {x : Fin (n + 1) → ℝ}
    (hx : Function.Injective x) (t : Fin (n + 1) → ℝ) :
    ∏ i, (∏ j, |x i - x (i.succAbove j)|) ^ t i =
      ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (t i + t j) := by
  have h := Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun j i ↦ |x i - x j| ^ t i
  refine Eq.trans ?_ (h.symm.trans ?_)
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.finsetProd_rpow _ _ fun _ _ ↦ abs_nonneg _, Finset.compl_singleton,
      ← Fin.prod_univ_succAbove_eq_erase]
  · refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j hj ↦ ?_
    rw [abs_sub_comm (x j), ← Real.rpow_add
      (abs_pos.2 (sub_ne_zero.2 (hx.ne (Finset.mem_Ioi.1 hj).ne)))]

/-- For distinct real nodes `x`, multiplying the products of the powered gaps from each node to the
others by a real power `β` of the absolute Vandermonde determinant adds `β` to the exponent of
every pair of nodes. -/
theorem prod_prod_abs_sub_succAbove_rpow_mul_abs_det_vandermonde_rpow {n : ℕ}
    {x : Fin (n + 1) → ℝ} (hx : Function.Injective x) (t : Fin (n + 1) → ℝ) (β : ℝ) :
    (∏ i, (∏ j, |x i - x (i.succAbove j)|) ^ t i) * |(Matrix.vandermonde x).det| ^ β =
      ∏ i, ∏ j ∈ Finset.Ioi i, |x i - x j| ^ (t i + t j + β) := by
  rw [prod_prod_abs_sub_succAbove_rpow hx, abs_det_vandermonde_rpow_eq_prod,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j hj ↦
    (Real.rpow_add (abs_pos.2 (sub_ne_zero.2 (hx.ne (Finset.mem_Ioi.1 hj).ne))) _ _).symm

/-- The Vandermonde factor `∏_{k<l} |x k - x l| ^ b` is at most its factor at one pair `i ≠ j` times
the exponential of a multiple of `∑ k, |x k|`. -/
theorem prod_prod_abs_sub_rpow_le_mul_exp {M : ℕ} {b : ℝ} (hb : 0 ≤ b) {i j : Fin M} (hij : i ≠ j)
    (x : Fin M → ℝ) :
    ∏ k, ∏ l ∈ Finset.Ioi k, |x k - x l| ^ b ≤
      |x i - x j| ^ b * Real.exp (b * (M * M) * ∑ k, |x k|) := by
  wlog h : i < j generalizing i j
  · rw [abs_sub_comm (x i)]
    exact this hij.symm (lt_of_le_of_ne (not_lt.1 h) hij.symm)
  have hle (k l : Fin M) (hkl : k ≠ l) : |x k - x l| ^ b ≤ Real.exp (b * ∑ k, |x k|) := by
    rw [mul_comm, Real.exp_mul]
    gcongr
    calc |x k - x l| ≤ |x k| + |x l| := abs_sub _ _
      _ = ∑ a ∈ {k, l}, |x a| := by rw [Finset.sum_pair hkl]
      _ ≤ ∑ a, |x a| := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _
      _ ≤ _ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  have hmem : (⟨i, j⟩ : Σ _ : Fin M, Fin M) ∈ Finset.univ.sigma fun k ↦ Finset.Ioi k := by
    simp [h]
  rw [Finset.prod_sigma' _ _ fun k l ↦ |x k - x l| ^ b, ← Finset.mul_prod_erase _ _ hmem]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc _ ≤ ∏ _a ∈ (Finset.univ.sigma fun k : Fin M ↦ Finset.Ioi k).erase ⟨i, j⟩,
        Real.exp (b * ∑ k, |x k|) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun a ha ↦ hle _ _
          (Finset.mem_Ioi.1 (Finset.mem_sigma.1 (Finset.mem_of_mem_erase ha)).2).ne
    _ ≤ Real.exp (b * ∑ k, |x k|) ^ (M * M) := by
        rw [Finset.prod_const]
        have hs := Finset.sum_nonneg (s := Finset.univ) (fun k _ ↦ abs_nonneg (x k))
        refine pow_le_pow_right₀ (Real.one_le_exp (mul_nonneg hb hs)) ?_
        simpa using Finset.card_le_univ
          ((Finset.univ.sigma fun k : Fin M ↦ Finset.Ioi k).erase ⟨i, j⟩)
    _ = _ := by
        rw [← Real.exp_natCast_mul]
        push_cast
        ring_nf

end TauCeti
