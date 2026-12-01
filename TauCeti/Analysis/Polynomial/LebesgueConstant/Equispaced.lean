/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.LebesgueConstant.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.LinearAlgebra.Lagrange

/-!
# Lebesgue constants of equally spaced nodes

For `n : ℕ`, the `n + 1` equally spaced points of `[-1, 1]` are
`TauCeti.equispacedNode n j = -1 + 2 * j / n` for `j ≤ n` (all equal to `-1` when `n = 0`).
For `n ≥ 1`, under the affine rescaling `t = n * (x + 1) / 2`, they map to `0, 1, ..., n` on
`[0, n]`, leaving the Lebesgue function and Lebesgue constant unchanged.

Evaluating the Lebesgue function at the midpoint `-1 + 1 / n` of the first subinterval gives the
exponential lower bound `2 ^ n / (4 * n ^ 2) < Λ` (`TauCeti.lt_lebesgueConstant_equispacedNode`),
and bounding the basis products on each subinterval `[m, m + 1]` of `[0, n]` gives the upper bound
`Λ ≤ 2 ^ n` (`TauCeti.lebesgueConstant_equispacedNode_le`).

## Main declarations

* `TauCeti.equispacedNode`: the equally spaced points `-1 + 2 * j / n`.
* `TauCeti.lt_lebesgueConstant_equispacedNode`: exponential lower bound
  `2 ^ n / (4 * n ^ 2) < Λ` for `n ≥ 1`.
* `TauCeti.lebesgueConstant_equispacedNode_le`: upper bound `Λ ≤ 2 ^ n` for `n ≥ 1`.

## References

* L. N. Trefethen and J. A. C. Weideman, *Two results on polynomial interpolation in equally spaced
  points*, J. Approx. Theory 65 (1991), 247–260.
-/

public section

noncomputable section

open Finset Set

namespace TauCeti

/-- The equally spaced points `-1 + 2 * j / n` of `[-1, 1]`; for `j ≤ n` and `n ≥ 1`, these are
the `n + 1` nodes of step `2 / n` from `-1` to `1`. -/
def equispacedNode (n j : ℕ) : ℝ :=
  -1 + 2 * j / n

/-- The defining formula of `equispacedNode`. -/
theorem equispacedNode_def (n j : ℕ) :
    equispacedNode n j = -1 + 2 * j / n :=
  (rfl)

@[simp]
theorem equispacedNode_zero (n : ℕ) : equispacedNode n 0 = -1 := by
  simp [equispacedNode_def]

@[simp]
theorem equispacedNode_self {n : ℕ} (hn : n ≠ 0) : equispacedNode n n = 1 := by
  rw [equispacedNode_def, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hn)]
  norm_num

/-- Every `equispacedNode n j` with `j ≤ n` lies in `[-1, 1]`. -/
theorem equispacedNode_mem_Icc {n j : ℕ} (hj : j ≤ n) :
    equispacedNode n j ∈ Icc (-1 : ℝ) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : j = 0 := Nat.le_zero.mp hj
    subst h0
    norm_num [equispacedNode_def]
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [equispacedNode_def]
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ) ≤ 2 * j / n := by positivity
    linarith
  have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  have : 2 * (j : ℝ) / n ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
  linarith

/-- The equally spaced points `equispacedNode n j`, `j ≤ n`, are distinct. -/
theorem equispacedNode_injOn (n : ℕ) :
    Set.InjOn (equispacedNode n) (Finset.range (n + 1)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  intro i _ j _ hij
  rw [equispacedNode_def, equispacedNode_def, add_right_inj] at hij
  have hij' : (i : ℝ) = (j : ℝ) := by
    have := congrArg (fun x ↦ x * (n : ℝ) / 2) hij
    simpa [hn0] using this
  exact Nat.cast_injective hij'

/-- `equispacedNode n` as an affine image of `Nat.cast`. -/
theorem equispacedNode_eq_affine (n j : ℕ) :
    equispacedNode n j = (2 / (n : ℝ)) * (j : ℝ) + (-1) := by
  rw [equispacedNode_def]
  ring

/-- The Lebesgue constant of the `n + 1` equally spaced points on `[-1, 1]` equals the Lebesgue
constant of `{0, 1, ..., n}` on `[0, n]`. -/
theorem lebesgueConstant_equispacedNode_eq (n : ℕ) :
    lebesgueConstant (-1) 1 (Finset.range (n + 1)) (equispacedNode n) =
      lebesgueConstant 0 n (Finset.range (n + 1)) Nat.cast := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [zero_add, Finset.range_one, Nat.cast_zero,
      lebesgueConstant_singleton (by norm_num : (-1 : ℝ) ≤ 1), lebesgueConstant_singleton le_rfl]
  have hc : (0 : ℝ) < 2 / n := div_pos zero_lt_two (Nat.cast_pos.mpr hn)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have h := lebesgueConstant_affine 0 n (Finset.range (n + 1)) Nat.cast hc (-1)
  rw [mul_zero, zero_add, div_mul_cancel₀ _ hn0, ← funext (equispacedNode_eq_affine n)] at h
  norm_num at h
  exact h

/-- Product of `|1 / 2 - k|` for `k = 0, ..., n`. -/
private lemma prod_abs_half_sub_natCast (n : ℕ) :
    ∏ k ∈ Finset.range (n + 1), |(1 / 2 : ℝ) - k| =
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ)) := by
  cases n with
  | zero => norm_num
  | succ m =>
    rw [Finset.prod_range_succ', Nat.cast_zero, sub_zero, abs_of_pos (by norm_num)]
    have hcongr : ∏ k ∈ Finset.range (m + 1), |(1 / 2 : ℝ) - ((k : ℕ) + 1 : ℕ)| =
        ∏ k ∈ Finset.range (m + 1), (((2 * k + 1 : ℕ) : ℝ) / 2) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])]
      push_cast; ring
    have hodd : ∏ k ∈ Finset.range (m + 1), (2 * k + 1) = (2 * m + 1).doubleFactorial := by
      rw [Finset.prod_range_succ', mul_zero, zero_add, mul_one,
        ← Nat.doubleFactorial_eq_prod_odd]
    have hfac : ((2 * (m + 1)).factorial : ℝ) =
        (2 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) *
          ((2 * m + 1).doubleFactorial : ℝ) := by
      have h := Nat.factorial_eq_mul_doubleFactorial (2 * m + 1)
      rw [show 2 * m + 1 + 1 = 2 * (m + 1) by omega, Nat.doubleFactorial_two_mul] at h
      exact_mod_cast h
    have hm1 : (((m + 1).factorial : ℝ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.cast_prod, hodd, hfac]
    rw [show 2 * (m + 1) + 1 = (m + 1) + (m + 1) + 1 by omega, pow_add, pow_add, pow_one]
    field_simp; ring

/-- Per-node lower bound on `|(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval (1 / 2)|`. -/
private lemma le_abs_eval_basis_natCast_half {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
        ((j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹) ≤
      |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval (1 / 2)| := by
  have hjmem : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
  have hne : |(1 / 2 : ℝ) - j| ≠ 0 := abs_ne_zero.mpr fun h ↦ by
    have h2j : 2 * j = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = 1)
    omega
  have hprod_erase : ∏ k ∈ (Finset.range (n + 1)).erase j, |(1 / 2 : ℝ) - k| =
      (∏ k ∈ Finset.range (n + 1), |(1 / 2 : ℝ) - k|) / |(1 / 2 : ℝ) - j| := by
    rw [← Finset.mul_prod_erase (Finset.range (n + 1)) (fun k ↦ |(1 / 2 : ℝ) - k|) hjmem,
      mul_div_cancel_left₀ _ hne]
  have hden_le : |(1 / 2 : ℝ) - j| ≤ (2 * n - 1 : ℝ) / 2 := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · norm_num; linarith
    · have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hjpos
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  have h2n1 : (0 : ℝ) < 2 * n - 1 := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have _ : (0 : ℝ) < (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by positivity
  rw [Lagrange.abs_eval_basis_natCast hj (1 / 2), hprod_erase, prod_abs_half_sub_natCast, div_div]
  calc ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
        ((j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹)
      = ((2 * n).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) * ((2 * n - 1 : ℝ) / 2) *
            ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
        rw [pow_succ]; field_simp
    _ ≤ ((2 * n).factorial : ℝ) /
          ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) * |(1 / 2 : ℝ) - j| *
            ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by gcongr
    _ = ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ)) /
          (|(1 / 2 : ℝ) - j| * ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by ring

/-- **Exponential lower bound for the Lebesgue constants of equally spaced points.** For `n ≥ 1`
and the `n + 1` equally spaced points of `[-1, 1]`, `2 ^ n / (4 * n ^ 2) < Λ`. -/
theorem lt_lebesgueConstant_equispacedNode {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (4 * n ^ 2) <
      lebesgueConstant (-1) 1 (Finset.range (n + 1)) (equispacedNode n) := by
  rw [lebesgueConstant_equispacedNode_eq]
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) n :=
    ⟨by norm_num, by exact_mod_cast le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1) (by exact_mod_cast hn)⟩
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have h2n1 : (0 : ℝ) < 2 * n - 1 := by linarith
  have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hcb : (4 : ℝ) ^ n ≤ 2 * (n : ℝ) * (Nat.centralBinom n : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
  have hcb_eq : (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose (K := ℝ) (by omega),
      show 2 * n - n = n by omega, ← sq]
    field_simp
  have hlower : (2 : ℝ) ^ n / (2 * n * (2 * n - 1)) ≤
      lebesgueFunction (Finset.range (n + 1)) Nat.cast (1 / 2) := by
    calc (2 : ℝ) ^ n / (2 * n * (2 * n - 1))
        ≤ ((Nat.centralBinom n : ℝ) / 4 ^ n) * ((2 : ℝ) ^ n / (2 * n - 1)) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          calc (2 : ℝ) ^ n / (2 * n * (2 * n - 1)) * ((4 : ℝ) ^ n * (2 * n - 1))
              = (2 : ℝ) ^ n * (4 : ℝ) ^ n / (2 * n) := by field_simp
            _ ≤ (2 : ℝ) ^ n * (2 * (n : ℝ) * (Nat.centralBinom n : ℝ)) / (2 * n) := by gcongr
            _ = (Nat.centralBinom n : ℝ) * (2 : ℝ) ^ n := by field_simp
      _ = ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
            ((n.factorial : ℝ)⁻¹ * 2 ^ n) := by
          rw [← hcb_eq, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by rw [pow_mul]; norm_num]
          field_simp
      _ = ∑ j ∈ Finset.range (n + 1),
            ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
              ((j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹) := by
          rw [← Finset.mul_sum, Nat.sum_range_inv_factorial_mul_inv_factorial]
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval (1 / 2)| :=
          Finset.sum_le_sum fun j hj ↦
            le_abs_eval_basis_natCast_half hn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = lebesgueFunction (Finset.range (n + 1)) Nat.cast (1 / 2) :=
          (lebesgueFunction_def _ _ _).symm
  have hstrict : (2 : ℝ) ^ n / (4 * n ^ 2) < (2 : ℝ) ^ n / (2 * n * (2 * n - 1)) :=
    div_lt_div_of_pos_left (by positivity) (by nlinarith) (by nlinarith)
  exact hstrict.trans_le (hlower.trans (lebesgueFunction_le_lebesgueConstant _ _ hmem))

/-- Bound on `∏ k ∈ (Finset.range (n + 1)).erase j, |t - k|` for `t ∈ [m, m + 1]` and
`m + 1 ≤ n`. -/
private lemma prod_abs_sub_natCast_le {n m : ℕ} (hm_succ_le : m + 1 ≤ n)
    {t : ℝ} (hmt : (m : ℝ) ≤ t) (htm : t ≤ (m : ℝ) + 1)
    {j : ℕ} (hj : j ∈ Finset.range (n + 1)) :
    ∏ k ∈ (Finset.range (n + 1)).erase j, |t - k| ≤
      ((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ) := by
  let b : ℕ → ℝ := fun k ↦ if k ≤ m then (m + 1 - k : ℝ) else (k - m : ℝ)
  have hb_ge_one (k : ℕ) : 1 ≤ b k := by
    dsimp only [b]
    split_ifs with h
    · have : (k : ℝ) ≤ m := Nat.cast_le.mpr h
      linarith
    · have : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
      linarith
  have habs_le_b (k : ℕ) : |t - k| ≤ b k := by
    dsimp only [b]
    split_ifs with h
    · have hk : (k : ℝ) ≤ m := Nat.cast_le.mpr h
      rw [abs_of_nonneg (by linarith)]; linarith
    · have hk : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
  have h1 : ∏ k ∈ Finset.range (m + 1), b k = ((m + 1).factorial : ℝ) := by
    calc ∏ k ∈ Finset.range (m + 1), b k
        = ∏ k ∈ Finset.range (m + 1), ((m + 1 - k : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          simp only [b, hkm, ↓reduceIte, Nat.cast_sub (by omega : k ≤ m + 1), Nat.cast_add,
            Nat.cast_one]
      _ = (((m + 1).descFactorial (m + 1) : ℕ) : ℝ) := by
          rw [← Nat.cast_prod, ← Nat.descFactorial_eq_prod_range]
      _ = ((m + 1).factorial : ℝ) := by rw [Nat.descFactorial_self]
  have h2 : ∏ k ∈ Finset.Ico (m + 1) (n + 1), b k = ((n - m).factorial : ℝ) := by
    calc ∏ k ∈ Finset.Ico (m + 1) (n + 1), b k
        = ∏ i ∈ Finset.range (n - m), b (m + 1 + i) := by
          rw [Finset.prod_Ico_eq_prod_range, show n + 1 - (m + 1) = n - m by omega]
      _ = ∏ i ∈ Finset.range (n - m), ((i + 1 : ℕ) : ℝ) := by
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          have hnot : ¬ (m + 1 + i ≤ m) := by omega
          simp only [b, hnot, ↓reduceIte, Nat.cast_add, Nat.cast_one]
          ring
      _ = ((n - m).factorial : ℝ) := by
          rw [← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  calc ∏ k ∈ (Finset.range (n + 1)).erase j, |t - k|
      ≤ ∏ k ∈ (Finset.range (n + 1)).erase j, b k :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun k _ ↦ habs_le_b k)
    _ ≤ b j * ∏ k ∈ (Finset.range (n + 1)).erase j, b k :=
        le_mul_of_one_le_left (Finset.prod_nonneg fun k _ ↦ zero_le_one.trans (hb_ge_one k))
          (hb_ge_one j)
    _ = ∏ k ∈ Finset.range (n + 1), b k := Finset.mul_prod_erase _ _ hj
    _ = ((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ) := by
        rw [← Finset.prod_range_mul_prod_Ico b (by omega : m + 1 ≤ n + 1), h1, h2]

/-- **Upper bound for the Lebesgue constants of equally spaced points.** For `n ≥ 1`, the
Lebesgue constant of the `n + 1` equally spaced points of `[-1, 1]` is at most `2 ^ n`. -/
theorem lebesgueConstant_equispacedNode_le {n : ℕ} (hn : 1 ≤ n) :
    lebesgueConstant (-1) 1 (Finset.range (n + 1)) (equispacedNode n) ≤ 2 ^ n := by
  rw [lebesgueConstant_equispacedNode_eq]
  refine lebesgueConstant_le (Nat.cast_nonneg n) _ _ fun t ht ↦ ?_
  let m : ℕ := min (Nat.floor t) (n - 1)
  have hm_le : m ≤ n - 1 := min_le_right _ _
  have hm_succ_le : m + 1 ≤ n := by omega
  have hmt : (m : ℝ) ≤ t := (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ht.1)
  have htm : t ≤ (m : ℝ) + 1 := by
    dsimp only [m]
    rcases le_total (Nat.floor t) (n - 1) with h | h
    · rw [min_eq_left h]; exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h]
      have hmn : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [hmn]; exact ht.2
  have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hm! : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hnm! : ((n - m).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
  have hchoose_le : (m + 1 : ℝ) / (n.choose m : ℝ) ≤ 1 := by
    have h1 : m + 1 ≤ n.choose m :=
      (Nat.choose_succ_self_right m).symm.trans_le (Nat.choose_le_choose m hm_succ_le)
    have hpos : (0 : ℝ) < n.choose m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact (div_le_one hpos).mpr (by exact_mod_cast h1)
  have hchoose_m : (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) =
      (n.choose m : ℝ) := (Nat.cast_choose (K := ℝ) (by omega)).symm
  calc lebesgueFunction (Finset.range (n + 1)) Nat.cast t
      = ∑ j ∈ Finset.range (n + 1), |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval t| :=
        lebesgueFunction_def _ _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          ((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ) *
            ((j.factorial : ℝ)⁻¹ * ((n - j).factorial : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        rw [Lagrange.abs_eval_basis_natCast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) t,
          div_eq_mul_inv, mul_inv]
        gcongr
        exact prod_abs_sub_natCast_le hm_succ_le hmt htm hj
    _ = (((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ)) * ((n.factorial : ℝ)⁻¹ * 2 ^ n) := by
        rw [← Finset.mul_sum, Nat.sum_range_inv_factorial_mul_inv_factorial]
    _ = (2 : ℝ) ^ n * ((m + 1 : ℝ) / (n.choose m : ℝ)) := by
        rw [← hchoose_m, Nat.factorial_succ, Nat.cast_mul]; field_simp; push_cast; ring
    _ ≤ (2 : ℝ) ^ n * 1 := by gcongr
    _ = (2 : ℝ) ^ n := mul_one _

end TauCeti
