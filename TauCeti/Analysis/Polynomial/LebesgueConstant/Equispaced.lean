/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Polynomial.LebesgueConstant.Basic
import Mathlib.Data.Nat.Choose.Central

/-!
# Lebesgue constants of equally spaced nodes

For `n ≥ 1`, the `n + 1` equally spaced points of `[-1, 1]` are
`TauCeti.equispacedNode n j = -1 + 2 * j / n` for `j ≤ n`. Under the affine rescaling
`t = n * (x + 1) / 2`, they map to `0, 1, ..., n` on `[0, n]`, leaving the Lebesgue function and
Lebesgue constant unchanged.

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

/-- Every `equispacedNode n j` with `1 ≤ n` and `j ≤ n` lies in `[-1, 1]`. -/
theorem equispacedNode_mem_Icc {n j : ℕ} (hn : 1 ≤ n) (hj : j ≤ n) :
    equispacedNode n j ∈ Icc (-1 : ℝ) 1 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [equispacedNode_def]
  refine ⟨?_, ?_⟩
  · have : (0 : ℝ) ≤ 2 * j / n := by positivity
    linarith
  have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr hj
  have : 2 * (j : ℝ) / n ≤ 2 := (div_le_iff₀ hn0).mpr (by linarith)
  linarith

/-- For `1 ≤ n`, the equally spaced points `equispacedNode n j`, `j ≤ n`, are distinct. -/
theorem equispacedNode_injOn {n : ℕ} (hn : 1 ≤ n) :
    Set.InjOn (equispacedNode n) (Finset.range (n + 1)) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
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

/-- For `1 ≤ n`, the Lebesgue constant of the `n + 1` equally spaced points on `[-1, 1]` equals the
Lebesgue constant of `{0, 1, ..., n}` on `[0, n]`. -/
theorem lebesgueConstant_equispacedNode_eq {n : ℕ} (hn : 1 ≤ n) :
    lebesgueConstant (-1) 1 (Finset.range (n + 1)) (equispacedNode n) =
      lebesgueConstant 0 n (Finset.range (n + 1)) Nat.cast := by
  have hc : (0 : ℝ) < 2 / n := div_pos zero_lt_two (Nat.cast_pos.mpr hn)
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h := lebesgueConstant_affine 0 n (Finset.range (n + 1)) Nat.cast hc (-1)
  rw [mul_zero, zero_add, div_mul_cancel₀ _ hn0, ← funext (equispacedNode_eq_affine n)] at h
  norm_num at h
  exact h

/-- `∏ k ∈ Finset.range m, (m - k : ℝ) = m!`. -/
private lemma prod_range_sub_eq_factorial (m : ℕ) :
    ∏ k ∈ Finset.range m, ((m : ℝ) - k) = (m.factorial : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_succ, Nat.cast_zero, sub_zero, Nat.factorial_succ, Nat.cast_mul]
    have hcongr : ∏ k ∈ Finset.range m, ((m : ℝ) + 1 - ((k : ℝ) + 1)) =
        ∏ k ∈ Finset.range m, ((m : ℝ) - k) :=
      Finset.prod_congr rfl fun k _ ↦ by ring
    rw [hcongr, ih, mul_comm]

/-- `∏ k ∈ Finset.Ioc j n, (k - j : ℝ) = (n - j)!`. -/
private lemma prod_Ioc_sub_eq_factorial (j n : ℕ) :
    ∏ k ∈ Finset.Ioc j n, ((k : ℝ) - j) = ((n - j).factorial : ℝ) := by
  have hbij : Finset.Ioc j n = (Finset.range (n - j)).image (fun i ↦ j + 1 + i) := by
    ext k
    simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨hjk, hkn⟩
      exact ⟨k - j - 1, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩
      omega
  rw [hbij, Finset.prod_image (fun _ _ _ _ h ↦ by omega)]
  simp only [Nat.cast_add, Nat.cast_one]
  have hcongr : ∏ i ∈ Finset.range (n - j), ((j : ℝ) + 1 + i - j) =
      ∏ i ∈ Finset.range (n - j), ((i : ℝ) + 1) :=
    Finset.prod_congr rfl fun i _ ↦ by ring
  rw [hcongr]
  clear hbij hcongr
  induction (n - j) with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_comm]

/-- For `j ≤ n`, `|(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval t|` equals
`(∏ k ∈ (Finset.range (n + 1)).erase j, |t - k|) / (j! * (n - j)!)`. -/
private lemma abs_eval_basis_natCast {n j : ℕ} (hj : j ≤ n) (t : ℝ) :
    |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval t| =
      (∏ k ∈ (Finset.range (n + 1)).erase j, |t - k|) /
        ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
  rw [Lagrange.basis, Polynomial.eval_prod, Finset.abs_prod]
  simp only [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub,
    Polynomial.eval_X, abs_mul, abs_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← div_eq_inv_mul]
  congr 1
  have hsplit : (Finset.range (n + 1)).erase j = Finset.range j ∪ Finset.Ioc j n := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.range j) (Finset.Ioc j n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
    omega
  rw [hsplit, Finset.prod_union hdisj]
  have h1 : ∏ k ∈ Finset.range j, |(j : ℝ) - k| = (j.factorial : ℝ) := by
    rw [← prod_range_sub_eq_factorial j]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' : (k : ℝ) ≤ j := Nat.cast_le.mpr (Finset.mem_range.mp hk).le
    exact abs_of_nonneg (sub_nonneg.mpr hk')
  have h2 : ∏ k ∈ Finset.Ioc j n, |(j : ℝ) - k| = ((n - j).factorial : ℝ) := by
    rw [← prod_Ioc_sub_eq_factorial j n]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk' : (j : ℝ) ≤ k := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).1.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk')]
  rw [h1, h2]

/-- `(2 * n)! = 2 ^ n * n! * ∏ i ∈ Finset.range n, (2 * i + 1)`. -/
private lemma two_mul_factorial_eq (n : ℕ) :
    ((2 * n).factorial : ℝ) =
      (2 : ℝ) ^ n * (n.factorial : ℝ) * ∏ i ∈ Finset.range n, ((2 * i + 1 : ℕ) : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ (2 * n + 1),
      Nat.factorial_succ (2 * n), Nat.factorial_succ n, Finset.prod_range_succ, Nat.cast_mul,
      Nat.cast_mul, Nat.cast_mul, ih]
    push_cast
    ring

/-- `∑ j ≤ n, 1 / (j! * (n - j)!) = 2 ^ n / n!`. -/
private lemma sum_inv_factorial_mul_factorial (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1),
        ((1 : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) =
      (2 : ℝ) ^ n / (n.factorial : ℝ) := by
  have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [eq_div_iff hn!, Finset.sum_mul]
  have hcongr : ∑ j ∈ Finset.range (n + 1),
      (1 : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) * (n.factorial : ℝ) =
      ∑ j ∈ Finset.range (n + 1), ((n.choose j : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.cast_choose (K := ℝ) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
    ring
  rw [hcongr, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

/-- **Exponential lower bound for the Lebesgue constants of equally spaced points.** For `n ≥ 1`
and the `n + 1` equally spaced points of `[-1, 1]`, `2 ^ n / (4 * n ^ 2) < Λ`. -/
theorem lt_lebesgueConstant_equispacedNode {n : ℕ} (hn : 1 ≤ n) :
    (2 : ℝ) ^ n / (4 * n ^ 2) <
      lebesgueConstant (-1) 1 (Finset.range (n + 1)) (equispacedNode n) := by
  rw [lebesgueConstant_equispacedNode_eq hn]
  have hmem : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) n :=
    ⟨by norm_num, by exact_mod_cast le_trans (by norm_num : (1 : ℝ) / 2 ≤ 1) (by exact_mod_cast hn)⟩
  -- Compute `∏ k ∈ Finset.range (n + 1), |(1 / 2 : ℝ) - k|`.
  have hprod : ∏ k ∈ Finset.range (n + 1), |(1 / 2 : ℝ) - k| =
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ)) := by
    rw [Finset.prod_range_succ']
    simp only [Nat.cast_zero, sub_zero, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      Nat.cast_add, Nat.cast_one]
    have hcongr : ∏ k ∈ Finset.range n, |(1 / 2 : ℝ) - ((k : ℝ) + 1)| =
        ∏ k ∈ Finset.range n, (((2 * k + 1 : ℕ) : ℝ) / 2) := by
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      rw [abs_sub_comm, abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      push_cast
      ring
    rw [hcongr, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      two_mul_factorial_eq n]
    have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp
    ring
  -- Lower bound each `|(Lagrange.basis ... j).eval (1 / 2)|` for `j ≤ n`.
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
          ((1 : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) ≤
        |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval (1 / 2)| := by
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_eval_basis_natCast hjle (1 / 2)]
    have hne : |(1 / 2 : ℝ) - j| ≠ 0 := abs_ne_zero.mpr <| fun h ↦ by
      have h2j : 2 * j = 1 := by exact_mod_cast (by linarith : (2 : ℝ) * j = 1)
      omega
    have hprod_erase : ∏ k ∈ (Finset.range (n + 1)).erase j, |(1 / 2 : ℝ) - k| =
        (∏ k ∈ Finset.range (n + 1), |(1 / 2 : ℝ) - k|) / |(1 / 2 : ℝ) - j| := by
      rw [← Finset.mul_prod_erase (Finset.range (n + 1)) (fun k ↦ |(1 / 2 : ℝ) - k|) hj,
        mul_div_cancel_left₀ _ hne]
    rw [hprod_erase, hprod]
    have hden_le : |(1 / 2 : ℝ) - j| ≤ (2 * n - 1 : ℝ) / 2 := by
      rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
        norm_num
        linarith
      · have hj1 : (1 : ℝ) ≤ j := Nat.one_le_cast.mpr hjpos
        have hjn : (j : ℝ) ≤ n := Nat.cast_le.mpr hjle
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
    have h2n1 : (0 : ℝ) < 2 * n - 1 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    have _ : (0 : ℝ) < (j.factorial : ℝ) * ((n - j).factorial : ℝ) := by positivity
    have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [div_div]
    calc ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
          ((1 : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ)))
        = ((2 * n).factorial : ℝ) /
            ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) * ((2 * n - 1 : ℝ) / 2) *
              ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
          rw [pow_succ]
          field_simp
      _ ≤ ((2 * n).factorial : ℝ) /
            ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ) * |(1 / 2 : ℝ) - j| *
              ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
          gcongr
      _ = ((2 * n).factorial : ℝ) /
            ((2 : ℝ) ^ (2 * n + 1) * (n.factorial : ℝ)) /
            (|(1 / 2 : ℝ) - j| * ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
          ring
  have hlower : (2 : ℝ) ^ n / (2 * n * (2 * n - 1)) ≤
      lebesgueFunction (Finset.range (n + 1)) Nat.cast (1 / 2) := by
    have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2n1 : (0 : ℝ) < 2 * n - 1 := by
      have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
      linarith
    have hcb : (4 : ℝ) ^ n ≤ 2 * (n : ℝ) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast Nat.four_pow_le_two_mul_self_mul_centralBinom n hn
    have hcb_eq : (Nat.centralBinom n : ℝ) * (n.factorial : ℝ) ^ 2 = ((2 * n).factorial : ℝ) := by
      rw [Nat.centralBinom_eq_two_mul_choose, Nat.cast_choose (K := ℝ) (by omega),
        show 2 * n - n = n by omega, ← sq]
      field_simp
    calc (2 : ℝ) ^ n / (2 * n * (2 * n - 1))
        ≤ ((Nat.centralBinom n : ℝ) / 4 ^ n) * ((2 : ℝ) ^ n / (2 * n - 1)) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          calc (2 : ℝ) ^ n / (2 * n * (2 * n - 1)) * ((4 : ℝ) ^ n * (2 * n - 1))
              = (2 : ℝ) ^ n * (4 : ℝ) ^ n / (2 * n) := by field_simp
            _ ≤ (2 : ℝ) ^ n * (2 * (n : ℝ) * (Nat.centralBinom n : ℝ)) / (2 * n) := by gcongr
            _ = (Nat.centralBinom n : ℝ) * (2 : ℝ) ^ n := by field_simp
      _ = ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
            ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
          rw [← hcb_eq, show (4 : ℝ) ^ n = (2 : ℝ) ^ (2 * n) by rw [pow_mul]; norm_num]
          field_simp
      _ = ∑ j ∈ Finset.range (n + 1),
            ((2 * n).factorial : ℝ) / ((2 : ℝ) ^ (2 * n) * (n.factorial : ℝ) * (2 * n - 1 : ℝ)) *
              ((1 : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
          rw [← Finset.mul_sum, sum_inv_factorial_mul_factorial n]
      _ ≤ ∑ j ∈ Finset.range (n + 1),
            |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval (1 / 2)| :=
          Finset.sum_le_sum hterm
      _ = lebesgueFunction (Finset.range (n + 1)) Nat.cast (1 / 2) :=
          (lebesgueFunction_def _ _ _).symm
  have hstrict : (2 : ℝ) ^ n / (4 * n ^ 2) < (2 : ℝ) ^ n / (2 * n * (2 * n - 1)) := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    refine div_lt_div_of_pos_left (by positivity) (by nlinarith) (by nlinarith)
  exact hstrict.trans_le (hlower.trans (lebesgueFunction_le_lebesgueConstant _ _ hmem))

/-- **Upper bound for the Lebesgue constants of equally spaced points.** For `n ≥ 1`, the
Lebesgue constant of the `n + 1` equally spaced points of `[-1, 1]` is at most `2 ^ n`. -/
theorem lebesgueConstant_equispacedNode_le {n : ℕ} (hn : 1 ≤ n) :
    lebesgueConstant (-1) 1 (Finset.range (n + 1)) (equispacedNode n) ≤ 2 ^ n := by
  rw [lebesgueConstant_equispacedNode_eq hn]
  refine lebesgueConstant_le (Nat.cast_nonneg n) _ _ fun t ht ↦ ?_
  let m : ℕ := min (Nat.floor t) (n - 1)
  have hm_le : m ≤ n - 1 := min_le_right _ _
  have hm_succ_le : m + 1 ≤ n := by omega
  have hm_le_t : (m : ℝ) ≤ t :=
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ht.1)
  have ht_le_msucc : t ≤ (m : ℝ) + 1 := by
    dsimp only [m]
    rcases le_total (Nat.floor t) (n - 1) with h | h
    · rw [min_eq_left h]
      exact (Nat.lt_floor_add_one t).le
    · rw [min_eq_right h]
      have hmn : ((n - 1 : ℕ) : ℝ) + 1 = n := by exact_mod_cast (by omega : n - 1 + 1 = n)
      rw [hmn]
      exact ht.2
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
      rw [abs_of_nonneg (by linarith)]
      linarith
    · have hk : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
  have hb_prod : ∏ k ∈ Finset.range (n + 1), b k =
      ((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ) := by
    have hsplit : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ioc m n := by
      ext k
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ioc]
      omega
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Ioc m n) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ioc] at hk1 hk2
      omega
    rw [hsplit, Finset.prod_union hdisj]
    have h1 : ∏ k ∈ Finset.range (m + 1), b k = ((m + 1).factorial : ℝ) := by
      rw [← prod_range_sub_eq_factorial (m + 1)]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [b, hk', ↓reduceIte, Nat.cast_add, Nat.cast_one]
    have h2 : ∏ k ∈ Finset.Ioc m n, b k = ((n - m).factorial : ℝ) := by
      rw [← prod_Ioc_sub_eq_factorial m n]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : ¬ k ≤ m := by
        have := (Finset.mem_Ioc.mp hk).1
        omega
      simp only [b, hk', ↓reduceIte]
    rw [h1, h2]
  have hterm (j : ℕ) (hj : j ∈ Finset.range (n + 1)) :
      |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval t| ≤
        ((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ) /
          ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) := by
    have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [abs_eval_basis_natCast hjle t]
    gcongr
    calc ∏ k ∈ (Finset.range (n + 1)).erase j, |t - k|
        ≤ ∏ k ∈ (Finset.range (n + 1)).erase j, b k :=
          Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun k _ ↦ habs_le_b k)
      _ ≤ b j * ∏ k ∈ (Finset.range (n + 1)).erase j, b k :=
          le_mul_of_one_le_left (Finset.prod_nonneg fun k _ ↦ (zero_le_one.trans (hb_ge_one k)))
            (hb_ge_one j)
      _ = ∏ k ∈ Finset.range (n + 1), b k := Finset.mul_prod_erase _ _ hj
      _ = ((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ) := hb_prod
  have hchoose_le : (m + 1 : ℝ) / (n.choose m : ℝ) ≤ 1 := by
    have h1 : m + 1 ≤ n.choose m := by
      calc m + 1 = (m + 1).choose m := (Nat.choose_succ_self_right m).symm
        _ ≤ n.choose m := Nat.choose_le_choose m hm_succ_le
    have hpos : (0 : ℝ) < n.choose m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    exact (div_le_one hpos).mpr (by exact_mod_cast h1)
  have hn! : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchoose_m : (n.factorial : ℝ) / ((m.factorial : ℝ) * ((n - m).factorial : ℝ)) =
      (n.choose m : ℝ) := (Nat.cast_choose (K := ℝ) (by omega)).symm
  calc lebesgueFunction (Finset.range (n + 1)) Nat.cast t
      = ∑ j ∈ Finset.range (n + 1), |(Lagrange.basis (Finset.range (n + 1)) Nat.cast j).eval t| :=
        lebesgueFunction_def _ _ _
    _ ≤ ∑ j ∈ Finset.range (n + 1),
          ((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ) /
            ((j.factorial : ℝ) * ((n - j).factorial : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ)) *
          ∑ j ∈ Finset.range (n + 1),
            ((1 : ℝ) / ((j.factorial : ℝ) * ((n - j).factorial : ℝ))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = (((m + 1).factorial : ℝ) * ((n - m).factorial : ℝ)) *
          ((2 : ℝ) ^ n / (n.factorial : ℝ)) := by
        rw [sum_inv_factorial_mul_factorial n]
    _ = (2 : ℝ) ^ n * ((m + 1 : ℝ) / (n.choose m : ℝ)) := by
        rw [← hchoose_m, Nat.factorial_succ, Nat.cast_mul]
        have hm! : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        have hnm! : ((n - m).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - m))
        field_simp
        push_cast
        ring
    _ ≤ (2 : ℝ) ^ n * 1 := by gcongr
    _ = (2 : ℝ) ^ n := mul_one _

end TauCeti
