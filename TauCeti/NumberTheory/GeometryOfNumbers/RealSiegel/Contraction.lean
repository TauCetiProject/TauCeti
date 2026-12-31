/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
import TauCeti.Algebra.Order.Ring.MulGrowth
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic

/-!
# Conjugation contracts a unipotent radical on a Siegel domain

Let `x = v a k` be the Iwasawa decomposition of a matrix in the Siegel domain `Σₙ(u, t)` of
`GLₙ(ℝ)`, with `v` upper unitriangular, `a` diagonal and `k` orthogonal, and suppose that
`det x = ±1`. If `x` is large, then some quotient `a i / a j` of consecutive entries of `a` is
large. Let `N` be the unipotent radical of the standard maximal parabolic subgroup whose second
block starts at `j`. Conjugation by `x⁻¹` multiplies the elements of the Lie algebra of `N` by
`a j / a i`, up to a bounded factor. This file proves this with `a j / a i` at most a multiple of
the power `-1 / n` of `1 + ‖x‖ + ‖x⁻¹‖`. It is the input from reduction theory for the rapid decay
of cusp forms.

## Main results

* `TauCeti.RealSiegel.exists_isCompact_forall_conj_eq_smul`: the contraction, on matrices with
  bounded entries.

## References

* A. Borel, *Introduction aux groupes arithmétiques*, Hermann (1969), §1.
-/

public section

open Matrix Set
open scoped Matrix.Norms.L2Operator Pointwise

namespace TauCeti

namespace RealSiegel

variable {n : ℕ} {t : ℝ}

/-- On the Siegel domain `Σₙ(u, t)` every matrix is `x = a w` with `w` in a fixed compact set and
`a` diagonal with positive entries, of product `|det x|`, such that `a j / a i` is bounded for
`i ≤ j`. -/
private theorem exists_isCompact_diagonal_mul (n : ℕ) (u : ℝ) (ht : 0 < t) :
    ∃ (W : Set (GL (Fin n) ℝ)) (M : ℝ), IsCompact W ∧ ∀ x ∈ standardDomain n u t,
      ∃ (a : Fin n → ℝˣ), ∃ w ∈ W, x = GeneralLinearGroup.diagonal a * w ∧
        |(x : Matrix (Fin n) (Fin n) ℝ).det| = ∏ i, (a i : ℝ) ∧ (∀ i, 0 < (a i : ℝ)) ∧
          ∀ i j, i ≤ j → (a j : ℝ) / a i ≤ M := by
  obtain ⟨S, hS, h⟩ := exists_isCompact_iwasawa_factors n u ht 1
  refine ⟨S * S, max t⁻¹ 1 ^ n, hS.mul hS, fun x hx ↦ ?_⟩
  obtain ⟨v, k, a, rfl, hv, ha, hk, hkS, hS'⟩ := h x hx
  have hval : ((v * GeneralLinearGroup.diagonal a * k : GL (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = v * diagonal (fun i ↦ (a i : ℝ)) * k := by
    simp [GeneralLinearGroup.coe_diagonal_apply]
  have hat := ((mem_standardDomain_iff_of_eq hv ha hk hval).1 hx).2
  refine ⟨a, _, mul_mem_mul (hS' 1 le_rfl) hkS, by group, ?_, ha, fun i j hij ↦ ?_⟩
  · have hdet : |(k : Matrix (Fin n) (Fin n) ℝ).det| = 1 :=
      CStarRing.norm_of_mem_unitary (det_of_mem_unitary hk)
    rw [hval, det_mul, det_mul, abs_mul, hdet, hv.det_eq_one, det_diagonal, one_mul, mul_one,
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ (ha i).le)]
  · rw [div_eq_inv_mul]
    exact inv_mul_le_max_inv_pow_of_forall_covBy ht hat hij

/-- Positive numbers with product `1` are not all greater than `1`, and not all less than `1`. -/
private theorem exists_le_one_and_exists_one_le [Nonempty (Fin n)] {a : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hprod : ∏ i, a i = 1) : (∃ i, a i ≤ 1) ∧ ∃ i, 1 ≤ a i := by
  have h : ∑ i, Real.log (a i) = ∑ _i : Fin n, 0 := by
    rw [← Real.log_prod fun i _ ↦ (ha i).ne', hprod, Real.log_one, Finset.sum_const_zero]
  obtain ⟨i, -, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h.le
  obtain ⟨j, -, hj⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h.ge
  exact ⟨⟨i, (Real.log_nonpos_iff (ha i).le).1 hi⟩, j, (Real.log_nonneg_iff (ha j)).1 hj⟩

/-- Positive numbers `a i` with product `1` and with `a j / a i ≤ M` for `i ≤ j` are bounded above
and below in terms of the largest quotient `a i / a j` of consecutive ones. -/
private theorem exists_covBy_forall_le [Nontrivial (Fin n)] {a : Fin n → ℝ} {M : ℝ}
    (ha : ∀ i, 0 < a i) (hprod : ∏ i, a i = 1) (hM : ∀ i j, i ≤ j → a j / a i ≤ M) :
    ∃ i j, i ⋖ j ∧ ∀ l, a l ≤ M * (M * (a i / a j)) ^ n ∧ (a l)⁻¹ ≤ M * (M * (a i / a j)) ^ n := by
  obtain ⟨x, y, hxy⟩ := exists_pair_lt (Fin n)
  obtain ⟨z, hxz, -⟩ := exists_covBy_le_of_lt hxy
  have : Nonempty {p : Fin n × Fin n // p.1 ⋖ p.2} := ⟨⟨(x, z), hxz⟩⟩
  obtain ⟨⟨⟨i, j⟩, hij⟩, hmax⟩ :=
    Finite.exists_max fun p : {p : Fin n × Fin n // p.1 ⋖ p.2} ↦ a p.val.1 / a p.val.2
  have hM1 : 1 ≤ M := (div_self (ha x).ne').ge.trans (hM x x le_rfl)
  set Q := M * (a i / a j) with hQ
  have hQ1 : 1 ≤ Q := by
    have h := hM i j hij.le
    rw [div_le_iff₀ (ha i)] at h
    rwa [hQ, ← mul_div_assoc, one_le_div (ha j)]
  have key (l m : Fin n) : a l / a m ≤ M * Q ^ n := by
    rcases le_total l m with h | h
    · have h1 := inv_mul_le_max_inv_pow_of_forall_covBy (t := Q⁻¹) (a := fun i ↦ (a i)⁻¹)
        (by positivity) (fun i' j' hij' ↦ ?_) h
      · rw [inv_inv, inv_inv, max_eq_left hQ1, ← div_eq_mul_inv] at h1
        exact h1.trans (le_mul_of_one_le_left (by positivity) hM1)
      · rw [inv_div_inv, inv_le_comm₀ (by positivity) (div_pos (ha _) (ha _)), inv_div]
        exact (hmax ⟨(i', j'), hij'⟩).trans
          (le_mul_of_one_le_left (div_pos (ha i) (ha j)).le hM1)
    · exact (hM m l h).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hQ1))
  obtain ⟨⟨m₁, h₁⟩, m₂, h₂⟩ := exists_le_one_and_exists_one_le ha hprod
  refine ⟨i, j, hij, fun l ↦ ⟨?_, ?_⟩⟩
  · exact (le_div_self (ha l).le (ha m₁) h₁).trans (key l m₁)
  · refine le_trans ?_ (key m₂ l)
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right h₂ (ha l).le

/-- The norms of `a w` and its inverse, for a diagonal matrix `a` with bounded entries. -/
private theorem one_add_norm_add_norm_inv_le {a : Fin n → ℝˣ} {w : GL (Fin n) ℝ} {A c₁ c₂ : ℝ}
    (hA : 0 ≤ A) (hc₂ : 0 ≤ c₂) (ha : ∀ i, 0 < (a i : ℝ))
    (hle : ∀ l, (a l : ℝ) ≤ A ∧ (a l : ℝ)⁻¹ ≤ A)
    (h₁ : ‖(w : Matrix (Fin n) (Fin n) ℝ)‖ ≤ c₁) (h₂ : ‖(↑w⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ ≤ c₂) :
    1 + ‖(↑(GeneralLinearGroup.diagonal a * w) : Matrix (Fin n) (Fin n) ℝ)‖ +
      ‖(↑(GeneralLinearGroup.diagonal a * w)⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖ ≤
        1 + A * c₁ + A * c₂ := by
  gcongr
  · rw [Units.val_mul, GeneralLinearGroup.coe_diagonal_apply]
    refine (norm_mul_le _ _).trans (mul_le_mul ?_ h₁ (norm_nonneg _) hA)
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hA]
    exact fun l ↦ by simpa [abs_of_pos (ha l)] using (hle l).1
  · rw [_root_.mul_inv_rev, Units.val_mul,
      coe_inv_of_coe_eq_diagonal (GeneralLinearGroup.coe_diagonal_apply a), mul_comm A]
    refine (norm_mul_le _ _).trans (mul_le_mul h₂ ?_ (norm_nonneg _) hc₂)
    rw [l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg hA]
    exact fun l ↦ by simpa [abs_of_pos (ha l)] using (hle l).2

/-- Conjugation by a diagonal matrix `a` with `a m / a l ≤ M` for `l ≤ m` scales the block of the
rows before `j` and the columns from `j` on by `a j / a i`, up to a bounded factor. -/
private theorem exists_inv_diagonal_mul_mul_diagonal_eq {a : Fin n → ℝˣ} {M L : ℝ}
    (ha : ∀ i, 0 < (a i : ℝ)) (hM : ∀ i j, i ≤ j → (a j : ℝ) / a i ≤ M) {i j : Fin n}
    (hij : i ⋖ j) {Z : Matrix (Fin n) (Fin n) ℝ} (hZ : ∀ l m, |Z l m| ≤ L)
    (hZ0 : ∀ l m, ¬(l < j ∧ j ≤ m) → Z l m = 0) :
    ∃ Y : Matrix (Fin n) (Fin n) ℝ, (∀ l m, |Y l m| ≤ L * M ^ 2) ∧
      diagonal (fun l ↦ (a l : ℝ))⁻¹ * Z * (diagonal fun l ↦ (a l : ℝ)) =
        ((a j : ℝ) / a i) • Y := by
  refine ⟨.of fun l m ↦ Z l m * ((a m / a l) / (a j / a i)), fun l m ↦ ?_, ?_⟩
  · rw [of_apply, abs_mul]
    have hL := (abs_nonneg _).trans (hZ l m)
    by_cases hlm : l < j ∧ j ≤ m
    · have h1 : (a m / a l : ℝ) / (a j / a i) = (a m / a j) * (a i / a l) := by field_simp
      have h2 := div_pos (ha m) (ha j)
      have h3 := div_pos (ha i) (ha l)
      rw [h1, abs_of_pos (mul_pos h2 h3), sq]
      exact mul_le_mul (hZ l m) (mul_le_mul (hM j m hlm.2) (hM l i (hij.le_of_lt hlm.1)) h3.le
        (h2.le.trans (hM j m hlm.2))) (mul_pos h2 h3).le hL
    · rw [hZ0 l m hlm, abs_zero, zero_mul]
      exact mul_nonneg hL (sq_nonneg M)
  · ext l m
    rw [mul_diagonal, diagonal_mul, Matrix.smul_apply, of_apply, smul_eq_mul, Pi.inv_apply]
    have := (ha l).ne'
    have := (ha i).ne'
    have := (ha j).ne'
    field_simp

/-- **Contraction on a Siegel domain of `GLₙ(ℝ)`.** Let `n ≥ 2` and `t > 0`. There are a compact set
`B` of matrices and a constant `c` such that the following holds for every `x` in the Siegel domain
`Σₙ(u, t)` with determinant `±1`. There are consecutive indices `i < j` and a number `r > 0`,
depending on `x`, with `(1 + ‖x‖ + ‖x⁻¹‖) * r ^ n ≤ c`, such that `x⁻¹ Z x` lies in `r • B` for all
matrices `Z` with entries bounded by `L` that vanish outside the block of the rows before `j` and
the columns from `j` on. -/
theorem exists_isCompact_forall_conj_eq_smul [Nontrivial (Fin n)] (u : ℝ) (ht : 0 < t) (L : ℝ) :
    ∃ (B : Set (Matrix (Fin n) (Fin n) ℝ)) (c : ℝ), IsCompact B ∧
      ∀ x ∈ standardDomain n u t, |(x : Matrix (Fin n) (Fin n) ℝ).det| = 1 →
        ∃ i j, i ⋖ j ∧ ∃ r : ℝ, 0 < r ∧
          (1 + ‖(x : Matrix (Fin n) (Fin n) ℝ)‖ + ‖(↑x⁻¹ : Matrix (Fin n) (Fin n) ℝ)‖) * r ^ n ≤ c ∧
          ∀ Z : Matrix (Fin n) (Fin n) ℝ, (∀ l m, |Z l m| ≤ L) →
            (∀ l m, ¬(l < j ∧ j ≤ m) → Z l m = 0) →
              ∃ Y ∈ B, (↑x⁻¹ : Matrix (Fin n) (Fin n) ℝ) * Z * x = r • Y := by
  obtain ⟨W, M, hW, h⟩ := exists_isCompact_diagonal_mul n u ht
  have hB₀ : IsCompact ((Icc (-(L * M ^ 2)) (L * M ^ 2)).matrix :
      Set (Matrix (Fin n) (Fin n) ℝ)) := isCompact_Icc.matrix
  obtain ⟨c₁, hc₁⟩ := hW.exists_bound_of_continuousOn Units.continuous_val.continuousOn
  obtain ⟨c₂, hc₂⟩ := hW.exists_bound_of_continuousOn
    (f := fun w : GL (Fin n) ℝ ↦ (↑w⁻¹ : Matrix (Fin n) (Fin n) ℝ))
    (Units.continuous_val.comp continuous_inv).continuousOn
  have hcont : Continuous fun p : GL (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (↑p.1⁻¹ : Matrix (Fin n) (Fin n) ℝ) * p.2 * p.1 := by fun_prop
  refine ⟨_, M ^ n * (1 + M * c₁ + M * max c₂ 0), (hW.prod hB₀).image hcont, ?_⟩
  intro x hx hdet
  obtain ⟨a, w, hw, rfl, hprod, ha, hM⟩ := h x hx
  obtain ⟨i, j, hij, hle⟩ := exists_covBy_forall_le ha (hprod.symm.trans hdet) hM
  -- the quotient `a i / a j` is the largest one of consecutive entries
  refine ⟨i, j, hij, a j / a i, div_pos (ha j) (ha i), ?_, fun Z hZ hZ0 ↦ ?_⟩
  · set A := M * (M * (a i / a j : ℝ)) ^ n with hA
    have hr : 0 < (a j : ℝ) / a i := div_pos (ha j) (ha i)
    have hAr : A * ((a j : ℝ) / a i) ^ n = M ^ n * M := by
      have := (ha i).ne'
      have := (ha j).ne'
      rw [hA, mul_pow, div_pow, div_pow]
      field_simp
    calc _ ≤ (1 + A * c₁ + A * max c₂ 0) * ((a j : ℝ) / a i) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact one_add_norm_add_norm_inv_le ((ha i).le.trans (hle i).1) (le_max_right _ _) ha hle
            (hc₁ w hw) ((hc₂ w hw).trans (le_max_left _ _))
      _ = ((a j : ℝ) / a i) ^ n + (A * ((a j : ℝ) / a i) ^ n) * (c₁ + max c₂ 0) := by ring
      _ ≤ M ^ n + (A * ((a j : ℝ) / a i) ^ n) * (c₁ + max c₂ 0) := by
          gcongr
          exact hM i j hij.le
      _ = _ := by
          rw [hAr]
          ring
  · obtain ⟨Y, hY, hYZ⟩ := exists_inv_diagonal_mul_mul_diagonal_eq ha hM hij hZ hZ0
    refine ⟨_, ⟨(w, Y), ⟨hw, mem_matrix.2 fun l m ↦ abs_le.1 (hY l m)⟩, rfl⟩, ?_⟩
    rw [_root_.mul_inv_rev, Units.val_mul, Units.val_mul,
      coe_inv_of_coe_eq_diagonal (GeneralLinearGroup.coe_diagonal_apply a),
      GeneralLinearGroup.coe_diagonal_apply, ← smul_mul_assoc, ← mul_smul_comm, ← hYZ]
    simp only [Matrix.mul_assoc]

end RealSiegel

end TauCeti
