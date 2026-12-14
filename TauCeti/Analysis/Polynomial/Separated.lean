/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.Linarith

/-!
# Interpolation on a real interval

A polynomial of degree at most `d` is controlled on the whole interval by
its values at `d + 1` separated points. We use the estimate for polynomial
paths with the maximum norm on the coordinates.
-/

public section

open Set
open scoped BigOperators

namespace Polynomial

variable {ι : Type*} {d : ℕ} {a b η M : ℝ} {s : Finset ℝ}

/-- A path with polynomial coordinates, each of degree at most `d`. -/
@[expose] def IsPolynomialPath (d : ℕ) (Q : ℝ → ι → ℝ) : Prop :=
  ∀ i, ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ t, p.eval t = Q t i

private theorem abs_eval_basis_le (hη : 0 < η)
    (hs : ∀ x ∈ s, x ∈ Icc a b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → η * (b - a) ≤ |x - y|)
    (hcard : s.card = d + 1) {x t : ℝ} (hx : x ∈ s) (ht : t ∈ Icc a b) :
    |(Lagrange.basis s id x).eval t| ≤ η⁻¹ ^ d := by
  classical
  rw [Lagrange.basis, eval_prod, Finset.abs_prod]
  have hcard' : (s.erase x).card = d := by rw [Finset.card_erase_of_mem hx, hcard]; simp
  apply le_trans _ (show (∏ _ ∈ s.erase x, η⁻¹) ≤ η⁻¹ ^ d from
    by rw [Finset.prod_const, hcard'])
  apply Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
  intro y hy
  obtain ⟨hyx, hys⟩ := Finset.mem_erase.mp hy
  have hd := hsep _ hx _ hys hyx.symm
  have hpos : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hyx.symm)
  have hy' := hs y hys
  have hty : |t - y| ≤ b - a :=
    abs_sub_le_iff.mpr ⟨sub_le_sub ht.2 hy'.1, sub_le_sub hy'.2 ht.1⟩
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C,
    id, id, abs_mul, abs_inv, inv_mul_le_iff₀ hpos, ← div_eq_mul_inv, le_div_iff₀ hη, mul_comm]
  exact (mul_le_mul_of_nonneg_left hty hη.le).trans hd

/-- A bound for the whole interval from `d + 1` values separated by a fraction
`η` of its length. -/
theorem abs_eval_le_of_separated {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hη : 0 < η)
    (hs : ∀ x ∈ s, x ∈ Icc a b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → η * (b - a) ≤ |x - y|)
    (hcard : s.card = d + 1) (h : ∀ x ∈ s, |p.eval x| ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    |p.eval t| ≤ (d + 1 : ℝ) * (M * η⁻¹ ^ d) := by
  classical
  have hd : p.degree < ↑s.card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast (show p.natDegree < s.card by omega))
  rw [Lagrange.eq_interpolate (s := s) (injOn_id _) hd, Lagrange.interpolate_apply, eval_finsetSum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _ ∈ s, M * η⁻¹ ^ d := by
      apply Finset.sum_le_sum
      intro x hx
      rw [eval_mul, eval_C, id, abs_mul]
      exact mul_le_mul (h x hx) (abs_eval_basis_le hη hs hsep hcard hx ht)
        (abs_nonneg _) ((abs_nonneg _).trans (h x hx))
    _ = _ := by rw [Finset.sum_const, hcard, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

/-- The scalar estimate applies to each coordinate of a polynomial path. -/
theorem IsPolynomialPath.norm_le_of_separated [Fintype ι] {Q : ℝ → ι → ℝ}
    (hQ : IsPolynomialPath d Q) (hη : 0 < η)
    (hs : ∀ x ∈ s, x ∈ Icc a b)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → η * (b - a) ≤ |x - y|)
    (hcard : s.card = d + 1) (h : ∀ x ∈ s, ‖Q x‖ ≤ M) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖Q t‖ ≤ (d + 1 : ℝ) * (M * η⁻¹ ^ d) := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
  have hM := (norm_nonneg _).trans (h x hx)
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  obtain ⟨p, hp, he⟩ := hQ i
  rw [← he, Real.norm_eq_abs]
  apply abs_eval_le_of_separated hp hη hs hsep hcard _ ht
  intro x hx
  rw [he]
  exact (norm_le_pi_norm (Q x) i).trans (h x hx)

end Polynomial
