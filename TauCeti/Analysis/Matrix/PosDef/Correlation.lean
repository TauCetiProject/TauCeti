/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.LinearCombination

/-!
# Correlations of a positive definite matrix and of its inverse

For a positive definite real matrix `Q` and indices `a, b`, the correlation coefficient of `Q` at
`(a, b)` is `Q_{ab} / √(Q_{aa} Q_{bb})`. On an index type covered by two distinct indices, the
correlation coefficient of `Q⁻¹` is the negative of that of `Q`.

## Main results

* `Matrix.PosDef.inv_apply_div_sqrt_eq_neg_apply_div_sqrt`: for a positive definite real matrix
  on an index type covered by `a ≠ b`,
  `Q⁻¹_{ab} / √(Q⁻¹_{aa} Q⁻¹_{bb}) = -Q_{ab} / √(Q_{aa} Q_{bb})`.

The proof follows the matrix step of `condCorr_gaussianLaw_coord` in
`MSSS/Lattice/GaussianMarkov.lean` of B. Braams, `lean-MSSS`
<https://github.com/bjbraams/lean-MSSS>, computing the inverse without a reindexing by `Fin 2`.
-/

public section

namespace Matrix.PosDef

/-- **The correlations of a positive definite matrix and of its inverse, in dimension two.** Let
`Q` be a positive definite real matrix on an index type covered by two distinct indices `a` and
`b`. Then `Q⁻¹_{ab} / √(Q⁻¹_{aa} Q⁻¹_{bb}) = -Q_{ab} / √(Q_{aa} Q_{bb})`: inverting a `2 × 2`
positive definite matrix changes the sign of its correlation coefficient. -/
theorem inv_apply_div_sqrt_eq_neg_apply_div_sqrt {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Matrix n n ℝ} (hQ : Q.PosDef) {a b : n} (hab : a ≠ b) (hn : ∀ k, k = a ∨ k = b) :
    Q⁻¹ a b / √(Q⁻¹ a a * Q⁻¹ b b) = -Q a b / √(Q a a * Q b b) := by
  have hentry : ∀ i j, Q i a * Q⁻¹ a j + Q i b * Q⁻¹ b j = (1 : Matrix n n ℝ) i j := by
    intro i j
    rw [← mul_nonsing_inv Q ((isUnit_iff_isUnit_det Q).mp hQ.isUnit), Matrix.mul_apply,
      Finset.sum_eq_add a b hab (fun k _ hk ↦ ((hn k).elim hk.1 hk.2).elim) (by simp) (by simp)]
  have h1 := hentry a a
  have h2 := hentry a b
  have h4 := hentry b b
  rw [one_apply_eq] at h1 h4
  rw [one_apply_ne hab] at h2
  have hQs : Q b a = Q a b := by simpa using hQ.isHermitian.apply a b
  have hSs : Q⁻¹ b a = Q⁻¹ a b := by simpa using hQ.inv.isHermitian.apply a b
  have ha : 0 < Q a a := hQ.diag_pos
  set c := Q⁻¹ b b / Q a a with hc_def
  have hc : 0 < c := div_pos hQ.inv.diag_pos ha
  have hbb : Q⁻¹ b b = c * Q a a := by rw [hc_def, div_mul_cancel₀ _ ha.ne']
  have hSab : Q⁻¹ a b = -Q a b * c := by
    rw [hbb] at h2
    exact mul_left_cancel₀ ha.ne' (by linear_combination h2)
  have hSaa : Q⁻¹ a a = Q b b * c := by
    rw [hSs, hSab] at h1
    rw [hQs, hSab, hbb] at h4
    exact mul_left_cancel₀ ha.ne' (by linear_combination h1 - h4)
  rw [hSab, hSaa, hbb, show Q b b * c * (c * Q a a) = c ^ 2 * (Q a a * Q b b) by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, mul_comm c, mul_div_mul_right _ _ hc.ne']

end Matrix.PosDef
