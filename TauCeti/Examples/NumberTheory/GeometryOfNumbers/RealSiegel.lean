/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Domain
public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Reduced

/-!
# Reduced forms and Siegel domains in small rank

Checks of the conventions in `TauCeti.RealSiegel.IsReduced` and
`TauCeti.RealSiegel.standardDomain`.

* The order of the variables matters: `diag(1, 4)` is `2`-reduced and `diag(4, 1)` is not.
* In one variable, a form is `C`-reduced for `1 < C` exactly when it is positive. In particular the
  zero form and the form `-1` are not `2`-reduced, so scalar invariance needs a positive scalar.
* The matrix `(√y, x / √y; 0, 1 / √y)`, which takes `i` to `x + iy` in the upper half plane, lies in
  `Σ₂(u, t)` exactly when `|x| ≤ u` and `t ≤ y`.
-/

public section

open Matrix TauCeti.RealSiegel

namespace TauCeti.RealSiegelExample

/-- The form `x² + 4y²` is `2`-reduced. -/
theorem isReduced_diagonal_one_four : IsReduced 2 (diagonal ![(1 : ℝ), 4]) := by
  rw [isReduced_diagonal_iff (by simp [Fin.forall_fin_two])]
  norm_num [Fin.forall_fin_two]

/-- The form `4x² + y²` is not `2`-reduced: its variables are in the wrong order. -/
theorem not_isReduced_diagonal_four_one : ¬ IsReduced 2 (diagonal ![(4 : ℝ), 1]) := by
  rw [isReduced_diagonal_iff (by simp [Fin.forall_fin_two])]
  norm_num [Fin.forall_fin_two]

/-- A form in one variable is `C`-reduced for `1 < C` exactly when it is positive. -/
theorem isReduced_fin_one_iff {C : ℝ} (hC : 1 < C) (b : Matrix (Fin 1) (Fin 1) ℝ) :
    IsReduced C b ↔ 0 < b 0 0 := by
  refine ⟨fun h ↦ h.diag_pos (by linarith) 0, fun hb ↦ ?_⟩
  have hlt : b 0 0 < C * b 0 0 := lt_mul_of_one_lt_left hb hC
  simp [RealSiegel.isReduced_iff, Fin.forall_fin_one, abs_of_pos hb, hlt]

/-- The matrix taking `i` to `x + iy` lies in `Σ₂(u, t)` exactly when `|x| ≤ u` and `t ≤ y`. Here
`0 < y`, because the matrix is invertible. -/
theorem mem_standardDomain_two_iff {u t x y : ℝ} {g : GL (Fin 2) ℝ}
    (hg : (g : Matrix (Fin 2) (Fin 2) ℝ) = !![√y, x / √y; 0, 1 / √y]) :
    g ∈ standardDomain 2 u t ↔ |x| ≤ u ∧ t ≤ y := by
  have hy : 0 < y := by
    by_contra! hy
    have hdet := (isUnit_iff_isUnit_det _).1 g.isUnit
    simp [hg, Real.sqrt_eq_zero_of_nonpos hy] at hdet
  have hv : (!![1, x; 0, 1] : Matrix (Fin 2) (Fin 2) ℝ).IsUpperUnitriangular := by
    simp [isUpperUnitriangular_iff, Fin.forall_fin_two]
  have ha : ∀ i, 0 < ![√y, 1 / √y] i := by simp [Fin.forall_fin_two, hy]
  rw [mem_standardDomain_iff_of_eq hv ha (one_mem _)
    (by rw [hg]; ext i j; fin_cases i <;> fin_cases j <;> simp [vecMul_diagonal, div_eq_mul_inv])]
  simp [Fin.forall_fin_two, Fin.covBy_iff, Nat.covBy_iff_add_one_eq, Real.mul_self_sqrt hy.le]

end TauCeti.RealSiegelExample
