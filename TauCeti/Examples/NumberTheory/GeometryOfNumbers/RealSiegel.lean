/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.GeometryOfNumbers.RealSiegel.Overlap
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
* The hypotheses in the finiteness of overlaps
  (`TauCeti.RealSiegel.finite_setOf_smul_standardDomain_inter_nonempty`) cannot be dropped: neither
  `0 < t`, nor the bound on the denominator of `γ`, nor the one for `γ⁻¹`.
-/

public section

open Matrix TauCeti.RealSiegel
open scoped Pointwise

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

/-- **The bound `t > 0` is needed for the Siegel property.** The Siegel domain `Σ₂(1 / 2, 0)` meets
infinitely many of its translates by `GL₂(ℤ)`: the matrices `(0, -1; 1, N)` take `i` to points
`x + iy` with `|x| ≤ 1 / 2`, and `y` tends to zero. -/
theorem infinite_setOf_int_smul_standardDomain_zero_inter_nonempty :
    {γ : GL (Fin 2) ℤ | (GeneralLinearGroup.map (Int.castRingHom ℝ) γ • standardDomain 2 (1 / 2) 0 ∩
      standardDomain 2 (1 / 2) 0).Nonempty}.Infinite := by
  let γ (N : ℕ) : GL (Fin 2) ℤ := GeneralLinearGroup.mk'' !![0, -1; 1, (N : ℤ)] (by simp)
  have hγ : Function.Injective γ := fun M N h ↦ by
    simpa [γ] using (GeneralLinearGroup.ext_iff _ _).1 h 1 1
  refine Set.infinite_of_injective_forall_mem hγ fun N ↦ ?_
  refine ⟨GeneralLinearGroup.map (Int.castRingHom ℝ) (γ N),
    Set.mem_smul_set.2 ⟨1, one_mem_standardDomain (by norm_num) zero_le_one, mul_one _⟩, ?_⟩
  have hr : 0 < √((N : ℝ) ^ 2 + 1) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √((N : ℝ) ^ 2 + 1) ^ 2 = N ^ 2 + 1 := Real.sq_sqrt (by positivity)
  set r := √((N : ℝ) ^ 2 + 1)
  refine mem_standardDomain_iff.2 ⟨!![1, -N / (N ^ 2 + 1); 0, 1], ![r⁻¹, r],
    !![N / r, -1 / r; 1 / r, N / r], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [isUpperUnitriangular_iff, Fin.forall_fin_two]
  · simp [Fin.forall_fin_two, hr]
  · rw [mem_orthogonalGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;>
      linarith
  · have : |(-N : ℝ) / (N ^ 2 + 1)| ≤ 2⁻¹ := by
      rw [abs_div, abs_neg, Nat.abs_cast, abs_of_pos (by positivity), div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ((N : ℝ) - 1)]
    simpa [Fin.forall_fin_two] using this
  · have ha (i : Fin 2) : 0 ≤ ![r⁻¹, r] i := by fin_cases i <;> simp [hr.le]
    exact fun i j _ ↦ div_nonneg (ha i) (ha j)
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [γ, Matrix.mul_apply, Fin.sum_univ_two, vecMul_diagonal, ← hr2] <;>
        field_simp <;> linarith

/-- **A bound on the denominator of `γ⁻¹` is needed for the finiteness of overlaps.** Every scalar
`γ` in `GL₁(ℚ)` maps the Siegel domain to itself, and infinitely many of them are integral. -/
theorem infinite_setOf_den_le_one_and_smul_standardDomain_inter_nonempty (u t : ℝ) :
    {γ : GL (Fin 1) ℚ | (γ : Matrix (Fin 1) (Fin 1) ℚ).den ≤ 1 ∧
      (GeneralLinearGroup.map (Rat.castHom ℝ) γ • standardDomain 1 u t ∩
        standardDomain 1 u t).Nonempty}.Infinite := by
  let γ (N : ℕ) : GL (Fin 1) ℚ :=
    GeneralLinearGroup.scalar (Fin 1) (Units.mk0 ((N : ℚ) + 1) N.cast_add_one_ne_zero)
  have hγ : Function.Injective γ := fun M N h ↦ by
    simpa [γ] using (GeneralLinearGroup.ext_iff _ _).1 h 0 0
  refine Set.infinite_of_injective_forall_mem hγ fun N ↦ ⟨?_, by simp [standardDomain_eq_univ]⟩
  have h : (γ N : Matrix (Fin 1) (Fin 1) ℚ) = ((N + 1 : ℕ) : Matrix (Fin 1) (Fin 1) ℚ) := by
    ext i j
    simp [γ, Subsingleton.elim i 0, Subsingleton.elim j 0, ← diagonal_natCast]
  rw [h, den_natCast]

/-- **A bound on the denominator of `γ` is needed for the finiteness of overlaps**, by the inverses
of the integral scalars. -/
theorem infinite_setOf_den_inv_le_one_and_smul_standardDomain_inter_nonempty (u t : ℝ) :
    {γ : GL (Fin 1) ℚ | ((γ⁻¹ : GL (Fin 1) ℚ) : Matrix (Fin 1) (Fin 1) ℚ).den ≤ 1 ∧
      (GeneralLinearGroup.map (Rat.castHom ℝ) γ • standardDomain 1 u t ∩
        standardDomain 1 u t).Nonempty}.Infinite := by
  refine ((infinite_setOf_den_le_one_and_smul_standardDomain_inter_nonempty u t).image
    inv_injective.injOn).mono ?_
  rintro _ ⟨γ, ⟨hγ, -⟩, rfl⟩
  exact ⟨by rwa [inv_inv], by simp [standardDomain_eq_univ]⟩

end TauCeti.RealSiegelExample
