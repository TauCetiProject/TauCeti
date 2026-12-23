/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.LatticeFieldTheory.Gaussian

/-!
# Gaussian lattice fields on one and two sites

With the Gaussian single-site measure `γ_b`, `b < 0`:

* on one site the lattice field has variance `1 / (2 |b|)`, the variance of `γ_b`;
* on two sites with coupling `J` it is stable exactly when `|J| < 2 |b|`, for either sign of `J`,
  and then `⟨φ₀ φ₁⟩ = J / (4 b² - J²)` and `⟨φ₀²⟩ = 2 |b| / (4 b² - J²)`.

A coupling `J ≤ -2 |b|` is unstable although `J < 2 |b|`, so stability restricts antiferromagnetic
couplings as well.
-/

public section

noncomputable section

open MeasureTheory Matrix TauCeti.LatticeFieldTheory
open scoped ENNReal

namespace TauCeti.Examples.GaussianLatticeField

variable {b : ℝ}

/-- On one site the Gaussian lattice field has the variance `1 / (2 |b|)` of `γ_b`. -/
theorem integral_mul_self_gibbsMeasure_fin_one (hb : b < 0) (J : Sym2 (Fin 1) → ℝ) :
    ∫ φ, φ 0 * φ 0 ∂gibbsMeasure J (phi4Measure 0 b) = 1 / (2 * |b|) := by
  rw [integral_mul_gibbsMeasure_phi4Measure_zero_left hb
    (posDef_smul_one_sub_weightMatrix_top fun x ↦ by
      simpa [Subsingleton.elim x 0] using hb.ne)]
  simp [Ring.inverse_eq_inv']

/-- The matrix `2 |b| I - J⁰` of two coupled sites. -/
private theorem smul_one_sub_weightMatrix_top_fin_two (b : ℝ) (J : Sym2 (Fin 2) → ℝ) :
    (2 * |b|) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (⊤ : SimpleGraph (Fin 2)).weightMatrix J =
      !![2 * |b|, -J s(0, 1); -J s(0, 1), 2 * |b|] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Sym2.eq_swap (a := (1 : Fin 2))]

/-- The determinant of the matrix of two coupled sites is `4 b² - J²`. -/
private theorem det_fin_two_coupled (b c : ℝ) :
    !![2 * |b|, -c; -c, 2 * |b|].det = 4 * b ^ 2 - c ^ 2 := by
  rw [det_fin_two_of]
  linear_combination 4 * sq_abs b

/-- The matrix of two sites is positive definite when `|J| < 2 |b|`. -/
private theorem posDef_fin_two {J : Sym2 (Fin 2) → ℝ} (h : |J s(0, 1)| < 2 * |b|) :
    ((2 * |b|) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (⊤ : SimpleGraph (Fin 2)).weightMatrix J).PosDef :=
  posDef_smul_one_sub_weightMatrix_top fun x ↦ by
    fin_cases x
    · simpa [Finset.sum_erase_eq_sub, Fin.sum_univ_two] using h
    · simpa [Finset.sum_erase_eq_sub, Fin.sum_univ_two, Sym2.eq_swap (a := (1 : Fin 2))] using h

/-- Two sites with the single-site measure `γ_b` form a stable system exactly when
`|J| < 2 |b|`. -/
theorem partitionFunction_fin_two_ne_top_iff (hb : b < 0) (J : Sym2 (Fin 2) → ℝ) :
    partitionFunction J (phi4Measure 0 b) ≠ ∞ ↔ |J s(0, 1)| < 2 * |b| := by
  rw [partitionFunction_phi4Measure_zero_left_ne_top_iff hb]
  refine ⟨fun h ↦ ?_, posDef_fin_two⟩
  have hdet := h.det_pos
  rw [smul_one_sub_weightMatrix_top_fin_two, det_fin_two_coupled] at hdet
  refine abs_lt_of_sq_lt_sq ?_ (by positivity)
  rw [mul_pow, sq_abs]
  linarith

/-- The inverse of the matrix of two coupled sites is `(4 b² - J²)⁻¹ !![2 |b|, J; J, 2 |b|]`. -/
private theorem inv_smul_one_sub_weightMatrix_top_fin_two (b : ℝ) (J : Sym2 (Fin 2) → ℝ) :
    ((2 * |b|) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (⊤ : SimpleGraph (Fin 2)).weightMatrix J)⁻¹ =
      (4 * b ^ 2 - J s(0, 1) ^ 2)⁻¹ • !![2 * |b|, J s(0, 1); J s(0, 1), 2 * |b|] := by
  rw [smul_one_sub_weightMatrix_top_fin_two, inv_def, det_fin_two_coupled, adjugate_fin_two_of,
    Ring.inverse_eq_inv']
  simp

/-- The two-point function between two sites with coupling `J` is `J / (4 b² - J²)`. -/
theorem integral_mul_gibbsMeasure_fin_two (hb : b < 0) {J : Sym2 (Fin 2) → ℝ}
    (hJ : |J s(0, 1)| < 2 * |b|) :
    ∫ φ, φ 0 * φ 1 ∂gibbsMeasure J (phi4Measure 0 b) =
      J s(0, 1) / (4 * b ^ 2 - J s(0, 1) ^ 2) := by
  simp [integral_mul_gibbsMeasure_phi4Measure_zero_left hb (posDef_fin_two hJ),
    inv_smul_one_sub_weightMatrix_top_fin_two, div_eq_inv_mul]

/-- The variance at one of two sites with coupling `J` is `2 |b| / (4 b² - J²)`. -/
theorem integral_mul_self_gibbsMeasure_fin_two (hb : b < 0) {J : Sym2 (Fin 2) → ℝ}
    (hJ : |J s(0, 1)| < 2 * |b|) :
    ∫ φ, φ 0 * φ 0 ∂gibbsMeasure J (phi4Measure 0 b) =
      2 * |b| / (4 * b ^ 2 - J s(0, 1) ^ 2) := by
  simp [integral_mul_gibbsMeasure_phi4Measure_zero_left hb (posDef_fin_two hJ),
    inv_smul_one_sub_weightMatrix_top_fin_two, div_eq_inv_mul]

end TauCeti.Examples.GaussianLatticeField
