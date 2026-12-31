/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Khintchine.Matrix.Gauge

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Analysis.InnerProductSpace.SchurHorn

/-!
# Square-function bounds for Rademacher sums of matrices

For a finite family `a : ι → CStarMatrix m m ℂ` and `0 < p`, this file compares the Rademacher
`Lᵖ` sum gauge `randomSumGauge p a = (𝔼 ‖∑ₖ εₖ aₖ‖ₚᵖ)^(1/p)` with the Schatten `p`-gauges of the
column and row square functions `(∑ₖ aₖ⋆ aₖ)^(1/2)` and `(∑ₖ aₖ aₖ⋆)^(1/2)`:

* for `2 ≤ p`, `‖columnSquare a‖ₚ ≤ randomSumGauge p a` and `‖rowSquare a‖ₚ ≤ randomSumGauge p a`;
* for `p ≤ 2`, `randomSumGauge p a ≤ ‖columnSquare a‖ₚ` and
  `randomSumGauge p a ≤ ‖rowSquare a‖ₚ`, hence `randomSumGauge p a ≤ rowColumnSumGauge p a` for
  `1 ≤ p ≤ 2`;
* at `p = 2` all three quantities agree.

These are the halves of the noncommutative Khintchine inequalities that hold with constant `1`:
the lower bound by `max (‖columnSquare a‖ₚ, ‖rowSquare a‖ₚ)` for `2 ≤ p`, and the upper bound by
the row/column sum gauge for `1 ≤ p ≤ 2`. The constants are uniform in the matrix size and in the
number of terms.

The signed sums `xε = ∑ₖ εₖ aₖ` satisfy `𝔼 xε⋆ xε = ∑ₖ aₖ⋆ aₖ`
(`TauCeti.sum_star_sum_units_smul_mul_sum_units_smul`), and `‖x‖ₚᵖ = tr (x⋆ x)^(p/2)`. So the
comparison is Jensen's inequality for the trace function `tr φ(·)` with `φ(t) = t^(p/2)`, which is
convex for `2 ≤ p` and concave for `p ≤ 2`
(`LinearMap.IsSymmetric.sum_map_eigenvalues_le_sum_mul_sum_map_eigenvalues`).

## Main declarations

* `TauCeti.matrixLpGauge_columnSquare_le_randomSumGauge`,
  `TauCeti.matrixLpGauge_rowSquare_le_randomSumGauge`: the lower bounds for `2 ≤ p`.
* `TauCeti.randomSumGauge_le_matrixLpGauge_columnSquare`,
  `TauCeti.randomSumGauge_le_matrixLpGauge_rowSquare`: the upper bounds by the column and row square
  functions for `p ≤ 2`.
* `TauCeti.randomSumGauge_le_rowColumnSumGauge`: the upper bound by the row/column sum gauge for
  `1 ≤ p ≤ 2`.
* `TauCeti.randomSumGauge_two_eq_matrixLpGauge_columnSquare`,
  `TauCeti.randomSumGauge_two_eq_matrixLpGauge_rowSquare`: the identities at `p = 2`.

## References

* F. Lust-Piquard, *Inégalités de Khintchine dans Cₚ (1 < p < ∞)*, C. R. Acad. Sci. Paris
  Sér. I Math. 303 (1986), 289–292.
* F. Lust-Piquard and G. Pisier, *Non commutative Khintchine and Paley inequalities*,
  Ark. Mat. 29 (1991), 241–260.
-/

public section

noncomputable section

open Module (finrank)
open scoped BigOperators ComplexOrder NNReal

namespace TauCeti

variable {ι m : Type*} [Fintype ι] [DecidableEq ι] [Fintype m]

/-- The Gram operator of the column square function is the sign-cube average of the Gram
operators of the signed sums `∑ₖ εₖ aₖ`. -/
private theorem adjoint_comp_toEuclideanCLM_columnSquare [DecidableEq m]
    (a : ι → CStarMatrix m m ℂ) :
    (CStarMatrix.toEuclideanCLM (columnSquare a)).toLinearMap.adjoint ∘ₗ
        (CStarMatrix.toEuclideanCLM (columnSquare a)).toLinearMap =
      ∑ ε : ι → ℤˣ, (((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ : ℝ) : ℂ) •
        ((CStarMatrix.toEuclideanCLM (∑ k, ε k • a k)).toLinearMap.adjoint ∘ₗ
          (CStarMatrix.toEuclideanCLM (∑ k, ε k • a k)).toLinearMap) := by
  have hgram (x : CStarMatrix m m ℂ) :
      (CStarMatrix.toEuclideanCLM x).toLinearMap.adjoint ∘ₗ
          (CStarMatrix.toEuclideanCLM x).toLinearMap =
        (CStarMatrix.toEuclideanCLM (star x * x)).toLinearMap := by
    simp [map_mul, map_star, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_toLinearMap, ContinuousLinearMap.mul_def]
  -- `columnSquare a⋆ columnSquare a = ∑ₖ aₖ⋆ aₖ` is the sign-cube average of `xε⋆ xε`.
  have havg : star (columnSquare a) * columnSquare a =
      ∑ ε : ι → ℤˣ, (((Fintype.card (ι → ℤˣ) : ℝ)⁻¹ : ℝ) : ℂ) •
        (star (∑ k, ε k • a k) * ∑ k, ε k • a k) := by
    rw [star_columnSquare, columnSquare_mul_self, ← Finset.smul_sum,
      sum_star_sum_units_smul_mul_sum_units_smul, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    simp
  simp_rw [hgram, havg, map_sum, map_smul, ContinuousLinearMap.toLinearMap_sum,
    ContinuousLinearMap.toLinearMap_smul]

/-- The uniform weights on the sign cube sum to `1`. -/
private theorem sum_card_inv_eq_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ∑ _ε : ι → ℤˣ, (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ = 1 := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ (by positivity)]

/-- The sign-cube average of `‖∑ₖ εₖ aₖ‖ₚᵖ`, written as a weighted sum of the trace functions
`∑ᵢ λᵢ^(p/2)` of the Gram operators of the signed sums. -/
private theorem expect_matrixLpGauge_rpow_eq [DecidableEq m] {p : ℝ≥0} (hp : 0 < p)
    (a : ι → CStarMatrix m m ℂ) :
    𝔼 ε : ι → ℤˣ, matrixLpGauge p (∑ k, ε k • a k) ^ (p : ℝ) =
      ∑ ε : ι → ℤˣ, (Fintype.card (ι → ℤˣ) : ℝ)⁻¹ * ∑ i : Fin (finrank ℂ (EuclideanSpace ℂ m)),
        ((CStarMatrix.toEuclideanCLM (∑ k, ε k • a k)).toLinearMap.isSymmetric_adjoint_comp_self
          |>.eigenvalues rfl i) ^ ((p : ℝ) / 2) := by
  rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Finset.sum_div]
  simp_rw [matrixLpGauge_rpow_eq_sum_eigenvalues hp, div_eq_inv_mul]

/-- For `2 ≤ p`, `‖columnSquare a‖ₚᵖ ≤ 𝔼 ‖∑ₖ εₖ aₖ‖ₚᵖ`, by convexity of the trace function
`tr (·)^(p/2)`. -/
private theorem matrixLpGauge_columnSquare_rpow_le_expect {p : ℝ≥0} (hp : 2 ≤ p)
    (a : ι → CStarMatrix m m ℂ) :
    matrixLpGauge p (columnSquare a) ^ (p : ℝ) ≤
      𝔼 ε : ι → ℤˣ, matrixLpGauge p (∑ k, ε k • a k) ^ (p : ℝ) := by
  classical
  have hp0 : 0 < p := two_pos.trans_le hp
  rw [expect_matrixLpGauge_rpow_eq hp0, matrixLpGauge_rpow_eq_sum_eigenvalues hp0]
  refine LinearMap.IsSymmetric.sum_map_eigenvalues_le_sum_mul_sum_map_eigenvalues _ rfl
    (fun _ => LinearMap.isSymmetric_adjoint_comp_self _) (fun _ => by positivity)
    (sum_card_inv_eq_one ι) (adjoint_comp_toEuclideanCLM_columnSquare a) (convexOn_rpow ?_)
    fun ε i => Set.mem_Ici.mpr <|
      (LinearMap.isPositive_adjoint_comp_self _).nonneg_eigenvalues rfl i
  rw [le_div_iff₀ two_pos, one_mul]
  exact_mod_cast hp

/-- For `0 < p ≤ 2`, `𝔼 ‖∑ₖ εₖ aₖ‖ₚᵖ ≤ ‖columnSquare a‖ₚᵖ`, by concavity of the trace function
`tr (·)^(p/2)`. -/
private theorem expect_le_matrixLpGauge_columnSquare_rpow {p : ℝ≥0} (hp0 : 0 < p) (hp : p ≤ 2)
    (a : ι → CStarMatrix m m ℂ) :
    𝔼 ε : ι → ℤˣ, matrixLpGauge p (∑ k, ε k • a k) ^ (p : ℝ) ≤
      matrixLpGauge p (columnSquare a) ^ (p : ℝ) := by
  classical
  rw [expect_matrixLpGauge_rpow_eq hp0, matrixLpGauge_rpow_eq_sum_eigenvalues hp0]
  refine LinearMap.IsSymmetric.sum_mul_sum_map_eigenvalues_le_sum_map_eigenvalues _ rfl
    (fun _ => LinearMap.isSymmetric_adjoint_comp_self _) (fun _ => by positivity)
    (sum_card_inv_eq_one ι) (adjoint_comp_toEuclideanCLM_columnSquare a)
    (Real.concaveOn_rpow (by positivity) ?_)
    fun ε i => Set.mem_Ici.mpr <|
      (LinearMap.isPositive_adjoint_comp_self _).nonneg_eigenvalues rfl i
  rw [div_le_iff₀ two_pos, one_mul]
  exact_mod_cast hp

/-- **Lower square-function bound**, column form: for `2 ≤ p`,
`‖(∑ₖ aₖ⋆ aₖ)^(1/2)‖ₚ ≤ randomSumGauge p a`. -/
theorem matrixLpGauge_columnSquare_le_randomSumGauge {p : ℝ≥0} (hp : 2 ≤ p)
    (a : ι → CStarMatrix m m ℂ) :
    matrixLpGauge p (columnSquare a) ≤ randomSumGauge p a := by
  have hp0 : (0 : ℝ) < p := NNReal.coe_pos.mpr (two_pos.trans_le hp)
  rw [randomSumGauge_eq_expect_units, ← Real.rpow_rpow_inv (matrixLpGauge_nonneg p _) hp0.ne',
    one_div]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (matrixLpGauge_nonneg p _) _)
    (matrixLpGauge_columnSquare_rpow_le_expect hp a) (inv_nonneg.mpr hp0.le)

/-- **Lower square-function bound**, row form: for `2 ≤ p`,
`‖(∑ₖ aₖ aₖ⋆)^(1/2)‖ₚ ≤ randomSumGauge p a`. -/
theorem matrixLpGauge_rowSquare_le_randomSumGauge {p : ℝ≥0} (hp : 2 ≤ p)
    (a : ι → CStarMatrix m m ℂ) :
    matrixLpGauge p (rowSquare a) ≤ randomSumGauge p a := by
  rw [← randomSumGauge_star p a, rowSquare_eq_columnSquare_star]
  exact matrixLpGauge_columnSquare_le_randomSumGauge hp fun k => star (a k)

/-- **Upper square-function bound**, column form: for `p ≤ 2`,
`randomSumGauge p a ≤ ‖(∑ₖ aₖ⋆ aₖ)^(1/2)‖ₚ`. (At `p = 0` both sides are `1`.) -/
theorem randomSumGauge_le_matrixLpGauge_columnSquare {p : ℝ≥0} (hp : p ≤ 2)
    (a : ι → CStarMatrix m m ℂ) :
    randomSumGauge p a ≤ matrixLpGauge p (columnSquare a) := by
  obtain rfl | hp0 := eq_zero_or_pos p
  · simp
  have hp0' : (0 : ℝ) < p := NNReal.coe_pos.mpr hp0
  rw [randomSumGauge_eq_expect_units, ← Real.rpow_rpow_inv (matrixLpGauge_nonneg p _) hp0'.ne',
    one_div]
  exact Real.rpow_le_rpow
    (Finset.expect_nonneg fun _ _ => Real.rpow_nonneg (matrixLpGauge_nonneg p _) _)
    (expect_le_matrixLpGauge_columnSquare_rpow hp0 hp a) (inv_nonneg.mpr hp0'.le)

/-- **Upper square-function bound**, row form: for `p ≤ 2`,
`randomSumGauge p a ≤ ‖(∑ₖ aₖ aₖ⋆)^(1/2)‖ₚ`. (At `p = 0` both sides are `1`.) -/
theorem randomSumGauge_le_matrixLpGauge_rowSquare {p : ℝ≥0} (hp : p ≤ 2)
    (a : ι → CStarMatrix m m ℂ) :
    randomSumGauge p a ≤ matrixLpGauge p (rowSquare a) := by
  rw [← randomSumGauge_star p a, rowSquare_eq_columnSquare_star]
  exact randomSumGauge_le_matrixLpGauge_columnSquare hp fun k => star (a k)

/-- **Upper bound in the noncommutative Khintchine inequality** for `1 ≤ p ≤ 2`:
`randomSumGauge p a ≤ rowColumnSumGauge p a`. -/
theorem randomSumGauge_le_rowColumnSumGauge {p : ℝ≥0} (hp1 : 1 ≤ p) (hp2 : p ≤ 2)
    (a : ι → CStarMatrix m m ℂ) :
    randomSumGauge p a ≤ rowColumnSumGauge p a :=
  le_rowColumnSumGauge fun b c h => h ▸ (randomSumGauge_add_le hp1 b c).trans
    (add_le_add (randomSumGauge_le_matrixLpGauge_columnSquare hp2 b)
      (randomSumGauge_le_matrixLpGauge_rowSquare hp2 c))

/-- At `p = 2`, the Rademacher sum gauge equals the Hilbert–Schmidt norm of the column square
function. -/
theorem randomSumGauge_two_eq_matrixLpGauge_columnSquare (a : ι → CStarMatrix m m ℂ) :
    randomSumGauge 2 a = matrixLpGauge 2 (columnSquare a) :=
  le_antisymm (randomSumGauge_le_matrixLpGauge_columnSquare le_rfl a)
    (matrixLpGauge_columnSquare_le_randomSumGauge le_rfl a)

/-- At `p = 2`, the Rademacher sum gauge equals the Hilbert–Schmidt norm of the row square
function. -/
theorem randomSumGauge_two_eq_matrixLpGauge_rowSquare (a : ι → CStarMatrix m m ℂ) :
    randomSumGauge 2 a = matrixLpGauge 2 (rowSquare a) :=
  le_antisymm (randomSumGauge_le_matrixLpGauge_rowSquare le_rfl a)
    (matrixLpGauge_rowSquare_le_randomSumGauge le_rfl a)

end TauCeti
