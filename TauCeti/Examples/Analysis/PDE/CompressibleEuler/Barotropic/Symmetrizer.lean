/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Barotropic.SymbolCone

/-!
# Examples for the symmetric hyperbolic barotropic Euler system

In one space dimension, for the law `p = 2 ρ²` at `(ρ, v) = (1, 3)`, where the sound speed is `2`:

* the coefficients are `A⁰ = diag (4, 1)` and `A¹ = [[12, 4], [4, 3]]`, and
  `det (A¹ - λ A⁰) = 4 (λ - 1) (λ - 5)`, so the speeds are `1 = v - c` and `5 = v + c`;
* the matrix `M¹ = [[3, 1], [4, 3]]` of the normal form is not symmetric, so the identity is not a
  symmetrizer;
* the round cone of speed `2` about the velocity `3` dominates, that of speed `2` about `0` does
  not, and that of speed `5` about `0` does;
* the covector `(-3, 1)` vanishes on `∂ₜ + v`, but its symbol `[[0, 4], [4, 0]]` has determinant
  `-16`: in dimension one there is no material sheet.

In two space dimensions, for the law `p = ρ² / 2` at `(ρ, v) = (1, 0)`, where the sound speed is
`1`, the symbol `[[0, 1, 0], [1, 0, 0], [0, 0, 0]]` of the covector `(0, 1, 0)` is singular although
the covector is not on the sound sheet.
-/

public section

open Matrix ContinuousLinearMap

namespace TauCeti.CompressibleEuler.BarotropicSymmetrizerExamples

open BarotropicEquationOfState

/-- The law `p = k ρ²`. -/
noncomputable abbrev law (k : ℝ) (hk : 0 < k) : BarotropicEquationOfState :=
  polytropic k 2 hk two_pos

/-- At density `1` the sound speed squared of `p = k ρ²` is `2 k`. -/
theorem soundSpeed_sq_law {k : ℝ} (hk : 0 < k) : (law k hk).soundSpeed 1 ^ 2 = 2 * k := by
  rw [soundSpeed_polytropic_sq hk two_pos one_pos]
  norm_num [mul_comm]

/-- The sound speed of `p = 2 ρ²` at density `1` is `2`. -/
theorem soundSpeed_law_two : (law 2 two_pos).soundSpeed 1 = 2 := by
  have h := soundSpeed_sq_law two_pos
  have h₀ : 0 < (law 2 two_pos).soundSpeed 1 := soundSpeed_pos _ (by simp)
  nlinarith

/-- The sound speed of `p = ρ² / 2` at density `1` is `1`. -/
theorem soundSpeed_law_half : (law (1 / 2) one_half_pos).soundSpeed 1 = 1 := by
  have h := soundSpeed_sq_law one_half_pos
  have h₀ : 0 < (law (1 / 2) one_half_pos).soundSpeed 1 := soundSpeed_pos _ (by simp)
  nlinarith

/-! ### One space dimension -/

/-- The unit vector of the line. -/
noncomputable abbrev e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The state of density `1` and velocity `3`. -/
noncomputable abbrev U₀ : ℝ × EuclideanSpace ℝ (Fin 1) := (1, (3 : ℝ) • e₀)

/-- The time coefficient at `(1, 3)` is `diag (4, 1)`. -/
theorem timeCoefficient_U₀ :
    ((law 2 two_pos).quasilinearSystem 1).timeCoefficient (barotropicStateEquiv 1 U₀) =
      !![4, 0; 0, 1] := by
  rw [quasilinearSystem_timeCoefficient (by simp), symmetrizer_def, soundSpeed_sq_law]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply]

/-- The spatial coefficient at `(1, 3)` is `[[12, 4], [4, 3]]`. -/
theorem spaceCoefficient_U₀ :
    ((law 2 two_pos).quasilinearSystem 1).spaceCoefficient 0 (barotropicStateEquiv 1 U₀) =
      !![12, 4; 4, 3] := by
  rw [quasilinearSystem_spaceCoefficient 0 (by simp), symmetrizer_def, soundSpeed_sq_law]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [diagonal_apply, single_apply]

/-- The speeds at `(1, 3)` are the roots `1 = v - c` and `5 = v + c` of
`det (A¹ - λ A⁰) = 4 (λ - 1) (λ - 5)`. -/
theorem det_spaceCoefficient_sub_smul (r : ℝ) :
    (((law 2 two_pos).quasilinearSystem 1).spaceCoefficient 0 (barotropicStateEquiv 1 U₀) -
      r • ((law 2 two_pos).quasilinearSystem 1).timeCoefficient (barotropicStateEquiv 1 U₀)).det =
        4 * (r - 1) * (r - 5) := by
  rw [timeCoefficient_U₀, spaceCoefficient_U₀, det_fin_two]
  simp
  ring

/-- The matrix of the normal form at `(1, 3)` is `[[3, 1], [4, 3]]`. -/
theorem materialCoefficient_U₀ :
    (law 2 two_pos).materialCoefficient 0 U₀ = !![3, 1; 4, 3] := by
  rw [materialCoefficient_def, soundSpeed_sq_law]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [one_apply, single_apply]

/-- The matrix of the normal form is not symmetric: the identity does not symmetrize it. -/
theorem not_isHermitian_materialCoefficient_U₀ :
    ¬((law 2 two_pos).materialCoefficient 0 U₀).IsHermitian := fun h ↦ by
  have := h.apply 0 1
  norm_num [materialCoefficient_U₀] at this

/-- The round cones about `w` dominating the system at `(1, 3)`, where the sound speed is `2`. -/
theorem dominates_law_iff (c' : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    ((law 2 two_pos).quasilinearSystem 1).Dominates (barotropicStateEquiv 1 U₀) c' w ↔
      2 + ‖(3 : ℝ) • e₀ - w‖ ≤ c' := by
  rw [dominates_quasilinearSystem_iff (by simp), soundSpeed_law_two]

/-- The sound cone, of speed `2` about the velocity `3`, dominates. -/
theorem dominates_sound_cone :
    ((law 2 two_pos).quasilinearSystem 1).Dominates (barotropicStateEquiv 1 U₀) 2
      ((3 : ℝ) • e₀) := by
  rw [dominates_law_iff]
  simp

/-- The cone of speed `2` about the velocity `0` does not dominate. -/
theorem not_dominates_two_zero :
    ¬((law 2 two_pos).quasilinearSystem 1).Dominates (barotropicStateEquiv 1 U₀) 2 0 := by
  rw [dominates_law_iff]
  norm_num [norm_smul]

/-- The cone of speed `5` about the velocity `0` dominates. -/
theorem dominates_five_zero :
    ((law 2 two_pos).quasilinearSystem 1).Dominates (barotropicStateEquiv 1 U₀) 5 0 := by
  rw [dominates_law_iff]
  norm_num [norm_smul]

/-- The covector `(-3, 1)`, which vanishes on the material direction `(1, 3)`. -/
noncomputable abbrev ζ : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (-3 : ℝ) • fst ℝ ℝ _ + (innerSL ℝ e₀).comp (snd ℝ ℝ _)

/-- The covector `(-3, 1)` vanishes on the material direction. -/
theorem ζ_apply_material : ζ (1, (3 : ℝ) • e₀) = 0 := by
  simp

/-- The symbol of the covector `(-3, 1)` is `[[0, 4], [4, 0]]`. -/
theorem symbol_ζ :
    ((law 2 two_pos).quasilinearSystem 1).symbol (barotropicStateEquiv 1 U₀) ζ =
      !![0, 4; 4, 0] := by
  rw [QuasilinearSystem.symbol_apply, timeCoefficient_U₀, Fin.sum_univ_one, spaceCoefficient_U₀]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

/-- The symbol of the covector `(-3, 1)` has determinant `-16`: in dimension one a covector that
vanishes on the material direction need not be characteristic. -/
theorem det_symbol_ζ :
    (((law 2 two_pos).quasilinearSystem 1).symbol (barotropicStateEquiv 1 U₀) ζ).det = -16 := by
  rw [symbol_ζ, det_fin_two]
  norm_num

/-! ### Two space dimensions -/

/-- The covector `(0, 1, 0)`. -/
noncomputable abbrev η : (ℝ × EuclideanSpace ℝ (Fin 2)) →L[ℝ] ℝ :=
  (innerSL ℝ (EuclideanSpace.single 0 1)).comp (snd ℝ ℝ _)

/-- For `p = ρ² / 2` at `(1, 0)` the symbol of `(0, 1, 0)` is
`[[0, 1, 0], [1, 0, 0], [0, 0, 0]]`. -/
theorem symbol_η :
    ((law (1 / 2) one_half_pos).quasilinearSystem 2).symbol (barotropicStateEquiv 2 (1, 0)) η =
      !![0, 1, 0; 1, 0, 0; 0, 0, 0] := by
  rw [QuasilinearSystem.symbol_apply, Fin.sum_univ_two,
    quasilinearSystem_spaceCoefficient 0 (by simp), quasilinearSystem_spaceCoefficient 1 (by simp),
    soundSpeed_law_half]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [EuclideanSpace.inner_single_left]

/-- The characteristic polynomial of the symbol of `(0, 1, 0)` has the roots `-1`, `0`, `1`. -/
theorem det_symbol_η_sub_smul (r : ℝ) :
    (((law (1 / 2) one_half_pos).quasilinearSystem 2).symbol (barotropicStateEquiv 2 (1, 0)) η -
      r • 1).det = -r * (r - 1) * (r + 1) := by
  rw [symbol_η, det_fin_three]
  simp
  ring

/-- The covector `(0, 1, 0)` is characteristic, on the material sheet. -/
theorem det_symbol_η :
    (((law (1 / 2) one_half_pos).quasilinearSystem 2).symbol
      (barotropicStateEquiv 2 (1, 0)) η).det = 0 :=
  (det_quasilinearSystem_symbol_eq_zero_iff (by simp) η).2 (.inr ⟨le_rfl, by simp⟩)

/-- The covector `(0, 1, 0)` is not on the sound sheet `|ζ (1, v)| = c |ζ'|`. -/
theorem η_not_sound :
    |η (1, 0)| ≠ (law (1 / 2) one_half_pos).soundSpeed 1 *
      ‖η.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))‖ := by
  rw [soundSpeed_law_half, show η.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 2))) =
    innerSL ℝ (EuclideanSpace.single 0 1) from ContinuousLinearMap.ext fun x ↦ by simp,
    innerSL_apply_norm]
  simp

end TauCeti.CompressibleEuler.BarotropicSymmetrizerExamples
