/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.CompressibleEuler.Acoustical.Form

/-!
# Examples for the symmetric hyperbolic compressible Euler system

In one space dimension:

* for the pressure `P = eˢ ρ²` at `(ρ, v, s) = (1, 0, 0)` the symmetrizer is
  `[[2, 0, 1], [0, 1, 0], [1, 0, 3/2]]`. Its last entry is `1 + (∂ₛP)² / (ρ ∂_ρP)`; without the
  summand `1` the determinant would be `0`, and the matrix not positive definite;
* for the pressure `P = 2 eˢ ρ²` at `(ρ, v, s) = (1, 3, 0)` the sound speed is `2`. The round cone
  of speed `2` about the velocity `3` dominates the system, that of speed `2` about `0` does not,
  and that of speed `5` about `0` does. The covector `(-3, 1)`, which vanishes on `∂ₜ + v`, is
  characteristic although it is not on the sound sheet: its square for the inverse acoustical form
  is `1`.
-/

public section

open Matrix ContinuousLinearMap

namespace TauCeti.CompressibleEuler.SymmetrizerExamples

open EquationOfState

/-- The unit vector of the line. -/
noncomputable abbrev e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

/-- The ideal gas with pressure `k eˢ ρ²`. -/
noncomputable abbrev gas (k : ℝ) (hk : 0 < k) : EquationOfState := idealGas k 2 hk two_pos

/-- The state of density `1`, velocity `3` and entropy `0`. -/
noncomputable abbrev U₀ : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ := (1, (3 : ℝ) • e₀, 0)

/-- At density `1` and entropy `0` the sound speed squared of `P = k eˢ ρ²` is `2 k`. -/
theorem soundSpeed_sq_gas {k : ℝ} (hk : 0 < k) : (gas k hk).soundSpeed (1, 0) ^ 2 = 2 * k := by
  rw [soundSpeed_idealGas_sq hk two_pos one_pos]
  norm_num [mul_comm]

/-- The symmetrizer of `P = eˢ ρ²` at `(1, 0, 0)`. -/
theorem symmetrizer_gas :
    (gas 1 one_pos).symmetrizer ((1, 0, 0) : ℝ × EuclideanSpace ℝ (Fin 1) × ℝ) =
      !![2, 0, 1; 0, 1, 0; 1, 0, 3 / 2] := by
  have hU : ((1 : ℝ), (0 : ℝ)) ∈ (gas 1 one_pos).domain := by simp
  have hρ : (gas 1 one_pos).densityDerivative (1, 0) = 2 := by
    rw [← soundSpeed_sq _ hU, soundSpeed_sq_gas, mul_one]
  have hs : (gas 1 one_pos).entropyDerivative (1, 0) = 1 := by simp
  refine matrix_ext_stateEquiv fun Y ↦ ?_
  have h₀ : (stateEquiv 1 Y).ofLp = ![Y.1, Y.2.1 0, Y.2.2] := by
    funext i
    fin_cases i
    · exact stateEquiv_apply_zero Y
    · exact stateEquiv_apply_succ_castSucc Y 0
    · exact stateEquiv_apply_last Y
  rw [symmetrizer_mulVec, h₀]
  funext i
  fin_cases i
  · refine (stateEquiv_apply_zero _).trans ?_
    simp [pressureVariation_def, hρ, hs, mulVec, dotProduct, Fin.sum_univ_succ]
  · refine (stateEquiv_apply_succ_castSucc _ 0).trans ?_
    simp [mulVec, dotProduct, Fin.sum_univ_succ]
  · refine (stateEquiv_apply_last _).trans ?_
    simp [hρ, hs, mulVec, dotProduct, Fin.sum_univ_succ]
    norm_num

/-- Without the summand `1` in the last entry the symmetrizer would be singular. -/
theorem det_without_one :
    (!![2, 0, 1; 0, 1, 0; 1, 0, 1 / 2] : Matrix (Fin 3) (Fin 3) ℝ).det = 0 := by
  rw [det_fin_three]
  norm_num [Matrix.cons_val]

/-- The sound speed of `P = 2 eˢ ρ²` at density `1` and entropy `0` is `2`. -/
theorem soundSpeed_gas_two : (gas 2 two_pos).soundSpeed (1, 0) = 2 := by
  have h := soundSpeed_sq_gas two_pos
  have h₀ : 0 < (gas 2 two_pos).soundSpeed (1, 0) := soundSpeed_pos _ (by simp)
  nlinarith

/-- The round cones about `w` dominating the system at `(1, 3, 0)`, where the sound speed is
`2`. -/
theorem dominates_gas_iff (c' : ℝ) (w : EuclideanSpace ℝ (Fin 1)) :
    ((gas 2 two_pos).quasilinearSystem 1).Dominates (stateEquiv 1 U₀) c' w ↔
      2 + ‖(3 : ℝ) • e₀ - w‖ ≤ c' := by
  rw [dominates_quasilinearSystem_iff (by simp), soundSpeed_gas_two]

/-- The sound cone, of speed `2` about the velocity `3`, dominates. -/
theorem dominates_sound_cone :
    ((gas 2 two_pos).quasilinearSystem 1).Dominates (stateEquiv 1 U₀) 2 ((3 : ℝ) • e₀) := by
  rw [dominates_gas_iff]
  simp

/-- The cone of speed `2` about the velocity `0` does not dominate. -/
theorem not_dominates_two_zero :
    ¬((gas 2 two_pos).quasilinearSystem 1).Dominates (stateEquiv 1 U₀) 2 0 := by
  rw [dominates_gas_iff]
  norm_num [norm_smul]

/-- The cone of speed `5` about the velocity `0` dominates. -/
theorem dominates_five_zero :
    ((gas 2 two_pos).quasilinearSystem 1).Dominates (stateEquiv 1 U₀) 5 0 := by
  rw [dominates_gas_iff]
  norm_num [norm_smul]

/-- The covector `(-3, 1)`, which vanishes on the material direction `(1, 3)`. -/
noncomputable abbrev ζ : (ℝ × EuclideanSpace ℝ (Fin 1)) →L[ℝ] ℝ :=
  (-3 : ℝ) • fst ℝ ℝ _ + (innerSL ℝ e₀).comp (snd ℝ ℝ _)

/-- The covector `(-3, 1)` vanishes on the material direction. -/
theorem ζ_apply_material : ζ (1, (3 : ℝ) • e₀) = 0 := by
  simp

/-- The covector `(-3, 1)` is characteristic: its symbol is singular. -/
theorem det_symbol_ζ :
    (((gas 2 two_pos).quasilinearSystem 1).symbol (stateEquiv 1 U₀) ζ).det = 0 :=
  (det_quasilinearSystem_symbol_eq_zero_iff (by simp) ζ).2 (.inr ζ_apply_material)

/-- The spatial part of the covector `(-3, 1)` has norm `1`. -/
private theorem norm_ζ : ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 1)))‖ = 1 := by
  rw [show ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 1))) = innerSL ℝ e₀ from
    ContinuousLinearMap.ext fun x ↦ by simp, innerSL_apply_norm]
  simp

/-- The covector `(-3, 1)` is not on the sound sheet `|ζ (1, v)| = c |ζ'|`. -/
theorem ζ_not_sound :
    |ζ (1, (3 : ℝ) • e₀)| ≠
      (gas 2 two_pos).soundSpeed (1, 0) * ‖ζ.comp (inr ℝ ℝ (EuclideanSpace ℝ (Fin 1)))‖ := by
  rw [ζ_apply_material, soundSpeed_gas_two, norm_ζ]
  simp

/-- The covector `(-3, 1)` has square `1` for the inverse acoustical form: it is characteristic but
not null. -/
theorem dualForm_ζ :
    ((gas 2 two_pos).acousticalForm U₀).dualForm (nondegenerate_acousticalForm (by simp)) ζ ζ =
      1 := by
  rw [LinearMap.BilinForm.dualForm_acousticalForm_apply_self
      (soundSpeed_pos _ (by simp)).ne', ζ_apply_material, norm_ζ]
  simp

end TauCeti.CompressibleEuler.SymmetrizerExamples
