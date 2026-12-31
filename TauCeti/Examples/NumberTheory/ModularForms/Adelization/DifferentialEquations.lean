/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import TauCeti.NumberTheory.ModularForms.Adelization.DifferentialEquations
import TauCeti.NumberTheory.ModularForms.Adelization.Nebentypus

/-!
# Checks for the differential equations of the adelization

* The discriminant `Δ` has a smooth adelization `Φ` for the level `GL₂(Ô)` and the weight `12`, with
  `W Φ = 12 Φ`, `L Φ = 0` and `Ω Φ = 30 Φ`.
* The Casimir eigenvalue is `0` in weight `2` and `-1/4` in weight `1`.
* The raising operator does not annihilate constants in weight `k ≠ 0`: `2i δ_k(1) = k / y`.
* The lowering operator does not annihilate the smooth function `y`: `λ y = (i / 2) y²`. So the
  lowering equation does distinguish holomorphic functions.
-/

public section

open IsDedekindDomain IsDedekindDomain.FiniteAdeleRing Matrix NumberField TauCeti.AdelicGL2
open scoped Manifold MatrixGroups Matrix.Norms.L2Operator UpperHalfPlane

attribute [local instance] Matrix.l2OpNormedAlgebraReal TauCeti.normedAlgebraRatOfReal
attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti.Examples.Adelization

/-- `Δ` has level `GL₂(Ô)` and trivial character in weight `12`. -/
private theorem discriminant_mem_levelFunctions :
    (CuspForm.discriminant : ℍ → ℂ) ∈
      levelFunctions (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 := by
  have h1 : level1 ℚ (Ideal.span {((1 : ℕ) : ℤ)}) = (integralGL ℚ (Fin 2) (R := ℤ)).range := by
    rw [Nat.cast_one, Ideal.span_singleton_one, level1_top]
  rw [← h1, mem_levelFunctions_level1_iff]
  exact fun δ _ ↦ CuspForm.discriminant.slash_action_eq' _ ⟨δ, rfl⟩

/-- `Δ` has an adelic lift `Φ` that is smooth of finite level, of weight `12`, annihilated by the
lowering element, and an eigenvector of the Casimir operator with eigenvalue `30`. -/
theorem exists_smooth_lift_discriminant : ∃ Φ : smoothFunctions,
    IsAdelicLift (integralGL ℚ (Fin 2) (R := ℤ)).range 1 12 CuspForm.discriminant
        (fun x ↦ Φ.val (glEquiv x)) ∧
      ⁅compactCartanH, Φ⁆ = (12 : ℂ) • Φ ∧ ⁅compactCartanY, Φ⁆ = 0 ∧
        gl2Casimir smoothFunctions Φ = (30 : ℂ) • Φ := by
  have hJ := (isOpenEmbedding_integralGL (R := ℤ) ℚ (Fin 2)).isOpen_range
  have hdet := (map_det_range_integralGL (R := ℤ) ℚ (Fin 2)).ge
  have hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (CuspForm.discriminant : ℍ → ℂ) :=
    CuspForm.discriminant.holo'
  have hs := hf.isSmoothOnUpperHalfPlane
  have hη : IsOpen (((1 : (integralGL ℚ (Fin 2) (R := ℤ)).range →* ℂˣ).ker :
      Subgroup (integralGL ℚ (Fin 2) (R := ℤ)).range) :
        Set (integralGL ℚ (Fin 2) (R := ℤ)).range) := by
    rw [MonoidHom.ker_one, Subgroup.coe_top]
    exact isOpen_univ
  have h := isAdelicLift_smoothAdelize hJ hdet hη discriminant_mem_levelFunctions hs
  refine ⟨smoothAdelize hJ hdet hη discriminant_mem_levelFunctions hs, h, ?_,
    (h.lie_compactCartanY_eq_zero_iff hJ hdet).mpr hf, ?_⟩
  · simpa using h.lie_compactCartanH hJ hdet
  · rw [h.gl2Casimir_eq hJ hdet hf]
    norm_num

section Weights

variable {J : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))} {η : J →* ℂˣ} {f : ℍ → ℂ}
  {Φ : smoothFunctions} (hJ : IsOpen (J : Set (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))))
  (hdet : integralUnits ℤ ℚ ≤ J.map GeneralLinearGroup.det) (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)

include hJ hdet hf

/-- In weight `2` the Casimir operator annihilates the lift of a holomorphic function. -/
theorem gl2Casimir_eq_zero_of_weight_two (h : IsAdelicLift J η 2 f fun x ↦ Φ.val (glEquiv x)) :
    gl2Casimir smoothFunctions Φ = 0 := by
  rw [h.gl2Casimir_eq hJ hdet hf]
  simp

/-- In weight `1` the Casimir eigenvalue is `-1/4`. -/
theorem gl2Casimir_eq_of_weight_one (h : IsAdelicLift J η 1 f fun x ↦ Φ.val (glEquiv x)) :
    gl2Casimir smoothFunctions Φ = (-1 / 4 : ℂ) • Φ := by
  rw [h.gl2Casimir_eq hJ hdet hf]
  norm_num

end Weights

/-- On the constant function `1`, the raising operator gives `2i δ_k(1) = k / y`. -/
theorem raisingOperator_one (k : ℤ) (z : ℍ) :
    2 * Complex.I * raisingOperator k (fun _ ↦ 1) z = k / z.im := by
  rw [raisingOperator_const, mul_one, mul_div_assoc',
    mul_div_mul_left _ _ (mul_ne_zero two_ne_zero Complex.I_ne_zero)]

/-- The lowering operator on the imaginary part: `λ y = (i / 2) y²`. -/
theorem loweringOperator_im (z : ℍ) :
    loweringOperator (fun w ↦ (w.im : ℂ)) z = Complex.I / 2 * (z.im : ℂ) ^ 2 := by
  rw [loweringOperator_apply, (UpperHalfPlane.comp_im_comp_ofComplex_eventuallyEq
    (fun t : ℝ ↦ (t : ℂ)) z).conjWirtingerDeriv_eq, conjWirtingerDeriv_apply_one_ofReal_im,
    mul_comm]

/-- The lowering operator does not annihilate the imaginary part. -/
theorem loweringOperator_im_ne_zero (z : ℍ) : loweringOperator (fun w ↦ (w.im : ℂ)) z ≠ 0 := by
  rw [loweringOperator_im]
  exact mul_ne_zero (div_ne_zero Complex.I_ne_zero two_ne_zero)
    (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 z.im_ne_zero))

end TauCeti.Examples.Adelization
