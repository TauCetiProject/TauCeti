/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.SeibergWitten.Flat.Operator

/-!
# The exact quadratic expansion of the flat limiting Seiberg–Witten equations

For the flat limiting Seiberg–Witten equations (`D_b ψ = 0`, `flatCurvature b ψ = ω / 8`),
`TauCeti.Analysis.PDE.SeibergWitten.Flat.Operator` establishes the exact expansions around
`(b, ψ)`:
`D_{b + b'} (ψ + ζ) = D_b ψ + D'_{(b, ψ)}(b', ζ) + i c(b') ζ` and
`flatCurvature (b + b') (ψ + ζ) = flatCurvature b ψ + F'_ψ(b', ζ) + q(ζ) / 2`.
Using the pointwise Lipschitz bounds `norm_flatDirac_const_sub_flatDirac_const_le` and
`norm_quadraticTwoForm_sub_le`, this file derives the pointwise quadratic estimates on the
nonlinear remainders `N(b', ζ)` of both rows:
* `TauCeti.SeibergWitten.norm_flatDirac_sub_flatDeformationDirac_sub_le`
* `TauCeti.SeibergWitten.norm_flatCurvature_sub_flatDeformationCurvature_sub_le`
-/

public section
noncomputable section
open exteriorPower
namespace TauCeti.SeibergWitten
open CliffordAlgebra Module Complex
open scoped RealInnerProductSpace InnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Q : QuadraticForm ℝ V} {o : Orientation ℝ V (Fin 4)}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {e : OrthonormalBasis (Fin 4) ℝ V} {b b' : V → V [⋀^Fin 1]→L[ℝ] ℝ} {x : V}
attribute [local instance] finiteDimensional_of_finrank_four
variable [Fact (finrank ℝ V = 4)] {ψ ζ : V → positiveHalfSpinors o ρ}

/-! ### The Dirac row -/
section Dirac
variable (e) in
/-- **The quadratic estimate for the nonlinear part of the flat Dirac operator**: at `(b, ψ)`,
the difference of nonlinear parts at `(b₁, ζ₁)` and `(b₂, ζ₂)` satisfies
`‖N(b₁, ζ₁) - N(b₂, ζ₂)‖ ≤ ‖b₁ - b₂‖ ‖ζ₁‖ + ‖b₂‖ ‖ζ₁ - ζ₂‖` at `x`. -/
theorem norm_flatDirac_sub_flatDeformationDirac_sub_le [FiniteDimensional ℂ W]
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ}
    (hψ : DifferentiableAt ℝ (fun y ↦ (ψ y : W)) x)
    (hζ₁ : DifferentiableAt ℝ (fun y ↦ (ζ₁ y : W)) x)
    (hζ₂ : DifferentiableAt ℝ (fun y ↦ (ζ₂ y : W)) x) :
    ‖(flatDirac ρ (b + b₁) (fun y ↦ ((ψ + ζ₁) y : W)) x - flatDeformationDirac e b b₁ ψ ζ₁ x) -
        (flatDirac ρ (b + b₂) (fun y ↦ ((ψ + ζ₂) y : W)) x -
          flatDeformationDirac e b b₂ ψ ζ₂ x)‖ ≤
      ‖b₁ x - b₂ x‖ * ‖ζ₁ x‖ + ‖b₂ x‖ * ‖ζ₁ x - ζ₂ x‖ := by
  have h : (flatDirac ρ (b + b₁) (fun y ↦ ((ψ + ζ₁) y : W)) x -
        flatDeformationDirac e b b₁ ψ ζ₁ x) -
      (flatDirac ρ (b + b₂) (fun y ↦ ((ψ + ζ₂) y : W)) x - flatDeformationDirac e b b₂ ψ ζ₂ x) =
        flatDirac ρ b₁ (fun _ ↦ (ζ₁ x : W)) x - flatDirac ρ b₂ (fun _ ↦ (ζ₂ x : W)) x := by
    rw [flatDirac_add_eq_add_flatDeformationDirac_add e hψ hζ₁,
      flatDirac_add_eq_add_flatDeformationDirac_add e hψ hζ₂]; abel
  rw [h, ← Submodule.norm_coe (ζ₁ x), ← Submodule.norm_coe (ζ₁ x - ζ₂ x), Submodule.coe_sub]
  exact norm_flatDirac_const_sub_flatDirac_const_le ρ hQ hρ b₁ b₂ _ _
end Dirac

/-! ### The curvature row -/
section Curvature
variable [FiniteDimensional ℂ W] (hkl : 2 + 2 = finrank ℝ V) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
include hQ in
/-- **The quadratic estimate for the nonlinear part of the flat curvature equation**: at `(b, ψ)`,
the difference of nonlinear parts at `(b₁, ζ₁)` and `(b₂, ζ₂)` satisfies
`‖N(b₁, ζ₁) - N(b₂, ζ₂)‖ ≤ ‖ζ₁ - ζ₂‖ (‖ζ₁‖ + ‖ζ₂‖) / (4 √2)` at `x`. -/
theorem norm_flatCurvature_sub_flatDeformationCurvature_sub_le
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v))
    {b₁ b₂ : V → V [⋀^Fin 1]→L[ℝ] ℝ} {ζ₁ ζ₂ : V → positiveHalfSpinors o ρ}
    (hb : DifferentiableAt ℝ b x) (hb₁ : DifferentiableAt ℝ b₁ x) (hb₂ : DifferentiableAt ℝ b₂ x) :
    ‖(flatCurvature o ρ hkl (b + b₁) (ψ + ζ₁) x - flatDeformationCurvature o ρ hkl b₁ ψ ζ₁ x) -
        (flatCurvature o ρ hkl (b + b₂) (ψ + ζ₂) x - flatDeformationCurvature o ρ hkl b₂ ψ ζ₂ x)‖ ≤
      ‖ζ₁ x - ζ₂ x‖ * (‖ζ₁ x‖ + ‖ζ₂ x‖) / (4 * √2) := by
  have h : (flatCurvature o ρ hkl (b + b₁) (ψ + ζ₁) x -
        flatDeformationCurvature o ρ hkl b₁ ψ ζ₁ x) -
      (flatCurvature o ρ hkl (b + b₂) (ψ + ζ₂) x - flatDeformationCurvature o ρ hkl b₂ ψ ζ₂ x) =
        (2⁻¹ : ℝ) •
          (↑(quadraticTwoForm o ρ hkl (ζ₁ x) - quadraticTwoForm o ρ hkl (ζ₂ x)) : ⋀[ℝ]^2 V) := by
    rw [flatCurvature_add hkl hb hb₁, flatCurvature_add hkl hb hb₂, Submodule.coe_sub, smul_sub]
    abel
  rw [h, norm_smul, Submodule.norm_coe]
  calc ‖(2⁻¹ : ℝ)‖ * ‖quadraticTwoForm o ρ hkl (ζ₁ x) - quadraticTwoForm o ρ hkl (ζ₂ x)‖
      ≤ 2⁻¹ * (‖ζ₁ x - ζ₂ x‖ * (‖ζ₁ x‖ + ‖ζ₂ x‖) / (2 * √2)) := by
        rw [Real.norm_of_nonneg (by norm_num)]
        exact mul_le_mul_of_nonneg_left
          (norm_quadraticTwoForm_sub_le o hQ hkl hρ _ _) (by norm_num)
    _ = ‖ζ₁ x - ζ₂ x‖ * (‖ζ₁ x‖ + ‖ζ₂ x‖) / (4 * √2) := by ring
end Curvature
end TauCeti.SeibergWitten
