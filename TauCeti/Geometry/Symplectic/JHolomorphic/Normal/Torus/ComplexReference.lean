/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Complex
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm

/-!
# The complex-linear reference of the normal operator of a torus

In Taubes's count of pseudoholomorphic curves, the label of an embedded square-zero torus
`C = ℂ ⧸ Λ` is read from the determinant signs of its normal operator twisted by each of its four
real sign lines. In the phase frame of a sign character each twisted operator is an operator

`D σ = ∂bar σ + (ν σ + μ conj σ) dzbar`

on the trivial line over `C` (`TauCeti.torusCauchyRiemannOperator`), with Fredholm realization
`W^{1,p}(C, ℂ) → Lᵖ(C, Λ^{0,1})` (`TauCeti.torusCauchyRiemannSobolevL`). Its determinant sign
compares the orientation of its determinant line given by invertibility with the complex
orientation of a complex-linear reference operator, transported along a path of Fredholm
operators to `D`. This file supplies the reference and the path:

* the operator `∂bar σ + ν σ dzbar`, with no `conj σ` term, commutes with multiplication by `i`
  (`TauCeti.isComplexLinearOperator_torusCauchyRiemannOperator`);
* its realization is complex linear for multiplication by `i` on Sobolev sections and on Sobolev
  `(0,1)`-forms (`TauCeti.isComplexLinearMap_torusCauchyRiemannSobolevL`), so its determinant line
  carries the complex orientation `TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine`;
* the realization of `D` differs from it by a compact operator
  (`TauCeti.isCompactOperator_torusCauchyRiemannSobolevL_sub`), so the segment from the reference
  to `D` is a path of Fredholm operators
  (`TauCeti.isFredholm_torusCauchyRiemannSobolevL_add_smul_sub`), along which that complex
  orientation can be transported (`TauCeti.detLineOrientationTransport`).

## Main results

* `TauCeti.isComplexLinearOperator_torusCauchyRiemannOperator`: `∂bar + ν` is complex linear.
* `TauCeti.isComplexLinearMap_torusCauchyRiemannSobolevL`: so is its realization.
* `TauCeti.isCompactOperator_torusCauchyRiemannSobolevL_sub`: the realization of
  `∂bar + ν + μ conj` is that of `∂bar + ν` plus a compact operator.
* `TauCeti.isFredholm_torusCauchyRiemannSobolevL_add_smul_sub`: the segment between the two
  realizations consists of Fredholm operators.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Section 3.1 and Appendix A.2 (orientations of determinant lines through the complex-linear part).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

open SmoothAlmostComplexStructure ComplexConjugate

variable (ν : ℂ ⧸ Λ → ℂ)

/-- **The complex-linear reference.** The normal operator of a torus with no `conj σ` term,
`σ ↦ ∂bar σ + ν σ dzbar`, commutes with multiplication by `i`: `∂bar` does, and so does
multiplication by the function `ν`. -/
theorem isComplexLinearOperator_torusCauchyRiemannOperator :
    IsComplexLinearOperator ℂ (V := Trivial (ℂ ⧸ Λ) ℂ)
      (torusCauchyRiemannOperator Λ ν fun _ ↦ 0) :=
  (isRealCauchyRiemannOperator_torusCauchyRiemannOperator ν _).isComplexLinearOperator
    fun σ x _ ↦ by
      ext v
      have h := (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction_const_smul Complex.I σ x
      have h₁ := torusCauchyRiemannOperator_apply (Λ := Λ) (ν := ν) (μ := fun _ ↦ 0)
        (Complex.I • σ) x v
      have h₂ := torusCauchyRiemannOperator_apply (Λ := Λ) (ν := ν) (μ := fun _ ↦ 0) σ x v
      rw [smul_apply, h₁, h₂, h, smul_apply]
      simp only [Pi.smul_apply, smul_eq_mul, zero_mul, add_zero]
      ring

section Sobolev

variable (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ))
  {ν} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- **The realization of the reference is complex linear.** The realization
`W^{1,p}(ℂ ⧸ Λ, ℂ) → Lᵖ(ℂ ⧸ Λ, Λ^{0,1})` of `∂bar + ν` intertwines multiplication by `i` on Sobolev
sections and on Sobolev `(0,1)`-forms. Its determinant line therefore carries the complex
orientation `TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine`. -/
theorem isComplexLinearMap_torusCauchyRiemannSobolevL :
    IsComplexLinearMap (SobolevSection.almostComplexStructure A volume p 1)
      (zeroOneSobolevSections.almostComplexStructure A volume p 0)
      (torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p :
        SobolevSection A volume p 1 →ₗ[ℝ] zeroOneSobolevSections A volume p 0) := by
  rw [torusCauchyRiemannSobolevL_def]
  exact IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL A volume p _ _
    (isComplexLinearOperator_torusCauchyRiemannOperator ν)

variable {μ : ℂ ⧸ Λ → ℂ} (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)

/-- **The normal operator is a compact perturbation of the reference.** For `p < ∞`, the
realization of `∂bar + ν + μ conj` is that of `∂bar + ν` plus a compact operator, the zeroth-order
term `σ ↦ μ conj σ dzbar` (`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub`). -/
theorem isCompactOperator_torusCauchyRiemannSobolevL_sub (hp_top : p ≠ ⊤) :
    IsCompactOperator ⇑(torusCauchyRiemannSobolevL A hν hμ p -
      torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p) := by
  rw [torusCauchyRiemannSobolevL_def, torusCauchyRiemannSobolevL_def]
  exact IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub A _ _ _ _ volume hp_top

/-- **The path from the reference.** For `1 < p < ∞`, every operator on the segment
`D₀ + t (D - D₀)` from the realization `D₀` of `∂bar + ν` to the realization `D` of
`∂bar + ν + μ conj` is Fredholm, so orientations of determinant lines can be transported along
it (`TauCeti.detLineOrientationTransport`). -/
theorem isFredholm_torusCauchyRiemannSobolevL_add_smul_sub (hp : 1 < p) (hp_top : p ≠ ⊤) (t : ℝ) :
    (torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p +
      t • (torusCauchyRiemannSobolevL A hν hμ p -
        torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)).IsFredholm :=
  (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top).add_of_isCompactOperator
    ((isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top).smul t)

end Sobolev

end TauCeti
