/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Complex
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Complex
public import TauCeti.Geometry.Symplectic.AlmostComplex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv

/-!
# Complex-linear Cauchy–Riemann operators on Sobolev spaces

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, with a finite bundle atlas `A`. Multiplication by `i` in the
fibres of `V` is a complex structure on the Sobolev space `TauCeti.SobolevSection A μ p k` of
sections of `V` (`TauCeti.SobolevSection.almostComplexStructure`) and on the Sobolev space
`TauCeti.zeroOneSobolevSections A μ p k` of `(0,1)`-forms with values in `V`
(`TauCeti.zeroOneSobolevSections.almostComplexStructure`).

A smooth real Cauchy–Riemann operator `D` on `V` is complex linear
(`TauCeti.IsComplexLinearOperator`) when it commutes with multiplication by `i`. Then its
zeroth-order term in every chart is complex linear
(`TauCeti.FiniteBundleAtlas.chartZeroOrder_I_smul`), and so is the complex antilinear part of a
weak derivative composed with multiplication by `i`. By the chart formula of the realization
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`), the realization
`W^{1,p}(Σ, V) → L^p(Σ, Λ^{0,1} ⊗ V)` of `D` intertwines the two complex structures
(`TauCeti.IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL`). Its determinant line therefore
carries the complex orientation `TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine`. For finite
`p`, the realizations of any two smooth real Cauchy–Riemann operators on `V` differ by a compact
operator (`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub`), so given a
complex-linear reference, an orientation can be transported from it.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL`: the realization of a
  complex-linear real Cauchy–Riemann operator is complex linear.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 (real Cauchy–Riemann operators) and Section A.2 (the complex orientation of the
  determinant line of a complex-linear Fredholm operator).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open ContinuousLinearMap (complexAntilinearPartL)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannComplex : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### Realizations of complex-linear operators -/

namespace IsRealCauchyRiemannOperator

variable [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)

include hD in
/-- **The realization of a complex-linear operator is complex linear.** If a smooth real
Cauchy–Riemann operator `D` commutes with multiplication by `i`, its realization
`W^{1,p}(Σ, V) → L^p(Σ, Λ^{0,1} ⊗ V)` intertwines multiplication by `i` on Sobolev sections and
on Sobolev `(0,1)`-forms. -/
theorem isComplexLinearMap_sobolevL (hDc : IsComplexLinearOperator F D) :
    IsComplexLinearMap (SobolevSection.almostComplexStructure A μ p 1)
      (zeroOneSobolevSections.almostComplexStructure A μ p 0)
      (hD.sobolevL A hDs μ p : SobolevSection A μ p 1 →ₗ[ℝ] zeroOneSobolevSections A μ p 0) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ ?_
  -- In chart `i` the realization is `∂bar uᵢ + Zᵢ uᵢ`: the weak derivative of `i • uᵢ` is `i`
  -- times that of `uᵢ`, the complex antilinear part commutes with multiplication by `i` in the
  -- target, and the zeroth-order term `Zᵢ` is complex linear.
  simp only [ContinuousLinearMap.coe_coe, SobolevSection.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  refine Subtype.ext (SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_)
  refine (ae_image_tangentHom_iff A μ i).2 ?_
  set L : F →L[ℝ] F := Complex.I • ContinuousLinearMap.id ℝ F
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w
  have hJu : HasWeakFDerivOn μ (A.image i)
      (A.sectionChartData.chartValueL μ p 1 i (SobolevSection.complexStructureL A μ p 1 w))
      fun y ↦ L.comp (A.sectionChartData.chartDerivL μ p i w y) :=
    (hDu.clm_comp L).congr_ae ((SobolevSection.chartValueL_complexStructureL_ae w i).mono
      fun y hy ↦ by simp [L, hy])
  filter_upwards [chartValueL_sobolevL_ae A hD hDs μ p _ hJu,
    chartValueL_sobolevL_ae A hD hDs μ p w hDu,
    zeroOneSobolevSections.chartValueL_complexStructureL_ae (hD.sobolevL A hDs μ p w) i,
    ae_restrict_mem (A.image i).isOpen.measurableSet,
    SobolevSection.chartValueL_complexStructureL_ae w i] with y h₁ h₂ h₃ hy h₄
  rw [h₁, h₃, h₂, h₄, A.chartZeroOrder_I_smul hD hDc hy, smul_add]
  congr 1
  ext v
  simp [L, smul_add, smul_comm (2⁻¹ : ℝ) Complex.I]

end IsRealCauchyRiemannOperator

end TauCeti
