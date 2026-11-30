/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Symplectic.AlmostComplex
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv

/-!
# Complex structures on Sobolev sections and complex-linear Cauchy–Riemann operators

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, with a finite bundle atlas `A`. The Sobolev space
`TauCeti.SobolevSection A μ p k` of sections of `V` and the Sobolev space
`TauCeti.zeroOneSobolevSections A μ p k` of `(0,1)`-forms with values in `V` are real Banach
spaces. Multiplication by `i` in the fibres of `V` makes each of them a complex vector space, and
this file constructs these complex structures as almost complex structures
(`TauCeti.AlmostComplexStructure`):

* `TauCeti.SobolevSection.almostComplexStructure A μ p k` multiplies a section by `i`;
* `TauCeti.zeroOneSobolevSections.almostComplexStructure A μ p k` multiplies a `(0,1)`-form
  `η` by `i` in the fibres of `V`, `v ↦ i • η v`, which is again complex antilinear.

The trivializations of a complex vector bundle are complex linear, so in every chart these act on
the chart data by multiplication by `i` in the model fibre `F`
(`TauCeti.SobolevSection.chartValueL_complexStructureL_ae`,
`TauCeti.zeroOneSobolevSections.chartValueL_complexStructureL_ae`): they are the constant fibre maps
`TauCeti.SectionChartData.constMapL` of the readings `TauCeti.FiniteBundleAtlas.coord_I_smul` and
`TauCeti.FiniteBundleAtlas.coord_tangentHom_I_smul`. They are continuous, but not isometries for the
norms of the Sobolev spaces, which are built from real components in a basis of `F`.

**Complex-linear operators.** A smooth real Cauchy–Riemann operator `D` on `V` is complex linear
(`TauCeti.IsComplexLinearOperator`) when it commutes with multiplication by `i`. Then its
zeroth-order term in every chart is complex linear
(`TauCeti.FiniteBundleAtlas.chartZeroOrder_I_smul`), and so is the complex antilinear part of a
weak derivative composed with multiplication by `i`. By the chart formula of the realization
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`), the realization
`W^{1,p}(Σ, V) → L^p(Σ, Λ^{0,1} ⊗ V)` of `D` intertwines the two complex structures
(`TauCeti.IsRealCauchyRiemannOperator.isComplexLinearMap_sobolevL`). Its determinant line therefore
carries the complex orientation `TauCeti.IsComplexLinearMap.IsComplexPositiveDetLine`. A general
real Cauchy–Riemann operator is a compact perturbation of such a complex-linear one
(`TauCeti.IsRealCauchyRiemannOperator.isCompactOperator_sobolevL_sub`), which is how its
determinant line is oriented by transport from the complex orientation.

## Main definitions

* `TauCeti.SobolevSection.almostComplexStructure`: multiplication by `i` on Sobolev sections.
* `TauCeti.zeroOneSobolevSections.almostComplexStructure`: multiplication by `i` on Sobolev
  `(0,1)`-forms.

## Main results

* `TauCeti.FiniteBundleAtlas.chartZeroOrder_I_smul`: the zeroth-order term of a complex-linear
  real Cauchy–Riemann operator is complex linear on the chart image.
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

local instance instVectorBundleRealSobolevComplex : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V


variable (A : FiniteBundleAtlas ℂ M F V)

/-! ### Chart readings of multiplication by `i` -/

namespace FiniteBundleAtlas

omit [IsManifold 𝓘(ℂ) ∞ M] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [∀ x, Module ℝ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
/-- The trivializations of a complex vector bundle are complex linear: on the image of chart `i`,
the reading of `x ↦ i • s x` is `i` times the reading of `s`. -/
theorem coord_I_smul (i : Fin A.n) (s : ∀ x, V x) {y : ℂ} (hy : y ∈ A.image i) :
    A.coord i (fun x ↦ Complex.I • s x) y = Complex.I • A.coord i s y := by
  have h := A.dom_subset_baseSet i (A.symm_mem_dom hy)
  rw [coord_def, coord_def, ← (A.triv i).continuousLinearMapAt_apply_of_mem (R := ℂ) h,
    ← (A.triv i).continuousLinearMapAt_apply_of_mem (R := ℂ) h, map_smul]

omit [FiniteDimensional ℝ F] in
/-- The reading of the one-form `x ↦ i • θ x` in chart `i` is `i` times the reading of `θ`. -/
theorem coord_tangentHom_I_smul (i : Fin A.n) (θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x)
    (y : ℂ) :
    A.tangentHom.coord i (fun x ↦ Complex.I • θ x) y = Complex.I • A.tangentHom.coord i θ y := by
  rw [coord_tangentHom, coord_tangentHom]
  exact ContinuousLinearMap.inCoordinates_smul _ _

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}

/-- **The zeroth-order term of a complex-linear operator is complex linear.** On the image of
chart `i`, the zeroth-order term `Zᵢ` of a real Cauchy–Riemann operator commuting with
multiplication by `i` satisfies `Zᵢ (i • v) = i • Zᵢ v`: it is the reading of the operator on the
section reading as the constant `v`, and the section reading as `i • v` is `i` times it. -/
theorem chartZeroOrder_I_smul (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
    (hDc : IsComplexLinearOperator F D) {i : Fin A.n} {y : ℂ} (hy : y ∈ A.image i) (v : F) :
    A.chartZeroOrder D i y (Complex.I • v) = Complex.I • A.chartZeroOrder D i y v := by
  have hb := A.dom_subset_baseSet i (A.symm_mem_dom hy)
  -- Near the base point the section reading as `i • v` is `i` times the one reading as `v`.
  have hs : ∀ᶠ x in nhds ((A.chart i).symm y),
      (Complex.I • fun x ↦ (A.triv i).symm x v) x = (A.triv i).symm x (Complex.I • v) := by
    filter_upwards [(A.triv i).open_baseSet.mem_nhds hb] with x hx
    rw [Pi.smul_apply, ← (A.triv i).symmₗ_apply (R := ℂ) hx,
      ← (A.triv i).symmₗ_apply (R := ℂ) hx, map_smul]
  have hD' := hDc.complex_I_smul (σ := fun x ↦ (A.triv i).symm x v) (x := (A.chart i).symm y)
    (Manifold.mdifferentiableAt_symm_of_mem_baseSet v hb)
  rw [hD.apply_eq_of_eventuallyEq (Manifold.mdifferentiableAt_symm_of_mem_baseSet _ hb) hs] at hD'
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hy,
    A.chartZeroOrder_apply_eq_coord_tangentHom hD hy, coord_tangentHom, coord_tangentHom, hD',
    ContinuousLinearMap.inCoordinates_smul]

end FiniteBundleAtlas

/-! ### The complex structure of Sobolev sections -/

variable (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

namespace SobolevSection

omit [IsManifold 𝓘(ℂ) ∞ M] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)]

/-- Multiplication by `i` on the Sobolev sections of the complex vector bundle `V`: in every chart
it multiplies the chart data by `i` (`TauCeti.SobolevSection.chartValueL_complexStructureL_ae`). -/
def complexStructureL : SobolevSection A μ p k →L[ℝ] SobolevSection A μ p k :=
  SectionChartData.constMapL μ p k (Complex.I • ContinuousLinearMap.id ℝ F)
    (fun s x ↦ Complex.I • s x) fun i s y hy ↦ by
      rw [A.sectionChartData_coord_of_mem _ hy, A.sectionChartData_coord_of_mem _ hy]
      exact A.coord_I_smul i s hy

variable {A μ p k}

/-- In every chart, the chart data of `i • w` are `i` times the chart data of `w`. -/
theorem chartValueL_complexStructureL_ae (w : SobolevSection A μ p k) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p k i (complexStructureL A μ p k w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Complex.I • A.sectionChartData.chartValueL μ p k i w y :=
  SectionChartData.chartValueL_constMapL_ae μ p k _ w i

/-- If the chart data of `w` are the readings of a section `s`, the chart data of `i • w` are the
readings of `i • s`. -/
theorem chartValueL_complexStructureL_ae_coord {w : SobolevSection A μ p k} {i : Fin A.n}
    {s : ∀ x, V x}
    (hw : A.sectionChartData.chartValueL μ p k i w =ᵐ[μ.restrict (A.image i)] A.coord i s) :
    A.sectionChartData.chartValueL μ p k i (complexStructureL A μ p k w)
      =ᵐ[μ.restrict (A.image i)] A.coord i fun x ↦ Complex.I • s x := by
  filter_upwards [chartValueL_complexStructureL_ae w i, hw,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ hy
  rw [h₁, h₂, A.coord_I_smul i s hy]

/-- Multiplying a Sobolev section twice by `i` negates it. -/
@[simp]
theorem complexStructureL_complexStructureL (w : SobolevSection A μ p k) :
    complexStructureL A μ p k (complexStructureL A μ p k w) = -w := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_
  filter_upwards [chartValueL_complexStructureL_ae (complexStructureL A μ p k w) i,
    chartValueL_complexStructureL_ae w i,
    Lp.coeFn_neg (A.sectionChartData.chartValueL μ p k i w)] with y h₁ h₂ h₃
  rw [h₁, h₂, Submodule.coe_neg, map_neg, h₃, Pi.neg_apply, smul_smul, Complex.I_mul_I,
    neg_one_smul]

variable (A μ p k) in
/-- **The complex structure of Sobolev sections.** Multiplication by `i` in the fibres of the
complex vector bundle `V` is an almost complex structure on the Sobolev space `W^{k,p}(Σ, V)`. -/
def almostComplexStructure : AlmostComplexStructure (SobolevSection A μ p k) where
  toLinearMap := complexStructureL A μ p k
  square_neg := LinearMap.ext fun w ↦ complexStructureL_complexStructureL w

@[simp]
theorem almostComplexStructure_apply (w : SobolevSection A μ p k) :
    almostComplexStructure A μ p k w = complexStructureL A μ p k w :=
  (rfl)

/-- The complex structure of Sobolev sections is continuous. -/
theorem continuous_almostComplexStructure : Continuous (almostComplexStructure A μ p k) :=
  (complexStructureL A μ p k).continuous

end SobolevSection

/-! ### The complex structure of Sobolev `(0,1)`-forms -/

namespace zeroOneSobolevSections

/-- Multiplication by `i` in the fibres of `V` on the Sobolev `V`-valued one-forms, `η ↦ i • η`. -/
private def complexStructureEnd :
    SobolevSection A.tangentHom μ p k →L[ℝ] SobolevSection A.tangentHom μ p k :=
  SectionChartData.constMapL μ p k (Complex.I • ContinuousLinearMap.id ℝ (ℂ →L[ℝ] F))
    (fun θ x ↦ Complex.I • θ x) fun i θ y hy ↦ by
      rw [A.tangentHom.sectionChartData_coord_of_mem _ hy,
        A.tangentHom.sectionChartData_coord_of_mem _ hy]
      exact A.coord_tangentHom_I_smul i θ y

variable {A μ p k}

private theorem chartValueL_complexStructureEnd_ae (w : SobolevSection A.tangentHom μ p k)
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i (complexStructureEnd A μ p k w)
      =ᵐ[μ.restrict (A.tangentHom.sectionChartData.image i)] fun y ↦
        Complex.I • A.tangentHom.sectionChartData.chartValueL μ p k i w y :=
  SectionChartData.chartValueL_constMapL_ae μ p k _ w i

private theorem complexStructureEnd_mem {w : SobolevSection A.tangentHom μ p k}
    (hw : w ∈ zeroOneSobolevSections A μ p k) :
    complexStructureEnd A μ p k w ∈ zeroOneSobolevSections A μ p k := by
  refine mem_zeroOneSobolevSections_iff.2 fun i ↦ ?_
  filter_upwards [chartValueL_complexStructureEnd_ae w i, mem_zeroOneSobolevSections_iff.1 hw i]
    with y h₁ h₂ v
  rw [h₁, smul_apply, smul_apply, h₂ v, smul_neg]

variable (A μ p k) in
/-- Multiplication by `i` on the Sobolev `(0,1)`-forms with values in `V`: in every chart it
multiplies the chart data by `i` in the model fibre
(`TauCeti.zeroOneSobolevSections.chartValueL_complexStructureL_ae`). -/
def complexStructureL :
    zeroOneSobolevSections A μ p k →L[ℝ] zeroOneSobolevSections A μ p k :=
  ((complexStructureEnd A μ p k).comp (zeroOneSobolevSections A μ p k).subtypeL).codRestrict _
    fun w ↦ complexStructureEnd_mem w.property

/-- In every chart, the chart data of `i • η` are `i` times the chart data of `η`. -/
theorem chartValueL_complexStructureL_ae (w : zeroOneSobolevSections A μ p k) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        ((complexStructureL A μ p k w : SobolevSection A.tangentHom μ p k) :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Complex.I • A.tangentHom.sectionChartData.chartValueL μ p k i
          ((w : SobolevSection A.tangentHom μ p k) :
            A.tangentHom.sectionChartData.SobolevData μ p k) y :=
  (ae_image_tangentHom_iff A μ i).1
    (chartValueL_complexStructureEnd_ae (w : SobolevSection A.tangentHom μ p k) i)

/-- Multiplying a Sobolev `(0,1)`-form twice by `i` negates it. -/
@[simp]
theorem complexStructureL_complexStructureL (w : zeroOneSobolevSections A μ p k) :
    complexStructureL A μ p k (complexStructureL A μ p k w) = -w := by
  refine Subtype.ext (SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_)
  refine (ae_image_tangentHom_iff A μ i).2 ?_
  filter_upwards [chartValueL_complexStructureL_ae (complexStructureL A μ p k w) i,
    chartValueL_complexStructureL_ae w i,
    (ae_image_tangentHom_iff A μ i).1 (Lp.coeFn_neg (A.tangentHom.sectionChartData.chartValueL
      μ p k i ((w : SobolevSection A.tangentHom μ p k) :
        A.tangentHom.sectionChartData.SobolevData μ p k)))] with y h₁ h₂ h₃
  rw [h₁, h₂, Submodule.coe_neg, Submodule.coe_neg, map_neg, h₃, Pi.neg_apply, smul_smul,
    Complex.I_mul_I, neg_one_smul]

variable (A μ p k) in
/-- **The complex structure of Sobolev `(0,1)`-forms.** Multiplication by `i` in the fibres of the
complex vector bundle `V`, `η ↦ i • η`, is an almost complex structure on the Sobolev space
`W^{k,p}(Σ, Λ^{0,1} ⊗ V)`. -/
def almostComplexStructure : AlmostComplexStructure (zeroOneSobolevSections A μ p k) where
  toLinearMap := complexStructureL A μ p k
  square_neg := LinearMap.ext fun w ↦ complexStructureL_complexStructureL w

@[simp]
theorem almostComplexStructure_apply (w : zeroOneSobolevSections A μ p k) :
    almostComplexStructure A μ p k w = complexStructureL A μ p k w :=
  (rfl)

/-- The complex structure of Sobolev `(0,1)`-forms is continuous. -/
theorem continuous_almostComplexStructure : Continuous (almostComplexStructure A μ p k) :=
  (complexStructureL A μ p k).continuous

end zeroOneSobolevSections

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
on Sobolev `(0,1)`-forms. In chart `i` the realization is `∂bar uᵢ + Zᵢ uᵢ`; the weak derivative of
`i • uᵢ` is `i` times that of `uᵢ`, the complex antilinear part commutes with multiplication by `i`
in the target, and the zeroth-order term `Zᵢ` is complex linear
(`TauCeti.FiniteBundleAtlas.chartZeroOrder_I_smul`). -/
theorem isComplexLinearMap_sobolevL (hDc : IsComplexLinearOperator F D) :
    IsComplexLinearMap (SobolevSection.almostComplexStructure A μ p 1)
      (zeroOneSobolevSections.almostComplexStructure A μ p 0)
      (hD.sobolevL A hDs μ p : SobolevSection A μ p 1 →ₗ[ℝ] zeroOneSobolevSections A μ p 0) := by
  refine (isComplexLinearMap_iff_apply _ _ _).2 fun w ↦ ?_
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
