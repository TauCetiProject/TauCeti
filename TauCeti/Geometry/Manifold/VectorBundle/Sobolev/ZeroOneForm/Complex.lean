/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Exponent
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Atlas
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-!
# The complex structure of Sobolev `(0,1)`-forms

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, with a finite bundle atlas `A`. The Sobolev space
`TauCeti.zeroOneSobolevSections A μ p k` of `(0,1)`-forms with values in `V` is a real Banach
space. Multiplication by `i` in the fibres of `V`, `η ↦ (v ↦ i • η v)`, sends `(0,1)`-forms to
`(0,1)`-forms and makes it a complex vector space. This file constructs this complex structure as an
almost complex structure `TauCeti.zeroOneSobolevSections.almostComplexStructure A μ p k`
(`TauCeti.AlmostComplexStructure`).

In every chart it acts on the chart data by multiplication by `i` in the model fibre `F`
(`TauCeti.zeroOneSobolevSections.chartValueL_complexStructureL_ae`): it is the constant fibre map
`TauCeti.SectionChartData.constMapL` of the reading
`TauCeti.FiniteBundleAtlas.coord_tangentHom_smul`. It commutes with lowering the exponent
(`TauCeti.zeroOneSobolevSections.zeroOneOfExponentLEL_complexStructureL`). It does not depend on
the atlas: the change of atlas `TauCeti.zeroOneChangeAtlas`, the identity on the underlying forms,
commutes with it (`TauCeti.zeroOneChangeAtlas_almostComplexStructure`).

The scalar action of a complex number `c` is `η ↦ re c • η + im c • (i • η)`
(`TauCeti.zeroOneSobolevSections.complexSMulL`), an isomorphism for `c ≠ 0`
(`TauCeti.zeroOneSobolevSections.complexSMulEquiv`); it multiplies representing one-forms by `c`
(`TauCeti.zeroOneSobolevSections.represents_complexSMulL`). The pullback of a `(0,1)`-form along a
holomorphic map with constant derivative `a`, such as a dilation of tori, is `conj a` times its
precomposition.

## Main definitions

* `TauCeti.zeroOneSobolevSections.almostComplexStructure`: multiplication by `i` on Sobolev
  `(0,1)`-forms.
* `TauCeti.zeroOneSobolevSections.complexSMulL`: multiplication by a complex number on Sobolev
  `(0,1)`-forms.

## Main results

* `TauCeti.zeroOneChangeAtlas_almostComplexStructure`: the change of atlas of `(0,1)`-forms is
  complex linear.
-/

public section

noncomputable section

open Bundle MeasureTheory
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealZeroOneFormComplex : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable (A : FiniteBundleAtlas ℂ M F V)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

namespace zeroOneSobolevSections

/-- Multiplication by `i` in the fibres of `V` on the Sobolev `V`-valued one-forms, `η ↦ i • η`. -/
private def complexStructureEnd :
    SobolevSection A.tangentHom μ p k →L[ℝ] SobolevSection A.tangentHom μ p k :=
  SectionChartData.constMapL μ p k (Complex.I • ContinuousLinearMap.id ℝ (ℂ →L[ℝ] F))
    (fun θ x ↦ Complex.I • θ x) fun i θ y hy ↦ by
      rw [A.tangentHom.sectionChartData_coord_of_mem _ hy,
        A.tangentHom.sectionChartData_coord_of_mem _ hy]
      exact A.coord_tangentHom_smul i Complex.I θ y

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

/-- If the chart data of a Sobolev `(0,1)`-form `w` are the readings of a one-form `θ`, those of
`i • w` are the readings of `i • θ`. -/
theorem chartValueL_complexStructureL_ae_coord {w : zeroOneSobolevSections A μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x} {i : Fin A.n}
    (hθ : A.tangentHom.sectionChartData.chartValueL μ p k i
      ((w : SobolevSection A.tangentHom μ p k) : A.tangentHom.sectionChartData.SobolevData μ p k)
        =ᵐ[μ.restrict (A.tangentHom.image i)] A.tangentHom.coord i θ) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
      ((complexStructureL A μ p k w : SobolevSection A.tangentHom μ p k) :
        A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.tangentHom.image i)] A.tangentHom.coord i (Complex.I • θ) := by
  rw [A.image_tangentHom] at hθ ⊢
  filter_upwards [chartValueL_complexStructureL_ae w i, hθ] with y h₁ h₂
  rw [h₁, h₂, A.coord_tangentHom_smul]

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

/-- **Lowering the exponent commutes with multiplication by `i`.** For `p ≤ q`, the `W^{k,p}`
copy of the `(0,1)`-form `i • η` is `i` times the `W^{k,p}` copy of `η`. -/
theorem zeroOneOfExponentLEL_complexStructureL {q : ℝ≥0∞} [Fact (1 ≤ q)] (hpq : p ≤ q)
    (w : zeroOneSobolevSections A μ q k) :
    zeroOneOfExponentLEL A μ k hpq (complexStructureL A μ q k w) =
      complexStructureL A μ p k (zeroOneOfExponentLEL A μ k hpq w) := by
  refine Subtype.ext (SectionChartData.eq_of_chartValueL_ae_eq fun i ↦
    (ae_image_tangentHom_iff A μ i).2 ?_)
  filter_upwards [chartValueL_complexStructureL_ae w i,
    chartValueL_complexStructureL_ae (zeroOneOfExponentLEL A μ k hpq w) i] with y h₁ h₂
  rw [coe_zeroOneOfExponentLEL, SectionChartData.coeFn_chartValueL_ofExponentLEL, h₁, h₂,
    coe_zeroOneOfExponentLEL, SectionChartData.coeFn_chartValueL_ofExponentLEL]

/-! ### Multiplication by a complex number -/

variable (A μ p k) in
/-- **Multiplication by a complex number** `c` on the Sobolev `(0,1)`-forms with values in `V`,
`η ↦ c • η = re c • η + im c • (i • η)`, the scalar action of the complex structure
`TauCeti.zeroOneSobolevSections.almostComplexStructure`. If `θ` represents `η`, then `c • θ`
represents `c • η` (`TauCeti.zeroOneSobolevSections.represents_complexSMulL`). -/
def complexSMulL (c : ℂ) :
    zeroOneSobolevSections A μ p k →L[ℝ] zeroOneSobolevSections A μ p k :=
  c.re • ContinuousLinearMap.id ℝ _ + c.im • complexStructureL A μ p k

theorem complexSMulL_apply (c : ℂ) (w : zeroOneSobolevSections A μ p k) :
    complexSMulL A μ p k c w = c.re • w + c.im • complexStructureL A μ p k w :=
  (rfl)

/-- **The complex multiple of a representative.** If the one-form `θ` represents the Sobolev
`(0,1)`-form `w`, then `c • θ` represents `c • w`. -/
theorem represents_complexSMulL (c : ℂ) {w : zeroOneSobolevSections A μ p k}
    {θ : ∀ x, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hθ : (w : SobolevSection A.tangentHom μ p k).Represents θ) :
    (complexSMulL A μ p k c w : SobolevSection A.tangentHom μ p k).Represents (c • θ) := by
  have hJ : ((complexStructureL A μ p k w : zeroOneSobolevSections A μ p k) :
      SobolevSection A.tangentHom μ p k).Represents (Complex.I • θ) :=
    fun i ↦ chartValueL_complexStructureL_ae_coord (hθ i)
  have h := (hθ.smul c.re).add (hJ.smul c.im)
  rw [complexSMulL_apply, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul]
  convert h using 1
  funext x
  ext v
  conv_lhs => rw [← Complex.re_add_im c]
  simp

/-- Multiplication by a complex number commutes with multiplication by `i`. -/
theorem complexSMulL_complexStructureL (c : ℂ) (w : zeroOneSobolevSections A μ p k) :
    complexSMulL A μ p k c (complexStructureL A μ p k w) =
      complexStructureL A μ p k (complexSMulL A μ p k c w) := by
  simp only [complexSMulL_apply, map_add, map_smul]

/-- Multiplication by `1` is the identity. -/
@[simp]
theorem complexSMulL_one : complexSMulL A μ p k 1 = ContinuousLinearMap.id ℝ _ := by
  ext1 w
  simp [complexSMulL_apply]

/-- Multiplications by complex numbers compose as their product. -/
theorem complexSMulL_complexSMulL (c d : ℂ) (w : zeroOneSobolevSections A μ p k) :
    complexSMulL A μ p k c (complexSMulL A μ p k d w) = complexSMulL A μ p k (c * d) w := by
  simp only [complexSMulL_apply, map_add, map_smul, complexStructureL_complexStructureL,
    Complex.mul_re, Complex.mul_im]
  module

variable (A μ p k) in
/-- **Multiplication by a nonzero complex number** as an isomorphism of the Sobolev
`(0,1)`-forms, with inverse the multiplication by `c⁻¹`. -/
def complexSMulEquiv {c : ℂ} (hc : c ≠ 0) :
    zeroOneSobolevSections A μ p k ≃L[ℝ] zeroOneSobolevSections A μ p k :=
  .ofContinuousLinearMap (complexSMulL A μ p k c) (complexSMulL A μ p k c⁻¹)
    (ContinuousLinearMap.ext fun w ↦ by simp [complexSMulL_complexSMulL, mul_inv_cancel₀ hc])
    (ContinuousLinearMap.ext fun w ↦ by simp [complexSMulL_complexSMulL, inv_mul_cancel₀ hc])

@[simp]
theorem coe_complexSMulEquiv {c : ℂ} (hc : c ≠ 0) :
    ⇑(complexSMulEquiv A μ p k hc) = complexSMulL A μ p k c :=
  ContinuousLinearEquiv.coe_ofContinuousLinearMap _ _ _ _

end zeroOneSobolevSections

/-! ### Independence of the atlas -/

section Atlas

variable {A A' : FiniteBundleAtlas ℂ M F V} {μ p k}

/-- **The change of atlas of `(0,1)`-forms is complex linear.** Changing the finite bundle atlas of
a Sobolev `(0,1)`-form (`TauCeti.zeroOneChangeAtlas`) commutes with multiplication by `i`. -/
theorem zeroOneChangeAtlas_almostComplexStructure
    (h : SobolevSection.TransfersTo A.tangentHom A'.tangentHom μ p k)
    (w : zeroOneSobolevSections A μ p k) :
    zeroOneChangeAtlas h (zeroOneSobolevSections.almostComplexStructure A μ p k w) =
      zeroOneSobolevSections.almostComplexStructure A' μ p k (zeroOneChangeAtlas h w) := by
  rw [zeroOneSobolevSections.almostComplexStructure_apply,
    zeroOneSobolevSections.almostComplexStructure_apply]
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord (w : SobolevSection A.tangentHom μ p k)
  have hθ' (i' : Fin A'.n) := SobolevSection.chartValueL_changeAtlas_ae h hθ i'
  simp only [← coe_zeroOneChangeAtlas_apply] at hθ'
  refine Subtype.ext ?_
  rw [coe_zeroOneChangeAtlas_apply]
  exact SobolevSection.changeAtlas_eq_of_ae_eq_coord h
    (fun i ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ i))
    fun i' ↦ zeroOneSobolevSections.chartValueL_complexStructureL_ae_coord (hθ' i')

end Atlas

end TauCeti
