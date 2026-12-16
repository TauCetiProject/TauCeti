/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.ZeroOne.Adjoint
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Module
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
import TauCeti.Analysis.Complex.Wirtinger.IteratedFDeriv
import TauCeti.Analysis.Sobolev.Wkp.SmoothCoefficients
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Density

/-!
# Sobolev realization of the formal adjoint of a real Cauchy–Riemann operator

On a compact complex curve with a conformal metric, fix a finite atlas of a complex vector
bundle with a smooth real metric. Let `D` be a smooth real Cauchy–Riemann operator and `cov`
an auxiliary smooth connection on the bundle. The operator `hD.formalAdjoint cov` extends to a
bounded real-linear map from `W^{1,q}` forms of type `(0,1)` to `L^q` sections for `1 ≤ q < ∞`.
When the fibre metric is Hermitian and `cov` preserves it, `hD.formalAdjoint cov` is the formal
adjoint of `D` on smooth forms
(`TauCeti.IsRealCauchyRiemannOperator.integral_inner_formalAdjoint`) and does not depend on `cov`
(`TauCeti.IsRealCauchyRiemannOperator.formalAdjoint_eq_of_isMetricCompatible`).
In each chart of a finite bundle atlas the operator is given by the classical chart formula,
with the weak derivative replacing the classical derivative. The coefficients are smooth near
the compact closure of the chart image. Smooth forms have compatible images in these charts,
so density and closedness of the space of compatible tuples give a global realization.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.formalAdjointSobolevL`: the bounded realization.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.chartValueL_formalAdjointSobolevL_ae`:
  the weak chart formula.
* `TauCeti.IsRealCauchyRiemannOperator.formalAdjointSobolevL_ofContMDiffSection`: agreement with the
  formal adjoint on smooth forms.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1, the formal adjoint after Lemma C.1.9.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open ContinuousLinearMap (apply compL)
open scoped Manifold ContDiff ENNReal RealInnerProductSpace TauCeti.ComplexManifold

namespace TauCeti.IsRealCauchyRiemannOperator

open FiniteBundleAtlas SmoothAlmostComplexStructure

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevAdjoint : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [RiemannianBundle V] [RiemannianBundle (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ ℂ (fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V]
  [∀ x, ContinuousSMul ℂ (V x)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (cov : _root_.CovariantDerivative 𝓘(ℝ, ℂ) F V)
  [_root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (hJ : ∀ x (u v : TangentSpace 𝓘(ℝ, ℂ) x),
    ⟪ofComplexManifold ℂ M x u, ofComplexManifold ℂ M x v⟫ = ⟪u, v⟫)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- Twice the complex-linear part of the derivative of the evaluation of a one-form at `1`,
read at the vector `1`. -/
private def derivativeAtOneL : (ℂ →L[ℝ] ℂ →L[ℝ] F) →L[ℝ] F :=
  (2 : ℝ) • wirtingerOne.comp
    ((compL ℝ ℂ (ℂ →L[ℝ] F) F) (apply ℝ F (1 : ℂ)))

omit [FiniteDimensional ℝ F] in
private theorem derivativeAtOneL_apply (X : ℂ →L[ℝ] ℂ →L[ℝ] F) :
    derivativeAtOneL X = X 1 1 - Complex.I • X Complex.I 1 := by
  simp only [derivativeAtOneL, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, wirtingerOne_apply, ContinuousLinearMap.apply_apply,
    smul_eq_mul, mul_one]
  rw [← algebraMap_smul ℂ (2 : ℝ), smul_smul]
  norm_num

/-- The operator-norm group on `ℂ →L[ℝ] ℂ →L[ℝ] F`, supplied once here because synthesizing it
exceeds the default instance budget. -/
local instance instNormedAddCommGroupCLMCLMAdjoint : NormedAddCommGroup (ℂ →L[ℝ] ℂ →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup (σ₁₂ := RingHom.id ℝ)

/-- The `j`th coordinate of `derivativeAtOneL`. -/
private def derivCoordAtOneL (j : Fin (finrank ℝ F)) : (ℂ →L[ℝ] ℂ →L[ℝ] F) →L[ℝ] ℝ :=
  ((finBasis ℝ F).coord j).toContinuousLinearMap.comp derivativeAtOneL

private theorem derivCoordAtOneL_apply (j : Fin (finrank ℝ F)) (X : ℂ →L[ℝ] ℂ →L[ℝ] F) :
    derivCoordAtOneL j X = (finBasis ℝ F).repr (X 1 1 - Complex.I • X Complex.I 1) j := by
  simp only [derivCoordAtOneL, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', derivativeAtOneL_apply, Basis.coord_apply]

include hDs in
private theorem contDiffOn_adjointZerothOrder (i : Fin A.n) :
    ContDiffOn ℝ ∞
      (fun y ↦ (A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y).comp (apply ℝ F (1 : ℂ)))
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.tangentHom.triv i).baseSet) := by
  have hK := A.contDiffOn_chartZeroOneZeroOrder i hD cov isOpen_univ hDs
  rw [inter_univ] at hK
  exact hK.clm_comp contDiffOn_const

omit [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F]
  [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [VectorBundle ℂ F V]
  [RiemannianBundle V] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V] [∀ x, ContinuousSMul ℂ (V x)] in
private theorem contDiffOn_inv_chartConformalFactor (i : Fin A.n) :
    ContDiffOn ℝ ∞ (fun y ↦ (A.chartConformalFactor i y)⁻¹) (A.chart i).target :=
  (A.contDiffOn_chartConformalFactor i).inv fun _ hy ↦ (A.chartConformalFactor_pos i hy).ne'

/-- Multiplication by the zeroth-order coefficient, composed with evaluation at `1`. -/
private def adjointZerothMultiplierL (i : Fin A.n) :
    (Fin (finrank ℝ (ℂ →L[ℝ] F)) → Wkp μ (A.tangentHom.sectionChartData.image i) q 0) →L[ℝ]
      (Fin (finrank ℝ F) → Wkp μ (A.tangentHom.sectionChartData.image i) q 0) :=
  Wkp.contDiffOnCLMApplyL (Omega := A.tangentHom.sectionChartData.image i)
    ((A.chart i).isOpen_inter_preimage_symm (A.tangentHom.triv i).open_baseSet).uniqueDiffOn
    (A.tangentHom.isCompact_closure_image i)
    (A.tangentHom.closure_image_subset_target_inter_preimage_baseSet i)
    0 (finBasis ℝ (ℂ →L[ℝ] F)) (finBasis ℝ F)
    (contDiffOn_adjointZerothOrder A hD cov hDs i)

/-- The zeroth-order components of the adjoint, on the chart image for one-forms. -/
private def adjointZerothOrderL (i : Fin A.n) :
    A.tangentHom.sectionChartData.SobolevData μ q 1 →L[ℝ]
      (Fin (finrank ℝ F) → Wkp μ (A.tangentHom.sectionChartData.image i) q 0) :=
  (adjointZerothMultiplierL A hD cov hDs μ q i).comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun j : Fin A.tangentHom.sectionChartData.n ↦
      ∀ _ : Fin (finrank ℝ (ℂ →L[ℝ] F)), Wkp μ (A.tangentHom.sectionChartData.image j) q 0) i).comp
      (SectionChartData.SobolevData.mapL fun _ ↦ Wkp.lowerOrderL 0))

/-- The `j`th coordinate of the first-order part of the adjoint before multiplication by the
inverse conformal factor. -/
private def adjointDerivCoordL (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    A.tangentHom.sectionChartData.SobolevData μ q 1 →L[ℝ]
      Lp ℝ q (μ.restrict (A.tangentHom.sectionChartData.image i)) :=
  ((derivCoordAtOneL j).compLpL q _).comp (A.tangentHom.sectionChartData.chartDerivL μ q i)

/-- The `j`th component of the first-order term, including the inverse conformal factor. -/
private def adjointFirstOrderL (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    A.tangentHom.sectionChartData.SobolevData μ q 1 →L[ℝ]
      Wkp μ (A.tangentHom.sectionChartData.image i) q 0 :=
  (Wkp.contDiffOnSMulL (Omega := A.tangentHom.sectionChartData.image i)
    (A.chart i).open_target.uniqueDiffOn
    (A.tangentHom.isCompact_closure_image i)
    ((A.tangentHom.closure_image_subset_target_inter_preimage_baseSet i).trans inter_subset_left)
    0 (contDiffOn_inv_chartConformalFactor A i)).comp (adjointDerivCoordL A μ q i j)

/-- The `j`th component of the chart formula of the adjoint, on the chart image for one-forms. -/
private def adjointChartL (i : Fin A.n) (j : Fin (finrank ℝ F)) :
    A.tangentHom.sectionChartData.SobolevData μ q 1 →L[ℝ]
      Wkp μ (A.tangentHom.sectionChartData.image i) q 0 :=
  (ContinuousLinearMap.proj j).comp (adjointZerothOrderL A hD cov hDs μ q i) -
    adjointFirstOrderL A μ q i j

private theorem value_adjointZerothMultiplierL_ae (i : Fin A.n)
    (u : Fin (finrank ℝ (ℂ →L[ℝ] F)) → Wkp μ (A.tangentHom.sectionChartData.image i) q 0)
    (j : Fin (finrank ℝ F)) :
    (Wkp.value 0 (adjointZerothMultiplierL A hD cov hDs μ q i u j) : ℂ → ℝ)
      =ᵐ[μ.restrict (A.tangentHom.sectionChartData.image i)] fun y ↦
        (finBasis ℝ F).repr (A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y
          ((∑ l, Wkp.value 0 (u l) y • finBasis ℝ (ℂ →L[ℝ] F) l) 1)) j := by
  simpa only [adjointZerothMultiplierL, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply] using
    Wkp.value_contDiffOnCLMApplyL_ae (mu := μ) (p := q)
      (Omega := A.tangentHom.sectionChartData.image i)
      ((A.chart i).isOpen_inter_preimage_symm (A.tangentHom.triv i).open_baseSet).uniqueDiffOn
      (A.tangentHom.isCompact_closure_image i)
      (A.tangentHom.closure_image_subset_target_inter_preimage_baseSet i)
      0 (finBasis ℝ (ℂ →L[ℝ] F)) (finBasis ℝ F)
      (contDiffOn_adjointZerothOrder A hD cov hDs i) u j

private theorem value_adjointZerothOrderL_ae (i : Fin A.n) (j : Fin (finrank ℝ F))
    (w : A.tangentHom.sectionChartData.SobolevData μ q 1) :
    (Wkp.value 0 (adjointZerothOrderL A hD cov hDs μ q i w j) : ℂ → ℝ)
      =ᵐ[μ.restrict (A.tangentHom.sectionChartData.image i)] fun y ↦
        (finBasis ℝ F).repr (A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y
          (A.tangentHom.sectionChartData.chartValueL μ q 1 i w y 1)) j := by
  let C := A.tangentHom.sectionChartData
  have hinput :
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun a : Fin C.n ↦
        ∀ _ : Fin (finrank ℝ (ℂ →L[ℝ] F)), Wkp μ (C.image a) q 0) i)
          (SectionChartData.SobolevData.mapL (fun _ ↦ Wkp.lowerOrderL 0) w) =
        fun c ↦ Wkp.lowerOrderL 0 (w i c) := by
    have hproj := ContinuousLinearMap.proj_apply (R := ℝ)
      (φ := fun a : Fin C.n ↦
        ∀ _ : Fin (finrank ℝ (ℂ →L[ℝ] F)), Wkp μ (C.image a) q 0) i
      (SectionChartData.SobolevData.mapL (fun _ ↦ Wkp.lowerOrderL 0) w)
    exact hproj.trans (funext fun c ↦ SectionChartData.SobolevData.mapL_apply _ w i c)
  have hz : adjointZerothOrderL A hD cov hDs μ q i w =
      adjointZerothMultiplierL A hD cov hDs μ q i fun c ↦ Wkp.lowerOrderL 0 (w i c) := by
    rw [adjointZerothOrderL, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hinput]
  rw [hz]
  filter_upwards [value_adjointZerothMultiplierL_ae A hD cov hDs μ q i _ j,
    C.chartValueL_apply_ae μ q 0 i (fun a c ↦ Wkp.lowerOrderL 0 (w a c))] with y hy hv
  rw [hy, ← hv, C.chartValueL_lowerOrderL μ q 0 i w]

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) ∞ F V] [RiemannianBundle V] in
private theorem value_adjointFirstOrderL_ae (i : Fin A.n) (j : Fin (finrank ℝ F))
    (w : A.tangentHom.sectionChartData.SobolevData μ q 1) :
    (Wkp.value 0 (adjointFirstOrderL A μ q i j w) : ℂ → ℝ)
      =ᵐ[μ.restrict (A.tangentHom.sectionChartData.image i)] fun y ↦
        (finBasis ℝ F).repr ((A.chartConformalFactor i y)⁻¹ •
          (A.tangentHom.sectionChartData.chartDerivL μ q i w y 1 1 -
            Complex.I • A.tangentHom.sectionChartData.chartDerivL μ q i w y Complex.I 1)) j := by
  refine (Wkp.value_contDiffOnSMulL_ae (Omega := A.tangentHom.sectionChartData.image i)
    (A.chart i).open_target.uniqueDiffOn
    (A.tangentHom.isCompact_closure_image i)
    ((A.tangentHom.closure_image_subset_target_inter_preimage_baseSet i).trans inter_subset_left)
    0 (contDiffOn_inv_chartConformalFactor A i) (adjointDerivCoordL A μ q i j w)).trans ?_
  have heval : (adjointDerivCoordL A μ q i j w : ℂ → ℝ)
      =ᵐ[μ.restrict (A.tangentHom.sectionChartData.image i)] fun y ↦
        derivCoordAtOneL j (A.tangentHom.sectionChartData.chartDerivL μ q i w y) := by
    have h := ContinuousLinearMap.coeFn_compLpL (p := q)
      (μ := μ.restrict (A.tangentHom.sectionChartData.image i)) (derivCoordAtOneL j)
      (A.tangentHom.sectionChartData.chartDerivL μ q i w)
    simpa only [adjointDerivCoordL, ContinuousLinearMap.comp_apply] using h
  filter_upwards [heval] with y hy
  rw [Wkp.value_zero, hy, derivCoordAtOneL_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

private theorem value_adjointChartL_ae (i : Fin A.n) (j : Fin (finrank ℝ F))
    (w : A.tangentHom.sectionChartData.SobolevData μ q 1) :
    (Wkp.value 0 (adjointChartL A hD cov hDs μ q i j w) : ℂ → ℝ)
      =ᵐ[μ.restrict (A.tangentHom.sectionChartData.image i)] fun y ↦
        (finBasis ℝ F).repr
          (A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y
            (A.tangentHom.sectionChartData.chartValueL μ q 1 i w y 1) -
              (A.chartConformalFactor i y)⁻¹ •
                (A.tangentHom.sectionChartData.chartDerivL μ q i w y 1 1 -
                  Complex.I •
                    A.tangentHom.sectionChartData.chartDerivL μ q i w y Complex.I 1)) j := by
  refine (Wkp.value_sub_ae 0 (adjointZerothOrderL A hD cov hDs μ q i w j)
    (adjointFirstOrderL A μ q i j w)).trans ?_
  filter_upwards [value_adjointZerothOrderL_ae A hD cov hDs μ q i j w,
    value_adjointFirstOrderL_ae A μ q i j w] with y hz hd
  simp only [Pi.sub_apply, hz, hd, map_sub, Finsupp.sub_apply]

/-- The adjoint of a Sobolev `(0,1)`-form, as a tuple of chart data. -/
private def adjointDataL : zeroOneSobolevSections A μ q 1 →L[ℝ]
    A.sectionChartData.SobolevData μ q 0 :=
  (ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
    (Wkp.restrictL (sectionChartData_image_tangentHom A i).ge 0).comp
      (adjointChartL A hD cov hDs μ q i j)).comp
    ((A.tangentHom.sectionChartData.sobolevSections μ q 1).subtypeL.comp
      (zeroOneSobolevSections A μ q 1).subtypeL)

/-- The `(i, j)` component of `adjointDataL` is the restriction of `adjointChartL` to the chart
image. -/
private theorem adjointDataL_apply (w : zeroOneSobolevSections A μ q 1) (i : Fin A.n)
    (j : Fin (finrank ℝ F)) :
    adjointDataL A hD cov hDs μ q w i j =
      Wkp.restrictL (sectionChartData_image_tangentHom A i).ge 0
        (adjointChartL A hD cov hDs μ q i j w.val.val) :=
  rfl

private theorem chartValueL_adjointDataL_ae (i : Fin A.n) (w : zeroOneSobolevSections A μ q 1) :
    A.sectionChartData.chartValueL μ q 0 i (adjointDataL A hD cov hDs μ q w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y
          (A.tangentHom.sectionChartData.chartValueL μ q 1 i w.val.val y 1) -
            (A.chartConformalFactor i y)⁻¹ •
              (A.tangentHom.sectionChartData.chartDerivL μ q i w.val.val y 1 1 -
                Complex.I •
                  A.tangentHom.sectionChartData.chartDerivL μ q i w.val.val y Complex.I 1) := by
  have h := A.sectionChartData.chartValueL_apply_ae μ q 0 i (adjointDataL A hD cov hDs μ q w)
  have hres := ae_all_iff.2 fun j ↦ Wkp.value_restrictL_ae
    (sectionChartData_image_tangentHom A i).ge 0
    (adjointChartL A hD cov hDs μ q i j w.val.val)
  have hval := (ae_image_tangentHom_iff A μ i).1 <|
    ae_all_iff.2 fun j ↦ value_adjointChartL_ae A hD cov hDs μ q i j w.val.val
  filter_upwards [h, hres, hval] with y hy hres hy'
  rw [hy]
  calc
    _ = ∑ j, (finBasis ℝ F).repr _ j • finBasis ℝ F j := by
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (· • _) ?_
      rw [adjointDataL_apply]
      exact (hres j).trans (hy' j)
    _ = _ := (finBasis ℝ F).sum_repr _

include hJ in
private theorem chartValueL_adjointDataL_ofContMDiffSection_ae
    (η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯)
    (hη : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x))
    (w : zeroOneSobolevSections A μ q 1)
    (hw : w.val = SobolevSection.ofContMDiffSection A.tangentHom μ q 1
      (ContMDiffSection.ofLE ENat.LEInfty.out η)) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ q 0 i (adjointDataL A hD cov hDs μ q w)
      =ᵐ[μ.restrict (A.image i)] A.coord i (hD.formalAdjoint cov η) := by
  have hcoord : A.tangentHom.sectionChartData.chartValueL μ q 1 i w.val.val
      =ᵐ[μ.restrict (A.tangentHom.image i)] A.tangentHom.coord i η := by
    rw [show w.val.val = (SobolevSection.ofContMDiffSection A.tangentHom μ q 1
      (ContMDiffSection.ofLE ENat.LEInfty.out η)).val from congrArg Subtype.val hw]
    simpa only [ContMDiffSection.coe_ofLE] using
      SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom μ q 1
        (ContMDiffSection.ofLE ENat.LEInfty.out η) i
  have hU := (A.chart i).isOpen_inter_preimage_symm (A.tangentHom.triv i).open_baseSet
  have hsubset := A.tangentHom.image_subset_target_inter_preimage_baseSet i
  have hc := A.tangentHom.contDiffOn_coord η.contMDiff i
  have hc₁ : ContDiffOn ℝ 1 (A.tangentHom.coord i η) (A.tangentHom.image i) :=
    (hc.mono hsubset).of_le (by simp)
  have hderiv := (A.tangentHom.sectionChartData.hasWeakFDerivOn_chartValueL μ q i w.val.val).ae_eq
    ((hc₁.hasWeakFDerivOn_fderiv (μ := μ) (Ω := A.tangentHom.image i)).congr_ae hcoord.symm)
  refine (chartValueL_adjointDataL_ae A hD cov hDs μ q i w).trans ?_
  apply (ae_image_tangentHom_iff A μ i).1
  filter_upwards [hcoord, hderiv, ae_restrict_mem (A.tangentHom.image i).isOpen.measurableSet]
    with y hycoord hyderiv hy
  have hd := (hc.contDiffAt (hU.mem_nhds (hsubset hy))).differentiableAt (by simp)
  have he : fderiv ℝ (fun z ↦ A.tangentHom.coord i η z 1) y =
      (apply ℝ F (1 : ℂ)).comp (fderiv ℝ (A.tangentHom.coord i η) y) :=
    ((apply ℝ F (1 : ℂ)).hasFDerivAt.comp y hd.hasFDerivAt).fderiv
  have hr : DifferentiableAt ℝ (fun z ↦ A.tangentHom.coord i η z 1) y :=
    hd.clm_apply (differentiableAt_const _)
  rw [hycoord, hyderiv, A.coord_formalAdjoint_eq i hD cov (hsubset hy) (hJ _)
    (Filter.Eventually.of_forall hη) hr, he]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]

/-- The bounded Sobolev realization of `hD.formalAdjoint cov` for an auxiliary smooth connection
`cov`, from order-one `(0,1)`-forms to order-zero sections, for every finite exponent `q ≥ 1`.
For a Hermitian fibre metric and a metric connection this realizes the formal adjoint of `D`. -/
def formalAdjointSobolevL (hq : q ≠ ⊤) :
    zeroOneSobolevSections A μ q 1 →L[ℝ] SobolevSection A μ q 0 :=
  (adjointDataL A hD cov hDs μ q).codRestrict
    (A.sectionChartData.sobolevSections μ q 0) fun w ↦ by
      have := A.t2Space
      have hdense := dense_ofContMDiffSection_zeroOneSobolevSections A μ (p := q) 1 hq
      have hclosed := (SectionChartData.isClosed_sobolevSections (μ := μ) (p := q) (k := 0)
        (A.aeTransition_sectionChartData μ)).preimage
          (adjointDataL A hD cov hDs μ q).continuous
      apply closure_minimal (t := (adjointDataL A hD cov hDs μ q) ⁻¹'
        A.sectionChartData.sobolevSections μ q 0) _ hclosed (hdense w)
      rintro u ⟨η, hη, hu⟩
      exact (A.sectionChartData.mem_sobolevSections_iff μ q 0).2
        ⟨hD.formalAdjoint cov η, fun i ↦
          (chartValueL_adjointDataL_ofContMDiffSection_ae A hD cov hDs hJ μ q η hη u hu i).trans
            (A.sectionChartData_coord_ae_eq μ i _).symm⟩

/-- **The weak chart formula.** The chart reading of the Sobolev adjoint is given almost everywhere
by the classical formula with the weak derivative of the one-form reading. -/
theorem chartValueL_formalAdjointSobolevL_ae (hq : q ≠ ⊤) (i : Fin A.n)
    (w : zeroOneSobolevSections A μ q 1) :
    A.sectionChartData.chartValueL μ q 0 i (hD.formalAdjointSobolevL A cov hDs hJ μ q hq w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        A.chartZeroOneZeroOrder i (hD.formalAdjoint cov) y
          (A.tangentHom.sectionChartData.chartValueL μ q 1 i w.val.val y 1) -
            (A.chartConformalFactor i y)⁻¹ •
              (A.tangentHom.sectionChartData.chartDerivL μ q i w.val.val y 1 1 -
                Complex.I •
                  A.tangentHom.sectionChartData.chartDerivL μ q i w.val.val y Complex.I 1) := by
  rw [formalAdjointSobolevL, ContinuousLinearMap.coe_codRestrict_apply]
  exact chartValueL_adjointDataL_ae A hD cov hDs μ q i w

/-- **Agreement on smooth forms.** The Sobolev adjoint applied to a smooth `(0,1)`-form gives
the order-zero Sobolev section of its classical formal adjoint. -/
theorem formalAdjointSobolevL_ofContMDiffSection (hq : q ≠ ⊤)
    (η : Cₛ^∞⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F, fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯)
    (hη : ∀ x, (ofComplexManifold ℂ M).IsZeroOneForm (η x)) :
    hD.formalAdjointSobolevL A cov hDs hJ μ q hq
      ⟨SobolevSection.ofContMDiffSection A.tangentHom μ q 1
        (ContMDiffSection.ofLE ENat.LEInfty.out η),
        ofContMDiffSection_mem_zeroOneSobolevSections (by
          simpa only [ContMDiffSection.coe_ofLE] using hη)⟩ =
      SobolevSection.ofContMDiffSection A μ q 0
        (ContMDiffSection.ofLE ENat.LEInfty.out
          ⟨hD.formalAdjoint cov η, by
            have := A.t2Space
            exact contMDiffOn_univ.1 (hD.contMDiffOn_formalAdjoint_of_complex_vectorBundle
              cov isOpen_univ hDs η.contMDiff.contMDiffOn)⟩) := by
  have := A.t2Space
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ ?_
  refine (chartValueL_adjointDataL_ofContMDiffSection_ae A hD cov hDs hJ μ q
    η hη _ rfl i).trans ?_
  simpa only [ContMDiffSection.coe_ofLE, ContMDiffSection.coeFn_mk] using
    (SobolevSection.chartValueL_ofContMDiffSection_ae A μ q 0
      (ContMDiffSection.ofLE ENat.LEInfty.out
        ⟨hD.formalAdjoint cov η, contMDiffOn_univ.1
          (hD.contMDiffOn_formalAdjoint_of_complex_vectorBundle cov isOpen_univ hDs
            η.contMDiff.contMDiffOn)⟩) i).symm

end TauCeti.IsRealCauchyRiemannOperator
