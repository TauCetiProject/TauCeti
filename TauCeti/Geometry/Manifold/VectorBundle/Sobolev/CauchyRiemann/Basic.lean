/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index

/-!
# Smooth real Cauchy–Riemann operators on Sobolev sections

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, smooth as a real vector bundle, with a finite bundle atlas `A`.
A smooth real Cauchy–Riemann operator `D` on `V` extends to a bounded operator

`W^{1,p}(Σ, V) → L^p(Σ, Λ^{0,1} ⊗ V)`

from the Sobolev space `TauCeti.SobolevSection A μ p 1` of sections to the Sobolev space
`TauCeti.zeroOneSobolevSections A μ p 0` of `(0,1)`-forms, for every `1 ≤ p ≤ ∞`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). This is McDuff–Salamon's realization of a real
Cauchy–Riemann operator at `k = 1`, for a smooth operator on a closed surface.

In chart `i`, a smooth section `s` with reading `sᵢ` is sent to `∂bar sᵢ + Zᵢ sᵢ`, where `∂bar` is
the complex antilinear part of the derivative and `Zᵢ` is the zeroth-order term of chart `i`
(`TauCeti.FiniteBundleAtlas.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder`).
The realization applies the same formula to the chart data `uᵢ` of a Sobolev section, with the weak
derivative of `uᵢ` in place of the derivative
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`). It is the general realization of
first-order operators with smooth zeroth-order term, `TauCeti.FiniteBundleAtlas.firstOrderSobolevL`,
with leading part `∂bar`. Its chart data are the components of a one-form because `∂bar` commutes
with the change of charts (`TauCeti.FiniteBundleAtlas.complexAntilinearPartL_coordChangeL_comp`)
and the term `∂bar g` produced by the coordinate change `g` of `V` is exactly the one by which the
zeroth-order terms of the two charts differ
(`TauCeti.FiniteBundleAtlas.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder`). The
one-form is a `(0,1)`-form because both summands are complex antilinear in every chart. On smooth
sections the realization agrees with `D`
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae`).

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.sobolevL`: the bounded realization of a smooth real
  Cauchy–Riemann operator from `W^{1,p}` sections to `L^p` `(0,1)`-forms.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.sobolevL_congr_of_eq`: equal operators have equal
  realizations.
* `TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`: in chart `i` the realization is
  `∂bar uᵢ + Zᵢ uᵢ`, for the weak derivative of the chart data `uᵢ`.
* `TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae`: on `C¹`
  sections the realization is `D`.
* `TauCeti.IsRealCauchyRiemannOperator.index_sobolevL_eq_zero_of_finrank_eq_zero`: the index
  vanishes in rank zero.
* `TauCeti.IsRealCauchyRiemannOperator.coe_sobolevL_ofContMDiffSection`: if `D s` is a continuous
  one-form `η`, the realization sends the Sobolev section of `s` to that of `η`.
* `TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_sub_ae`: the realizations of two
  smooth real Cauchy–Riemann operators differ by the zeroth-order term `(Zᵢ' - Zᵢ) uᵢ`.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevL_eq_add_smul_sub`: the realization is affine in the
  operator.
* `TauCeti.FiniteBundleAtlas.chartZeroOrder_apply_I_smul`: the zeroth-order term `Zᵢ` takes values
  in complex antilinear maps.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 and C.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL complexAntilinearPartL_apply_I_smul)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

universe u

namespace TauCeti


/-! ### The realization -/


section Realization

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevCauchyRiemann : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]

omit [T2Space M] in
include hD in
/-- **The zeroth-order term is a `(0,1)`-form.** On the image of chart `i`, the zeroth-order term
of a real Cauchy–Riemann operator takes values in complex antilinear maps. -/
theorem FiniteBundleAtlas.chartZeroOrder_apply_I_smul {i : Fin A.n} {y : ℂ} (hy : y ∈ A.image i)
    (u : F) (v : ℂ) :
    A.chartZeroOrder D i y u (Complex.I • v) = -(Complex.I • A.chartZeroOrder D i y u v) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD hy]
  exact (A.isZeroOneForm_iff_coord_tangentHom i _ hy).1 (hD.isZeroOneForm _ _) v

namespace IsRealCauchyRiemannOperator

include hD hDs in
/-- **The realization of a smooth real Cauchy–Riemann operator** `D` as a bounded operator
`W^{1,p}(Σ, V) → L^p(Σ, Λ^{0,1} ⊗ V)`, for `1 ≤ p ≤ ∞`: the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL` with leading part `∂bar`, whose values are
`(0,1)`-forms. In chart `i` it sends a Sobolev section with chart data `uᵢ` to `∂bar uᵢ + Zᵢ uᵢ`,
for the weak derivative of `uᵢ` and the zeroth-order term `Zᵢ` of `D` in chart `i`
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`); on smooth sections it is `D`
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae`). -/
def sobolevL : SobolevSection A μ p 1 →L[ℝ] zeroOneSobolevSections A μ p 0 :=
  haveI : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  ContinuousLinearMap.codRestrict
    (A.firstOrderSobolevL μ p complexAntilinearPartL (A.contDiffOn_chartZeroOrder_of_univ hD hDs)
      (fun _ _ _ hy ↦ A.complexAntilinearPartL_coordChangeL_comp hy)
      fun _ _ _ hy ↦ A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hy)
      (zeroOneSobolevSections A μ p 0) fun w ↦ by
        -- both `∂bar uᵢ` and the zeroth-order term are complex antilinear
        refine mem_zeroOneSobolevSections_iff.2 fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
        filter_upwards [A.chartValueL_firstOrderSobolevL_ae μ p complexAntilinearPartL _ _ _ w
            (A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w),
          ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hy v
        rw [h]
        simp only [add_apply, complexAntilinearPartL_apply_I_smul,
          A.chartZeroOrder_apply_I_smul hD hy, smul_add, neg_add]

/-- The realization of `D`, regarded as a Sobolev one-form, is the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL` with leading part `∂bar`. -/
theorem coe_sobolevL (w : SobolevSection A μ p 1) :
    (hD.sobolevL A hDs μ p w : SobolevSection A.tangentHom μ p 0) =
      haveI : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
      A.firstOrderSobolevL μ p complexAntilinearPartL (A.contDiffOn_chartZeroOrder_of_univ hD hDs)
        (fun _ _ _ hy ↦ A.complexAntilinearPartL_coordChangeL_comp hy)
        (fun _ _ _ hy ↦ A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hy) w :=
  (rfl)

/-- A real Cauchy–Riemann operator on a rank zero bundle has index zero. Its Sobolev realization
has zero domain and codomain for every additive Haar measure and every exponent `1 ≤ p ≤ ∞`. -/
theorem index_sobolevL_eq_zero_of_finrank_eq_zero (hF : finrank ℂ F = 0) :
    (hD.sobolevL A hDs μ p).index = 0 := by
  have : FiniteDimensional ℂ F := Module.Finite.of_restrictScalars_finite ℝ ℂ F
  have hFR : finrank ℝ F = 0 := by rw [← Module.finrank_mul_finrank ℝ ℂ F, hF, mul_zero]
  have : Subsingleton F := (Module.finrank_eq_zero_iff_of_free ℝ F).mp hFR
  have : Subsingleton (SobolevSection A μ p 1) :=
    A.sectionChartData.subsingleton_sobolevSections_of_finrank_eq_zero μ p 1 hFR
  have : Subsingleton (SobolevSection A.tangentHom μ p 0) :=
    A.tangentHom.sectionChartData.subsingleton_sobolevSections_of_finrank_eq_zero μ p 0
      (Module.finrank_eq_zero_of_subsingleton _ _)
  have : Subsingleton (zeroOneSobolevSections A μ p 0) := inferInstance
  simp [ContinuousLinearMap.index_eq_finrank_sub, Module.finrank_eq_zero_of_subsingleton]

/-- Equal operators have equal realizations, at every exponent; the proofs that they are smooth
real Cauchy–Riemann operators do not matter. -/
theorem sobolevL_congr_of_eq {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ) (h : D' = D) :
    hD'.sobolevL A hD's μ p = hD.sobolevL A hDs μ p := by
  subst h
  rfl

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
with chart data `uᵢ` is `∂bar uᵢ + Zᵢ uᵢ` almost everywhere on the image of the chart, where
`∂bar uᵢ` is the complex antilinear part of any weak derivative `Du` of `uᵢ` and `Zᵢ` is the
zeroth-order term of `D` in chart `i`. -/
theorem chartValueL_sobolevL_ae (w : SobolevSection A μ p 1) {i : Fin A.n}
    {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p 1 i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        ((hD.sobolevL A hDs μ p w : SobolevSection A.tangentHom μ p 0) :
          A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y) :=
  A.chartValueL_firstOrderSobolevL_ae μ p _ _ _ _ w hDu

/-- **Agreement on smooth sections.** The realization of `D` sends the Sobolev section of a `C¹`
section `s` to the `(0,1)`-form whose chart data are the readings of `D s`. -/
theorem chartValueL_sobolevL_ofContMDiffSection_ae (s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        ((hD.sobolevL A hDs μ p (SobolevSection.ofContMDiffSection A μ p 1 s) :
          SobolevSection A.tangentHom μ p 0) : A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (D s) :=
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  chartValueL_firstOrderSobolevL_ofContMDiffSection_ae (fun s _ _ hz ↦
    A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) s i

/-- **The realization on smooth sections.** If `D s` is a continuous one-form `η` for a `C¹`
section `s`, then the realization of `D` sends the Sobolev section of `s` to the Sobolev section of
`η`. -/
theorem coe_sobolevL_ofContMDiffSection {s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    (h : ∀ x, D s x = η x) :
    (hD.sobolevL A hDs μ p (SobolevSection.ofContMDiffSection A μ p 1 s) :
        SobolevSection A.tangentHom μ p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p 0 η :=
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  firstOrderSobolevL_ofContMDiffSection (fun s _ _ hz ↦
    A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) h

/-- **Zeroth-order perturbations.** The realizations of two smooth real Cauchy–Riemann operators `D`
and `D'` differ by a zeroth-order term: in chart `i`, the difference sends a Sobolev section with
chart data `uᵢ` to `(Zᵢ' - Zᵢ) uᵢ`, where `Zᵢ` and `Zᵢ'` are the zeroth-order terms of `D` and `D'`.
No derivative of `uᵢ` enters. -/
theorem chartValueL_sobolevL_sub_ae
    {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ) (w : SobolevSection A μ p 1)
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (((hD'.sobolevL A hD's μ p w - hD.sobolevL A hDs μ p w :
          zeroOneSobolevSections A μ p 0) : SobolevSection A.tangentHom μ p 0) :
            A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        (A.chartZeroOrder D' i y - A.chartZeroOrder D i y)
          (A.sectionChartData.chartValueL μ p 1 i w y) := by
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w
  have h₃ := (ae_image_tangentHom_iff A μ i).1 (Lp.coeFn_sub
    (A.tangentHom.sectionChartData.chartValueL μ p 0 i
      ((hD'.sobolevL A hD's μ p w : SobolevSection A.tangentHom μ p 0) :
        A.tangentHom.sectionChartData.SobolevData μ p 0))
    (A.tangentHom.sectionChartData.chartValueL μ p 0 i
      ((hD.sobolevL A hDs μ p w : SobolevSection A.tangentHom μ p 0) :
        A.tangentHom.sectionChartData.SobolevData μ p 0)))
  filter_upwards [chartValueL_sobolevL_ae A hD' hD's μ p w hDu,
    chartValueL_sobolevL_ae A hD hDs μ p w hDu, h₃] with y h₁ h₂ h₃
  rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, h₃, Pi.sub_apply, h₁, h₂, sub_apply,
    add_sub_add_left_eq_sub]

include hD in
/-- **The realization is affine in the operator.** If the smooth real Cauchy–Riemann operator
`D''` is `D + t (D' - D)`, then its realization `W^{1,p} → Lᵖ` is that of `D` plus `t` times the
difference of the realizations of `D'` and `D`. So whenever `D + t (D' - D)` is a smooth real
Cauchy–Riemann operator, its realization is the point at `t` of the segment between the
realizations of `D` and `D'`. -/
theorem sobolevL_eq_add_smul_sub
    {D' D'' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ)
    (hD'' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D'')
    (hD''s : ContMDiffCovariantDerivativeOn F ∞ D'' univ) (t : ℝ)
    (h : ∀ σ, D'' σ = D σ + t • (D' σ - D σ)) :
    hD''.sobolevL A hD''s μ p =
      hD.sobolevL A hDs μ p + t • (hD'.sobolevL A hD's μ p - hD.sobolevL A hDs μ p) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  refine ContinuousLinearMap.ext fun w ↦ ?_
  rw [add_apply, smul_apply, sub_apply, ← sub_eq_iff_eq_add']
  refine Subtype.ext (SectionChartData.eq_of_chartValueL_ae_eq fun (i : Fin A.n) ↦
    (ae_image_tangentHom_iff A μ i).2 ?_)
  -- Both sides are zeroth-order terms; compare their coefficients `Zᵢ'' - Zᵢ` and
  -- `t (Zᵢ' - Zᵢ)` on the image of the chart, through the readings of `D'' = D + t (D' - D)`.
  have hsmul := (ae_image_tangentHom_iff A μ i).1 (Lp.coeFn_smul t
    (A.tangentHom.sectionChartData.chartValueL μ p 0 i
      (((hD'.sobolevL A hD's μ p w - hD.sobolevL A hDs μ p w : zeroOneSobolevSections A μ p 0) :
        SobolevSection A.tangentHom μ p 0) : A.tangentHom.sectionChartData.SobolevData μ p 0)))
  filter_upwards [chartValueL_sobolevL_sub_ae A hD hDs μ p hD'' hD''s w i,
    chartValueL_sobolevL_sub_ae A hD hDs μ p hD' hD's w i, hsmul,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y h₁ h₂ h₃ hy
  have hy' : y ∈ A.tangentHom.image i := by rwa [A.image_tangentHom]
  have hZ (v : F) : A.chartZeroOrder D'' i y v =
      A.chartZeroOrder D i y v + t • (A.chartZeroOrder D' i y v - A.chartZeroOrder D i y v) := by
    rw [A.chartZeroOrder_apply_eq_coord_tangentHom hD'' hy,
      A.chartZeroOrder_apply_eq_coord_tangentHom hD hy,
      A.chartZeroOrder_apply_eq_coord_tangentHom hD' hy, h, A.tangentHom.coord_add i _ _ hy',
      A.tangentHom.coord_smul i _ _ hy', A.tangentHom.coord_sub i _ _ hy']
  rw [h₁, Submodule.coe_smul, Submodule.coe_smul, map_smul, h₃, Pi.smul_apply, h₂, sub_apply,
    sub_apply, hZ, add_sub_cancel_left]

end IsRealCauchyRiemannOperator

end Realization

end TauCeti
