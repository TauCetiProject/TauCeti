/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv

/-!
# Smooth real Cauchy–Riemann operators on higher-order Sobolev sections

Let `M` be a complex curve without boundary and `V → M` a complex vector bundle with
finite-dimensional model fibre `F`, smooth as a real vector bundle, with a finite bundle atlas `A`.
A smooth real Cauchy–Riemann operator `D` on `V` extends to a bounded operator

`W^{k+1,p}(Σ, V) → W^{k,p}(Σ, Λ^{0,1} ⊗ V)`

for every natural number `k` and every `1 ≤ p ≤ ∞`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`). This is McDuff–Salamon's realization
`W^{l,q} → W^{l-1,q}` of a real Cauchy–Riemann operator for a smooth operator on a closed surface,
at every order `l = k + 1 ≥ 1`. The case `k = 0`, from `W^{1,p}`, is
`TauCeti.IsRealCauchyRiemannOperator.sobolevL`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL_zero`).

In chart `i` a Sobolev section with chart data `uᵢ` is sent to `∂bar uᵢ + Zᵢ uᵢ`, where `Zᵢ` is the
zeroth-order term of `D` in chart `i`, as at order one. This is the realization of first-order
operators at higher order, `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL`, with leading part
`∂bar`, which it shares with smooth covariant derivatives; its values are `(0,1)`-forms, since both
`∂bar uᵢ` and the zeroth-order term are complex antilinear.

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`: the bounded realization of a smooth real
  Cauchy–Riemann operator from `W^{k+1,p}` sections to `W^{k,p}` `(0,1)`-forms.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_ae`: in chart `i` the realization
  is `∂bar uᵢ + Zᵢ uᵢ`, for the weak derivative of the chart data `uᵢ`.
* `TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL_zero`: at `k = 0` it is the realization
  `TauCeti.IsRealCauchyRiemannOperator.sobolevL`.
* `TauCeti.IsRealCauchyRiemannOperator.chartValuesL_sobolevSuccL_eq_of_chartValuesL_eq`: on
  sections with the same chart data, the realizations at orders `k + 1` and one agree.
* `TauCeti.IsRealCauchyRiemannOperator.zeroOneLowerOrdersL_sobolevSuccL_add`: the realizations at
  orders `k + d` and `k` commute with forgetting `d` weak derivatives, and
  `TauCeti.IsRealCauchyRiemannOperator.zeroOneLowerOrdersL_sobolevSuccL` for `d = 1`.
* `TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_sub_ae`: the realizations of two
  operators differ by a zeroth-order term.
* `TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_ofContMDiffSection_ae`: on
  `C^{k+1}` sections the realization is `D`.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Appendix C.1 and C.2.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TopologicalSpace
open ContinuousLinearMap (complexAntilinearPartL complexAntilinearPartL_apply_I_smul)
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

section HigherOrder

open SmoothAlmostComplexStructure FiniteBundleAtlas

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealSobolevCauchyRiemannHigherOrder : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ)
  (μ : Measure ℂ) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)] (k : ℕ)

namespace IsRealCauchyRiemannOperator

include hD hDs in
/-- **The realization of a smooth real Cauchy–Riemann operator at order `k + 1`** `D` as a bounded
operator `W^{k+1,p}(Σ, V) → W^{k,p}(Σ, Λ^{0,1} ⊗ V)`, for `1 ≤ p ≤ ∞`: the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with leading part `∂bar`, whose values are
`(0,1)`-forms. In chart `i` it sends a Sobolev section with chart data `uᵢ` to `∂bar uᵢ + Zᵢ uᵢ`,
for the weak derivative of `uᵢ` and the zeroth-order term `Zᵢ` of `D` in chart `i`
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevSuccL_ae`). -/
def sobolevSuccL : SobolevSection A μ p (k + 1) →L[ℝ] zeroOneSobolevSections A μ p k :=
  haveI : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  ContinuousLinearMap.codRestrict
    (A.firstOrderSobolevSuccL μ p k complexAntilinearPartL
      (A.contDiffOn_chartZeroOrder_of_univ hD hDs)
      (fun _ _ _ hy ↦ A.complexAntilinearPartL_coordChangeL_comp hy)
      fun _ _ _ hy ↦ A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hy)
      (zeroOneSobolevSections A μ p k) fun w ↦ by
        -- both `∂bar uᵢ` and the zeroth-order term are complex antilinear
        refine mem_zeroOneSobolevSections_iff.2 fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
        filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p k complexAntilinearPartL
            _ _ _ w (A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w),
          ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hy v
        rw [h]
        simp only [add_apply, complexAntilinearPartL_apply_I_smul,
          A.chartZeroOrder_apply_I_smul hD hy, smul_add, neg_add]

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
of order `k + 1` with chart data `uᵢ` is `∂bar uᵢ + Zᵢ uᵢ` almost everywhere on the image of the
chart, where `∂bar uᵢ` is the complex antilinear part of any weak derivative `Du` of `uᵢ` and `Zᵢ`
is the zeroth-order term of `D` in chart `i`. -/
theorem chartValueL_sobolevSuccL_ae (w : SobolevSection A μ p (k + 1)) {i : Fin A.n}
    {Du : ℂ → ℂ →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        ((hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦ complexAntilinearPartL (Du y) +
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) :=
  A.chartValueL_firstOrderSobolevSuccL_ae μ p k _ _ _ _ w hDu

/-- **Agreement at order one.** The realization from `W^{1,p}` (the case `k = 0`) is
`TauCeti.IsRealCauchyRiemannOperator.sobolevL`. -/
@[simp]
theorem sobolevSuccL_zero : hD.sobolevSuccL A hDs μ p 0 = hD.sobolevL A hDs μ p := by
  refine ContinuousLinearMap.ext fun w ↦ Subtype.ext <|
    SectionChartData.eq_of_chartValueL_ae_eq fun (i : Fin A.n) ↦
      (ae_image_tangentHom_iff A μ i).2 ?_
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w
  filter_upwards [chartValueL_sobolevSuccL_ae A hD hDs μ p 0 w hDu,
    chartValueL_sobolevL_ae A hD hDs μ p w hDu] with y h₁ h₂
  rw [h₁, h₂]

/-- **Agreement with the order-one realization.** If a Sobolev section `w` of order `k + 1` and a
`W^{1,p}` section `ξ` have the same chart data, then the realizations of `D` at order `k + 1` and
at order one send them to `(0,1)`-forms with the same chart data. -/
theorem chartValuesL_sobolevSuccL_eq_of_chartValuesL_eq {w : SobolevSection A μ p (k + 1)}
    {ξ : SobolevSection A μ p 1}
    (h : A.sectionChartData.chartValuesL μ p (k + 1) w = A.sectionChartData.chartValuesL μ p 1 ξ) :
    A.tangentHom.sectionChartData.chartValuesL μ p k
        (hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) =
      A.tangentHom.sectionChartData.chartValuesL μ p 0
        (hD.sobolevL A hDs μ p ξ : SobolevSection A.tangentHom μ p 0) := by
  refine SectionChartData.chartValuesL_eq_iff.2 fun (i : Fin A.n) ↦
    Lp.ext ((ae_image_tangentHom_iff A μ i).2 ?_)
  have hi := SectionChartData.chartValuesL_eq_iff.1 h i
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i ξ
  filter_upwards [chartValueL_sobolevSuccL_ae A hD hDs μ p k w (hi ▸ hDu),
    chartValueL_sobolevL_ae A hD hDs μ p ξ hDu] with y h₁ h₂
  rw [h₁, h₂, hi]

/-- **Compatibility with the order.** Forgetting the `d` highest weak derivatives of the
realization of a Sobolev section of order `k + d + 1` gives the realization of the section regarded
as one of order `k + 1`. -/
theorem zeroOneLowerOrdersL_sobolevSuccL_add (d : ℕ) (w : SobolevSection A μ p (k + d + 1)) :
    zeroOneLowerOrdersL A μ p k d (hD.sobolevSuccL A hDs μ p (k + d) w) =
      hD.sobolevSuccL A hDs μ p k
        (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) := by
  refine Subtype.ext <| SectionChartData.eq_of_chartValueL_ae_eq fun (i : Fin A.n) ↦
    (ae_image_tangentHom_iff A μ i).2 ?_
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p (k + d) i w
  have hlow : A.sectionChartData.chartValueL μ p (k + 1) i
      (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) =
        A.sectionChartData.chartValueL μ p (k + d + 1) i w :=
    (A.sectionChartData.chartValueL_lowerOrdersL μ p (k + 1) d _ i).trans
      (A.sectionChartData.chartValueL_eqRec μ p (Nat.add_right_comm k d 1) w i)
  have hDu' : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i
      (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w))) _ :=
    hlow ▸ hDu
  have hcoe : A.tangentHom.sectionChartData.chartValueL μ p k i
      ((zeroOneLowerOrdersL A μ p k d (hD.sobolevSuccL A hDs μ p (k + d) w) :
        SobolevSection A.tangentHom μ p k) : A.tangentHom.sectionChartData.SobolevData μ p k) =
      A.tangentHom.sectionChartData.chartValueL μ p (k + d) i
        ((hD.sobolevSuccL A hDs μ p (k + d) w : SobolevSection A.tangentHom μ p (k + d)) :
          A.tangentHom.sectionChartData.SobolevData μ p (k + d)) := by
    rw [coe_zeroOneLowerOrdersL]
    exact A.tangentHom.sectionChartData.chartValueL_lowerOrdersL μ p k d _ i
  rw [hcoe]
  filter_upwards [chartValueL_sobolevSuccL_ae A hD hDs μ p (k + d) w hDu,
    chartValueL_sobolevSuccL_ae A hD hDs μ p k _ hDu'] with y h₁ h₂
  rw [h₁, h₂, hlow]

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the realization of
a Sobolev section of order `k + 2` gives the realization of the section regarded as one of order
`k + 1`. -/
@[simp]
theorem zeroOneLowerOrdersL_sobolevSuccL (w : SobolevSection A μ p (k + 1 + 1)) :
    zeroOneLowerOrdersL A μ p k 1 (hD.sobolevSuccL A hDs μ p (k + 1) w) =
      hD.sobolevSuccL A hDs μ p k (A.sectionChartData.lowerOrderL μ p (k + 1) w) := by
  have h := zeroOneLowerOrdersL_sobolevSuccL_add A hD hDs μ p k 1 w
  rw [SectionChartData.lowerOrdersL_one] at h
  exact h

/-- **Agreement on smooth sections.** The realization of `D` sends the Sobolev section of a
`C^{k+1}` section `s` to the `(0,1)`-form whose chart data are the readings of `D s`. -/
theorem chartValueL_sobolevSuccL_ofContMDiffSection_ae
    (s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        ((hD.sobolevSuccL A hDs μ p k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
          SobolevSection A.tangentHom μ p k) : A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (D s) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have hcoord := SobolevSection.chartValueL_ofContMDiffSection_ae A μ p (k + 1) s i
  have hc : ContDiffOn ℝ 1 (A.coord i s) (A.image i) :=
    ((A.contDiffOn_coord s.contMDiff i).of_le (by exact_mod_cast Nat.le_add_left 1 k)).mono
      (A.image_subset_target_inter_preimage_baseSet i)
  filter_upwards [chartValueL_sobolevSuccL_ae A hD hDs μ p k _
      ((hc.hasWeakFDerivOn_fderiv (μ := μ) (Ω := A.image i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hc' hy
  rw [h, hc']
  exact (A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hy
    ((s.contMDiff _).mdifferentiableAt (by simp))).symm

/-- **Zeroth-order perturbations.** The realizations at order `k + 1` of two smooth real
Cauchy–Riemann operators `D` and `D'` differ by a zeroth-order term: in chart `i`, the difference
sends a Sobolev section with chart data `uᵢ` to `(Zᵢ' - Zᵢ) uᵢ`, where `Zᵢ` and `Zᵢ'` are the
zeroth-order terms of `D` and `D'`. No derivative of `uᵢ` enters. -/
theorem chartValueL_sobolevSuccL_sub_ae
    {D' : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hD' : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D')
    (hD's : ContMDiffCovariantDerivativeOn F ∞ D' univ) (w : SobolevSection A μ p (k + 1))
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (((hD'.sobolevSuccL A hD's μ p k w - hD.sobolevSuccL A hDs μ p k w :
          zeroOneSobolevSections A μ p k) : SobolevSection A.tangentHom μ p k) :
            A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        (A.chartZeroOrder D' i y - A.chartZeroOrder D i y)
          (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w
  have h₃ := (ae_image_tangentHom_iff A μ i).1 (Lp.coeFn_sub
    (A.tangentHom.sectionChartData.chartValueL μ p k i
      ((hD'.sobolevSuccL A hD's μ p k w : SobolevSection A.tangentHom μ p k) :
        A.tangentHom.sectionChartData.SobolevData μ p k))
    (A.tangentHom.sectionChartData.chartValueL μ p k i
      ((hD.sobolevSuccL A hDs μ p k w : SobolevSection A.tangentHom μ p k) :
        A.tangentHom.sectionChartData.SobolevData μ p k)))
  filter_upwards [chartValueL_sobolevSuccL_ae A hD' hD's μ p k w hDu,
    chartValueL_sobolevSuccL_ae A hD hDs μ p k w hDu, h₃] with y h₁ h₂ h₃
  rw [Submodule.coe_sub, Submodule.coe_sub, map_sub, h₃, Pi.sub_apply, h₁, h₂,
    sub_apply, add_sub_add_left_eq_sub]

end IsRealCauchyRiemannOperator

end HigherOrder

end TauCeti
