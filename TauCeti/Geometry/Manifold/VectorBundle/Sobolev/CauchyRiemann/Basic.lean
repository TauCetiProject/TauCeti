/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import TauCeti.Analysis.Sobolev.Wkp.SmoothCoefficients
public import TauCeti.Analysis.Sobolev.Wkp.SmoothMultiplication
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Chart
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ZeroOneForm.Basic
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Transfer
import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.Transfer
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.LinearAlgebra.Basis.Basic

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
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`).
The zeroth-order term is smooth on a neighbourhood of the compact closure of the chart image, so
its action as a whole operator coefficient is bounded by `TauCeti.Wkp.contDiffOnCLMApplyL`,
which constructs the zeroth-order components from the chart data of the section.

These chart data are the components of a one-form: on the overlap of two charts, the weak
derivative of `uᵢ'` is computed from that of `uᵢ` by the weak chain rule under the chart transition
and the weak Leibniz rule for the coordinate change `g` of `V`
(`TauCeti.HasWeakFDerivOn.contDiffOn_clm_apply_of_ne_zero`). The term `∂bar g` this produces is
exactly the one by which the zeroth-order terms of the two charts differ
(`TauCeti.FiniteBundleAtlas.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder`). The
one-form is a `(0,1)`-form because both summands are complex antilinear in every chart. On smooth
sections the realization agrees with `D`
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae`).

## Main definitions

* `TauCeti.IsRealCauchyRiemannOperator.sobolevL`: the bounded realization of a smooth real
  Cauchy–Riemann operator from `W^{1,p}` sections to `L^p` `(0,1)`-forms.
* `TauCeti.IsRealCauchyRiemannOperator.zeroOrderL`: the zeroth-order term of `D` in a chart, as a
  bounded map from order-`k + 1` chart data to order-`k` components, at every order `k`.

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
* `TauCeti.IsRealCauchyRiemannOperator.lowerOrderL_zeroOrderL`: the zeroth-order term commutes
  with forgetting the highest weak derivative.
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
/-- The zeroth-order operator coefficient `Zᵢ` of `D` in chart `i`, applied at order `k` to the
components of a tuple of order `k + 1`: the multiplier `TauCeti.Wkp.contDiffOnCLMApplyL` by the
smooth coefficient, after forgetting the highest derivative of each component. It is used at
`k = 0` by `sobolevL` and at every `k` by `sobolevSuccL`. -/
def zeroOrderL (k : ℕ) (i : Fin A.n) :
    A.sectionChartData.SobolevData μ p (k + 1) →L[ℝ]
      (Fin (finrank ℝ (ℂ →L[ℝ] F)) → Wkp μ (A.sectionChartData.image i) p k) :=
  (Wkp.contDiffOnCLMApplyL (Omega := A.sectionChartData.image i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
    (A.isCompact_closure_image i)
    (A.closure_image_subset_target_inter_preimage_baseSet i) k (finBasis ℝ F)
    (finBasis ℝ (ℂ →L[ℝ] F))
    (A.contDiffOn_chartZeroOrder_of_univ hD hDs i)).comp
    ((ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p (k + 1)) i))

/-- The components of the zeroth-order term are, almost everywhere, those of the operator
coefficient applied to the chart data. -/
theorem zeroOrderL_apply_ae (k : ℕ) (i : Fin A.n)
    (w : A.sectionChartData.SobolevData μ p (k + 1)) :
    ∀ᵐ y ∂μ.restrict (A.sectionChartData.image i), ∀ c,
      Wkp.value k (zeroOrderL A hD hDs μ p k i w c) y =
        (finBasis ℝ (ℂ →L[ℝ] F)).repr (A.chartZeroOrder D i y
          (A.sectionChartData.chartValueL μ p (k + 1) i w y)) c := by
  refine ae_all_iff.2 fun c ↦ ?_
  have hvalues :
      (ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL
        (mu := μ) (Omega := A.sectionChartData.image i) (p := p) k)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.sectionChartData.n ↦
          ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p (k + 1)) i) w) =
        fun j ↦ Wkp.lowerOrderL k (w i j) := by
    funext j
    simp only [ContinuousLinearMap.coe_piMap', Pi.map_apply]
    -- The explicit chart-data index keeps the native product-space instances aligned.
    exact congrArg (fun u : Fin (finrank ℝ F) → Wkp μ (A.sectionChartData.image i) p (k + 1) ↦
      Wkp.lowerOrderL k (u j)) (ContinuousLinearMap.proj_apply (R := ℝ)
        (φ := fun i : Fin A.sectionChartData.n ↦
          ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p (k + 1)) i w)
  have hz := Wkp.value_contDiffOnCLMApplyL_ae (mu := μ) (Omega := A.sectionChartData.image i)
    (p := p) (g := A.chartZeroOrder D i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
    (A.isCompact_closure_image i)
    (A.closure_image_subset_target_inter_preimage_baseSet i) k (finBasis ℝ F)
    (finBasis ℝ (ℂ →L[ℝ] F))
    (A.contDiffOn_chartZeroOrder_of_univ hD hDs i)
    (fun j ↦ Wkp.lowerOrderL k (w i j)) c
  -- the chart value of the lowered tuple is that of `w` (`chartValueL_lowerOrderL`)
  filter_upwards [hz, A.sectionChartData.chartValueL_apply_ae μ p k i
    (fun i j ↦ Wkp.lowerOrderL k (w i j))] with y hy hv
  simp only [zeroOrderL, ContinuousLinearMap.comp_apply, hvalues, hy,
    ← A.sectionChartData.chartValueL_lowerOrderL μ p k i w, hv]

include hD hDs in
/-- **Compatibility with the order.** Forgetting the highest weak derivative of the zeroth-order
term of a tuple of order `k + 2` gives the zeroth-order term of the tuple regarded as one of order
`k + 1`. -/
theorem lowerOrderL_zeroOrderL (k : ℕ) (i : Fin A.n)
    (w : A.sectionChartData.SobolevData μ p (k + 1 + 1)) (c : Fin (finrank ℝ (ℂ →L[ℝ] F))) :
    Wkp.lowerOrderL k (zeroOrderL A hD hDs μ p (k + 1) i w c) =
      zeroOrderL A hD hDs μ p k i (fun i j ↦ Wkp.lowerOrderL (k + 1) (w i j)) c := by
  refine Wkp.ext k (Lp.ext ?_)
  filter_upwards [zeroOrderL_apply_ae A hD hDs μ p (k + 1) i w,
    zeroOrderL_apply_ae A hD hDs μ p k i (fun i j ↦ Wkp.lowerOrderL (k + 1) (w i j))]
    with y h₁ h₂
  rw [Wkp.lowerOrderL_apply, ← Wkp.value_succ, h₁, h₂,
    A.sectionChartData.chartValueL_lowerOrderL μ p (k + 1) i w]

/-- The `c`th component in chart `i` of the realization, on the image of chart `i`: the `c`th
component of `∂bar uᵢ`, plus the matrix of the zeroth-order term applied to the components of
`uᵢ`. -/
private def chartL (i : Fin A.n) (c : Fin (finrank ℝ (ℂ →L[ℝ] F))) :
    A.sectionChartData.SobolevData μ p 1 →L[ℝ] Lp ℝ p (μ.restrict (A.sectionChartData.image i)) :=
  (((LinearMap.toContinuousLinearMap ((finBasis ℝ (ℂ →L[ℝ] F)).coord c)).comp
      complexAntilinearPartL).compLpL p _).comp (A.sectionChartData.chartDerivL μ p i) +
    (ContinuousLinearMap.proj c).comp (zeroOrderL A hD hDs μ p 0 i)

include hD hDs in
/-- The components of the realization, before restricting to Sobolev sections. -/
private def dataL :
    A.sectionChartData.SobolevData μ p 1 →L[ℝ] A.tangentHom.sectionChartData.SobolevData μ p 0 :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun c ↦
    (Wkp.restrictL (sectionChartData_image_tangentHom A i).le 0).comp (chartL A hD hDs μ p i c)

/-- The `c`th component of the realization is, almost everywhere on the chart image, the
coordinate of the complex antilinear weak derivative plus the operator coefficient applied to
the actual chart value. -/
private theorem chartL_ae (i : Fin A.n) (c : Fin (finrank ℝ (ℂ →L[ℝ] F)))
    (w : A.sectionChartData.SobolevData μ p 1) :
    (chartL A hD hDs μ p i c w : ℂ → ℝ) =ᵐ[μ.restrict (A.image i)] fun y ↦
      (finBasis ℝ (ℂ →L[ℝ] F)).coord c
          (complexAntilinearPartL (A.sectionChartData.chartDerivL μ p i w y)) +
        (finBasis ℝ (ℂ →L[ℝ] F)).coord c
          (A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y)) := by
  filter_upwards [Lp.coeFn_add ((((LinearMap.toContinuousLinearMap
      ((finBasis ℝ (ℂ →L[ℝ] F)).coord c)).comp complexAntilinearPartL).compLpL p _)
        (A.sectionChartData.chartDerivL μ p i w)) (zeroOrderL A hD hDs μ p 0 i w c),
    ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ.restrict (A.sectionChartData.image i))
      ((LinearMap.toContinuousLinearMap ((finBasis ℝ (ℂ →L[ℝ] F)).coord c)).comp
        complexAntilinearPartL) (A.sectionChartData.chartDerivL μ p i w),
    zeroOrderL_apply_ae A hD hDs μ p 0 i w] with y h₁ h₂ h₃
  simp only [chartL, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h₁, Pi.add_apply, h₂, ← Wkp.value_zero (zeroOrderL A hD hDs μ p 0 i w c), h₃ c]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply]

/-- **The chart formula of the realization.** In chart `i`, the chart data of the realization of
an order-one tuple `w` are `∂bar uᵢ + Zᵢ uᵢ` almost everywhere, where `uᵢ` are the chart data of
`w` and `∂bar uᵢ` is the complex antilinear part of their weak derivative `chartDerivL`. -/
private theorem chartValueL_dataL_ae (w : A.sectionChartData.SobolevData μ p 1) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i (dataL A hD hDs μ p w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        complexAntilinearPartL (A.sectionChartData.chartDerivL μ p i w y) +
          A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y) := by
  have h₀ := (ae_image_tangentHom_iff A μ i).1
    (A.tangentHom.sectionChartData.chartValueL_apply_ae μ p 0 i (dataL A hD hDs μ p w))
  have hres := (ae_image_tangentHom_iff A μ i).1 <| ae_all_iff.2 fun c ↦
    Wkp.value_restrictL_ae (sectionChartData_image_tangentHom A i).le 0 (chartL A hD hDs μ p i c w)
  filter_upwards [h₀, hres, ae_all_iff.2 fun c ↦ chartL_ae A hD hDs μ p i c w]
    with y h₁ h₂ h₃
  rw [h₁]
  calc
    _ = ∑ c, ((finBasis ℝ (ℂ →L[ℝ] F)).coord c
          (complexAntilinearPartL (A.sectionChartData.chartDerivL μ p i w y)) +
        (finBasis ℝ (ℂ →L[ℝ] F)).coord c
          (A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y))) •
        finBasis ℝ (ℂ →L[ℝ] F) c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact congrArg (· • _) ((h₂ c).trans ((congrArg
        (fun f : Lp ℝ p (μ.restrict (A.sectionChartData.image i)) ↦ (f : ℂ → ℝ) y)
        (Wkp.value_zero (chartL A hD hDs μ p i c w))).trans (h₃ c)))
    _ = _ := by
      simp only [Basis.coord_apply, ← Finsupp.add_apply, ← map_add, Basis.sum_repr]

include hD in
omit [T2Space M] in
/-- The pointwise identity behind the compatibility of the realization on overlaps: if
`X' = g ∘ X ∘ dτ + (Dg) v` and `v' = g v`, then `∂bar X' + Z' v' = g ∘ (∂bar X + Z v) ∘ dτ`. -/
private theorem chartData_overlap_eq {i i' : Fin A.n} {y : ℂ} (hy : y ∈ A.overlap i i')
    {X X' : ℂ →L[ℝ] F} {v v' : F}
    (hX : X' = ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        (X.comp (fderiv ℝ (A.transition i i') y)) +
      (fderiv ℝ (fun z ↦ ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) :
        F →L[ℝ] F)) y).flip v)
    (hv : v' = ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F) v) :
    complexAntilinearPartL X' + A.chartZeroOrder D i' y v' =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((complexAntilinearPartL X + A.chartZeroOrder D i (A.transition i i' y) v).comp
          (fderiv ℝ (A.transition i i') y)) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have hcoord := (A.contDiffOn_coordChangeL_transferDomain (n := 1) i i').mono
    (A.overlap_subset_transferDomain i i')
  have hd : DifferentiableAt ℝ (fun z ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
      ((A.chart i').symm z) : F →L[ℝ] F)) y :=
    (hcoord.differentiableOn one_ne_zero y hy).differentiableAt
      ((A.isOpen_overlap i i').mem_nhds hy)
  have hfd : fderiv ℝ (fun z ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) y =
      (fderiv ℝ (fun z ↦ ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) :
        F →L[ℝ] F)) y).flip v := by
    ext u
    exact fderiv_clm_apply_const_apply hd v u
  have key : complexAntilinearPartL (fderiv ℝ
        (fun z ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) y) +
      A.chartZeroOrder D i' y (((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) :
        F →L[ℝ] F) v) =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((A.chartZeroOrder D i (A.transition i i' y) v).comp (fderiv ℝ (A.transition i i') y)) :=
    A.complexAntilinearPartL_fderiv_coordChangeL_add_chartZeroOrder hD hy v
  rw [hX, hv, map_add, A.complexAntilinearPartL_coordChangeL_comp hy, add_assoc, ← hfd, key,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

include hD in
/-- **Compatibility on overlaps.** The chart data of the realization of an order-one Sobolev
section satisfy the cocycle relation of one-forms on the overlap of every two charts: the term
`∂bar g` produced by differentiating the coordinate change `g` of `V` is the difference of the
zeroth-order terms of the two charts. -/
private theorem compatible_dataL (w : A.sectionChartData.sobolevSections μ p 1) (i i' : Fin A.n) :
    A.tangentHom.sectionChartData.Compatible μ p 0 (dataL A hD hDs μ p w) i i' := by
  have hC := A.aeTransition_sectionChartData μ
  have h₁ := ae_restrict_of_ae_restrict_of_subset (A.overlap_subset_image i i')
    (chartValueL_dataL_ae A hD hDs μ p w i')
  have h₂ := (A.sectionChartData.aeTransition_iff.1 hC) (i := i) (i' := i')
    (chartValueL_dataL_ae A hD hDs μ p w i)
  have h₃ := (A.sectionChartData.compatible_iff μ p 1).1
    (SectionChartData.compatible_of_mem hC w.property i i')
  refine (A.tangentHom.sectionChartData.compatible_iff μ p 0).2 ?_
  refine (ae_overlap_tangentHom_iff A μ i i').2 ?_
  filter_upwards [h₁, h₂, h₃, chartDerivL_ae_overlap A μ p w i i',
    ae_restrict_mem (A.isOpen_overlap i i').measurableSet] with y h₁ h₂ h₃ h₄ hy
  rw [A.sectionChartData_transition_of_mem hy] at h₂
  rw [A.sectionChartData_coordChange_of_mem hy, A.sectionChartData_transition_of_mem hy] at h₃
  rw [sectionChartData_transition_tangentHom A hy,
    sectionChartData_coordChange_tangentHom_apply A hy, h₁, h₂]
  exact chartData_overlap_eq A hD hy h₄ h₃

include hD in
/-- The components of the realization of an order-one Sobolev section are those of a one-form. -/
private theorem dataL_mem (w : A.sectionChartData.sobolevSections μ p 1) :
    dataL A hD hDs μ p w ∈ A.tangentHom.sectionChartData.sobolevSections μ p 0 :=
  (SectionChartData.mem_sobolevSections_iff_forall_compatible
    (A.tangentHom.aeTransition_sectionChartData μ)).2 fun i i' ↦
      compatible_dataL A hD hDs μ p w i i'

include hD in
/-- The components of the realization of an order-one Sobolev section are those of a
`(0,1)`-form: both `∂bar uᵢ` and the zeroth-order term are complex antilinear. -/
private theorem dataL_mem_zeroOne (w : A.sectionChartData.sobolevSections μ p 1) :
    (⟨dataL A hD hDs μ p w, dataL_mem A hD hDs μ p w⟩ : SobolevSection A.tangentHom μ p 0) ∈
      zeroOneSobolevSections A μ p 0 := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  refine mem_zeroOneSobolevSections_iff.2 fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
  filter_upwards [chartValueL_dataL_ae A hD hDs μ p w i,
    ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hy v
  rw [h]
  simp only [add_apply, complexAntilinearPartL_apply_I_smul,
    A.chartZeroOrder_apply_I_smul hD hy, smul_add, neg_add]

include hD in
/-- **The realization of a smooth real Cauchy–Riemann operator** `D` as a bounded operator
`W^{1,p}(Σ, V) → L^p(Σ, Λ^{0,1} ⊗ V)`, for `1 ≤ p ≤ ∞`. In chart `i` it sends a Sobolev section
with chart data `uᵢ` to `∂bar uᵢ + Zᵢ uᵢ`, for the weak derivative of `uᵢ` and the zeroth-order term
`Zᵢ` of `D` in chart `i` (`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ae`); on smooth
sections it is `D`
(`TauCeti.IsRealCauchyRiemannOperator.chartValueL_sobolevL_ofContMDiffSection_ae`). -/
def sobolevL : SobolevSection A μ p 1 →L[ℝ] zeroOneSobolevSections A μ p 0 :=
  (((dataL A hD hDs μ p).comp (A.sectionChartData.sobolevSections μ p 1).subtypeL).codRestrict
    (A.tangentHom.sectionChartData.sobolevSections μ p 0) (dataL_mem A hD hDs μ p)).codRestrict
      (zeroOneSobolevSections A μ p 0) (dataL_mem_zeroOne A hD hDs μ p)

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
        A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y) := by
  filter_upwards [chartValueL_dataL_ae A hD hDs μ p w i,
    (A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w).ae_eq hDu] with y h hy
  rw [← hy]
  exact h

/-- **Agreement on smooth sections.** The realization of `D` sends the Sobolev section of a `C¹`
section `s` to the `(0,1)`-form whose chart data are the readings of `D s`. -/
theorem chartValueL_sobolevL_ofContMDiffSection_ae (s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        ((hD.sobolevL A hDs μ p (SobolevSection.ofContMDiffSection A μ p 1 s) :
          SobolevSection A.tangentHom μ p 0) : A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (D s) := by
  have : ∀ x, ContinuousSMul ℂ (V x) := VectorBundle.continuousSMul ℂ F V
  have hcoord := SobolevSection.chartValueL_ofContMDiffSection_ae A μ p 1 s i
  have hc : ContDiffOn ℝ 1 (A.coord i s) (A.image i) :=
    (A.contDiffOn_coord s.contMDiff i).mono
      (A.image_subset_target_inter_preimage_baseSet i)
  filter_upwards [chartValueL_sobolevL_ae A hD hDs μ p _
      ((hc.hasWeakFDerivOn_fderiv (μ := μ) (Ω := A.image i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hc' hy
  rw [h, hc']
  exact (A.coord_tangentHom_eq_complexAntilinearPartL_fderiv_add_chartZeroOrder hD hy
    ((s.contMDiff _).mdifferentiableAt one_ne_zero)).symm

/-- **The realization on smooth sections.** If `D s` is a continuous one-form `η` for a `C¹`
section `s`, then the realization of `D` sends the Sobolev section of `s` to the Sobolev section of
`η`. -/
theorem coe_sobolevL_ofContMDiffSection {s : Cₛ^1⟮𝓘(ℝ, ℂ); F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, ℂ); ℂ →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x⟯}
    (h : ∀ x, D s x = η x) :
    (hD.sobolevL A hDs μ p (SobolevSection.ofContMDiffSection A μ p 1 s) :
        SobolevSection A.tangentHom μ p 0) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p 0 η := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
  filter_upwards [chartValueL_sobolevL_ofContMDiffSection_ae A hD hDs μ p s i,
    (SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom μ p 0 η i).filter_mono
      (ae_mono (Measure.restrict_mono (by rw [A.image_tangentHom i]) le_rfl))]
    with y h₁ h₂
  rw [h₁, h₂]
  exact congrArg (fun σ ↦ A.tangentHom.coord i σ y) (funext h)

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
