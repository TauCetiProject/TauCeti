/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Analysis.Sobolev.Wkp.SmoothCoefficients
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Transfer
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Covariant derivatives on Sobolev sections and the connection norm

Let `M` be a smooth manifold without boundary modelled on a finite-dimensional real inner product
space `E`, and `V → M` a smooth real vector bundle with finite-dimensional model fibre `F` and a
finite bundle atlas `A` (so `M` is compact). A smooth covariant derivative `∇` on `V` extends to a
bounded operator

`∇ : W^{1,p}(V) → L^p(T*M ⊗ V)`

from the Sobolev space `TauCeti.SobolevSection A μ p 1` of sections to the space
`TauCeti.SobolevSection A.tangentHom μ p 0` of `Lᵖ` one-forms with values in `V`, for every
`1 ≤ p ≤ ∞` (`IsCovariantDerivativeOn.sobolevL`). In chart `i` a smooth section with reading `sᵢ`
is sent to `d sᵢ + Zᵢ sᵢ`, where `Zᵢ` is the connection form of `∇` in the frame of chart `i`
(`IsCovariantDerivativeOn.coord_tangentHom_eq_fderiv_add_chartZeroOrder`). The realization applies
the same formula to the chart data `uᵢ` of a Sobolev section, with the weak derivative of `uᵢ` in
place of the derivative (`IsCovariantDerivativeOn.chartValueL_sobolevL_ae`); these chart data are
the components of a one-form because the term `d g` produced by the coordinate change `g` of `V` on
an overlap is exactly the difference of the connection forms of the two charts
(`IsCovariantDerivativeOn.fderiv_coordChangeL_add_chartZeroOrder`). On smooth sections the
realization is `∇` (`IsCovariantDerivativeOn.coe_sobolevL_ofContMDiffSection`). The construction
parallels the realization of real Cauchy–Riemann operators on closed surfaces
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`), whose leading part is the complex antilinear part
`∂bar` of the derivative rather than the whole derivative.

**The connection norm.** The finite-chart norm of `W^{1,p}(V)` controls the weak derivatives of
the chart data. Measuring the derivative through `∇` instead gives an equivalent norm: there is `C`
with

`‖u‖_{W^{1,p}} ≤ C (‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ})`

for every `u ∈ W^{1,p}(V)` (`IsCovariantDerivativeOn.exists_norm_le_mul_norm_add_norm_sobolevL`),
while `‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ} ≤ C' ‖u‖_{W^{1,p}}` holds because both maps are bounded. Here `‖u‖_{Lᵖ}`
is the norm of `u` in `W^{0,p}(V)` and `‖∇u‖_{Lᵖ}` that of `∇u` in `W^{0,p}(T*M ⊗ V)`, both
measured in the charts of `A`. Indeed, in chart `i` the weak derivative of `uᵢ` is
`(∇u)ᵢ - Zᵢ uᵢ`, and the connection form `Zᵢ` is bounded on the chart image.

## Main definitions

* `IsCovariantDerivativeOn.sobolevL`: the bounded realization of a smooth covariant derivative
  from `W^{1,p}` sections to `Lᵖ` one-forms.

## Main results

* `IsCovariantDerivativeOn.chartValueL_sobolevL_ae`: in chart `i` the realization is
  `Duᵢ + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `IsCovariantDerivativeOn.chartValueL_sobolevL_ofContMDiffSection_ae`,
  `IsCovariantDerivativeOn.coe_sobolevL_ofContMDiffSection`: on `C¹` sections the realization is
  `∇`.
* `IsCovariantDerivativeOn.exists_norm_le_mul_norm_add_norm_sobolevL`: the finite-chart norm of
  `W^{1,p}(V)` is bounded by the connection norm `‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ}`.

## References

* R. A. Adams and J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003, Chapter 3
  (Sobolev spaces as spaces of weak derivatives).
* E. Hebey, *Nonlinear Analysis on Manifolds: Sobolev Spaces and Inequalities*, Courant Lecture
  Notes **5**, AMS, 1999, Chapter 2 (Sobolev spaces of a compact manifold defined by covariant
  derivatives, and their description in charts).
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set TauCeti TauCeti.FiniteBundleAtlas
open scoped Manifold ContDiff ENNReal NNReal

universe u

namespace IsCovariantDerivativeOn

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  {cov : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}
  (hcov : IsCovariantDerivativeOn F cov) (hs : ContMDiffCovariantDerivativeOn F ∞ cov univ)
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-! ### The realization -/

include hcov hs in
/-- The zeroth-order term `Zᵢ` of `∇` in chart `i`, applied to the components of an order-one
tuple: the multiplier `TauCeti.Wkp.contDiffOnCLMApplyL` by the smooth coefficient, after forgetting
the weak derivatives of each component. -/
private def zeroOrderL (i : Fin A.n) :
    A.sectionChartData.SobolevData μ p 1 →L[ℝ]
      (Fin (finrank ℝ (E →L[ℝ] F)) → Wkp μ (A.sectionChartData.image i) p 0) :=
  (Wkp.contDiffOnCLMApplyL (Omega := A.sectionChartData.image i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
    (A.isCompact_closure_image i)
    (A.closure_image_subset_target_inter_preimage_baseSet i) 0 (finBasis ℝ F)
    (finBasis ℝ (E →L[ℝ] F)) (hcov.contDiffOn_chartZeroOrder hs A i)).comp
    ((ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p 1) i))

/-- The components of the zeroth-order term are, almost everywhere, those of the connection form
applied to the chart data. -/
private theorem zeroOrderL_apply_ae (i : Fin A.n) (w : A.sectionChartData.SobolevData μ p 1) :
    ∀ᵐ y ∂μ.restrict (A.sectionChartData.image i), ∀ c,
      Wkp.value 0 (zeroOrderL hcov hs A μ p i w c) y =
        (finBasis ℝ (E →L[ℝ] F)).repr (A.chartZeroOrder cov i y
          (A.sectionChartData.chartValueL μ p 1 i w y)) c := by
  refine ae_all_iff.2 fun c ↦ ?_
  have hvalues :
      (ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL
        (mu := μ) (Omega := A.sectionChartData.image i) (p := p) 0)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.sectionChartData.n ↦
          ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p 1) i) w) =
        fun j ↦ Wkp.lowerOrderL 0 (w i j) := by
    funext j
    simp only [ContinuousLinearMap.coe_piMap', Pi.map_apply]
    -- The explicit chart-data index keeps the native product-space instances aligned.
    exact congrArg (fun u : Fin (finrank ℝ F) → Wkp μ (A.sectionChartData.image i) p 1 ↦
      Wkp.lowerOrderL 0 (u j)) (ContinuousLinearMap.proj_apply (R := ℝ)
        (φ := fun i : Fin A.sectionChartData.n ↦
          ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p 1) i w)
  have hz := Wkp.value_contDiffOnCLMApplyL_ae (mu := μ) (Omega := A.sectionChartData.image i)
    (p := p) (g := A.chartZeroOrder cov i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
    (A.isCompact_closure_image i)
    (A.closure_image_subset_target_inter_preimage_baseSet i) 0 (finBasis ℝ F)
    (finBasis ℝ (E →L[ℝ] F)) (hcov.contDiffOn_chartZeroOrder hs A i)
    (fun j ↦ Wkp.lowerOrderL 0 (w i j)) c
  -- the chart value of the lowered tuple is that of `w` (`chartValueL_lowerOrderL`)
  filter_upwards [hz, A.sectionChartData.chartValueL_apply_ae μ p 0 i
    (fun i j ↦ Wkp.lowerOrderL 0 (w i j))] with y hy hv
  simp only [zeroOrderL, ContinuousLinearMap.comp_apply, hvalues, hy,
    ← A.sectionChartData.chartValueL_lowerOrderL μ p 0 i w, hv]

/-- The `c`th component in chart `i` of the realization, on the image of chart `i`: the `c`th
component of the weak derivative of `uᵢ`, plus the matrix of the connection form applied to the
components of `uᵢ`. -/
private def chartL (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    A.sectionChartData.SobolevData μ p 1 →L[ℝ] Lp ℝ p (μ.restrict (A.sectionChartData.image i)) :=
  ((LinearMap.toContinuousLinearMap ((finBasis ℝ (E →L[ℝ] F)).coord c)).compLpL p _).comp
      (A.sectionChartData.chartDerivL μ p i) +
    (ContinuousLinearMap.proj c).comp (zeroOrderL hcov hs A μ p i)

/-- The components of the realization, before restricting to Sobolev sections. -/
private def dataL :
    A.sectionChartData.SobolevData μ p 1 →L[ℝ] A.tangentHom.sectionChartData.SobolevData μ p 0 :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun c ↦
    (Wkp.restrictL (sectionChartData_image_tangentHom A i).le 0).comp (chartL hcov hs A μ p i c)

/-- The `c`th component of the realization is, almost everywhere on the chart image, the
coordinate of the weak derivative plus the connection form applied to the actual chart value. -/
private theorem chartL_ae (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F)))
    (w : A.sectionChartData.SobolevData μ p 1) :
    (chartL hcov hs A μ p i c w : E → ℝ) =ᵐ[μ.restrict (A.image i)] fun y ↦
      (finBasis ℝ (E →L[ℝ] F)).coord c (A.sectionChartData.chartDerivL μ p i w y) +
        (finBasis ℝ (E →L[ℝ] F)).coord c
          (A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p 1 i w y)) := by
  filter_upwards [Lp.coeFn_add (((LinearMap.toContinuousLinearMap
      ((finBasis ℝ (E →L[ℝ] F)).coord c)).compLpL p _) (A.sectionChartData.chartDerivL μ p i w))
      (zeroOrderL hcov hs A μ p i w c),
    ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ.restrict (A.sectionChartData.image i))
      (LinearMap.toContinuousLinearMap ((finBasis ℝ (E →L[ℝ] F)).coord c))
      (A.sectionChartData.chartDerivL μ p i w),
    zeroOrderL_apply_ae hcov hs A μ p i w] with y h₁ h₂ h₃
  simp only [chartL, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h₁, Pi.add_apply, h₂, ← Wkp.value_zero (zeroOrderL hcov hs A μ p i w c), h₃ c]
  simp only [LinearMap.coe_toContinuousLinearMap', Basis.coord_apply]

/-- **The chart formula of the realization.** In chart `i`, the chart data of the realization of
an order-one tuple `w` are `Duᵢ + Zᵢ uᵢ` almost everywhere, where `uᵢ` are the chart data of `w` and
`Duᵢ` is their weak derivative `chartDerivL`. -/
private theorem chartValueL_dataL_ae (w : A.sectionChartData.SobolevData μ p 1) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i (dataL hcov hs A μ p w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        A.sectionChartData.chartDerivL μ p i w y +
          A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p 1 i w y) := by
  have h₀ := (ae_image_tangentHom_iff A μ i).1
    (A.tangentHom.sectionChartData.chartValueL_apply_ae μ p 0 i (dataL hcov hs A μ p w))
  have hres := (ae_image_tangentHom_iff A μ i).1 <| ae_all_iff.2 fun c ↦
    Wkp.value_restrictL_ae (sectionChartData_image_tangentHom A i).le 0
      (chartL hcov hs A μ p i c w)
  filter_upwards [h₀, hres, ae_all_iff.2 fun c ↦ chartL_ae hcov hs A μ p i c w]
    with y h₁ h₂ h₃
  rw [h₁]
  calc
    _ = ∑ c, ((finBasis ℝ (E →L[ℝ] F)).coord c (A.sectionChartData.chartDerivL μ p i w y) +
        (finBasis ℝ (E →L[ℝ] F)).coord c
          (A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p 1 i w y))) •
        finBasis ℝ (E →L[ℝ] F) c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact congrArg (· • _) ((h₂ c).trans ((congrArg
        (fun f : Lp ℝ p (μ.restrict (A.sectionChartData.image i)) ↦ (f : E → ℝ) y)
        (Wkp.value_zero (chartL hcov hs A μ p i c w))).trans (h₃ c)))
    _ = _ := by
      simp only [Basis.coord_apply, ← Finsupp.add_apply, ← map_add, Basis.sum_repr]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
include hcov in
/-- The pointwise identity behind the compatibility of the realization on overlaps: if
`X' = g ∘ X ∘ dτ + (dg) v` and `v' = g v`, then `X' + Z' v' = g ∘ (X + Z v) ∘ dτ`. -/
private theorem chartData_overlap_eq [IsManifold 𝓘(ℝ, E) 1 M]
    [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i')
    {X X' : E →L[ℝ] F} {v v' : F}
    (hX : X' = ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        (X.comp (fderiv ℝ (A.transition i i') y)) +
      (fderiv ℝ (fun z ↦ ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) :
        F →L[ℝ] F)) y).flip v)
    (hv : v' = ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F) v) :
    X' + A.chartZeroOrder cov i' y v' =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((X + A.chartZeroOrder cov i (A.transition i i' y) v).comp
          (fderiv ℝ (A.transition i i') y)) := by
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
  have key : fderiv ℝ
        (fun z ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) y +
      A.chartZeroOrder cov i' y (((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) :
        F →L[ℝ] F) v) =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((A.chartZeroOrder cov i (A.transition i i' y) v).comp (fderiv ℝ (A.transition i i') y)) :=
    fderiv_coordChangeL_add_chartZeroOrder A (hcov.mono (subset_univ _)) hy v
  rw [hX, hv, add_assoc, ← hfd, key, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]

/-- **Compatibility on overlaps.** The chart data of the realization of an order-one Sobolev
section satisfy the cocycle relation of one-forms on the overlap of every two charts: the term
`d g` produced by differentiating the coordinate change `g` of `V` is the difference of the
connection forms of the two charts. -/
private theorem compatible_dataL (w : A.sectionChartData.sobolevSections μ p 1) (i i' : Fin A.n) :
    A.tangentHom.sectionChartData.Compatible μ p 0 (dataL hcov hs A μ p w) i i' := by
  have hC := A.aeTransition_sectionChartData μ
  have h₁ := ae_restrict_of_ae_restrict_of_subset (A.overlap_subset_image i i')
    (chartValueL_dataL_ae hcov hs A μ p w i')
  have h₂ := (A.sectionChartData.aeTransition_iff.1 hC) (i := i) (i' := i')
    (chartValueL_dataL_ae hcov hs A μ p w i)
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
  exact chartData_overlap_eq hcov A hy h₄ h₃

/-- The components of the realization of an order-one Sobolev section are those of a one-form. -/
private theorem dataL_mem (w : A.sectionChartData.sobolevSections μ p 1) :
    dataL hcov hs A μ p w ∈ A.tangentHom.sectionChartData.sobolevSections μ p 0 :=
  (SectionChartData.mem_sobolevSections_iff_forall_compatible
    (A.tangentHom.aeTransition_sectionChartData μ)).2 fun i i' ↦
      compatible_dataL hcov hs A μ p w i i'

include hcov hs in
/-- **The realization of a smooth covariant derivative** `∇` as a bounded operator
`W^{1,p}(V) → Lᵖ(T*M ⊗ V)`, for `1 ≤ p ≤ ∞`. In chart `i` it sends a Sobolev section with chart
data `uᵢ` to `Duᵢ + Zᵢ uᵢ`, for the weak derivative `Duᵢ` of `uᵢ` and the connection form `Zᵢ` of
`∇` in chart `i` (`IsCovariantDerivativeOn.chartValueL_sobolevL_ae`); on smooth sections it is `∇`
(`IsCovariantDerivativeOn.chartValueL_sobolevL_ofContMDiffSection_ae`). -/
def sobolevL : SobolevSection A μ p 1 →L[ℝ] SobolevSection A.tangentHom μ p 0 :=
  ((dataL hcov hs A μ p).comp (A.sectionChartData.sobolevSections μ p 1).subtypeL).codRestrict
    (A.tangentHom.sectionChartData.sobolevSections μ p 0) (dataL_mem hcov hs A μ p)

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
with chart data `uᵢ` is `Duᵢ + Zᵢ uᵢ` almost everywhere on the image of the chart, where `Duᵢ` is
any weak derivative of `uᵢ` and `Zᵢ` is the connection form of `∇` in chart `i`. -/
theorem chartValueL_sobolevL_ae (w : SobolevSection A μ p 1) {i : Fin A.n} {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p 1 i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Du y + A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p 1 i w y) := by
  filter_upwards [chartValueL_dataL_ae hcov hs A μ p w i,
    (A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w).ae_eq hDu] with y h hy
  rw [← hy]
  exact h

/-- **Agreement on smooth sections.** The realization of `∇` sends the Sobolev section of a `C¹`
section `s` to the one-form whose chart data are the readings of `∇ s`. -/
theorem chartValueL_sobolevL_ofContMDiffSection_ae (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (hcov.sobolevL hs A μ p (SobolevSection.ofContMDiffSection A μ p 1 s) :
          A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (cov s) := by
  have hcoord := SobolevSection.chartValueL_ofContMDiffSection_ae A μ p 1 s i
  have hc : ContDiffOn ℝ 1 (A.coord i s) (A.image i) :=
    (A.contDiffOn_coord s.contMDiff i).mono
      (A.image_subset_target_inter_preimage_baseSet i)
  filter_upwards [chartValueL_sobolevL_ae hcov hs A μ p _
      ((hc.hasWeakFDerivOn_fderiv (μ := μ) (Ω := A.image i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hc' hy
  rw [h, hc']
  exact (coord_tangentHom_eq_fderiv_add_chartZeroOrder A (hcov.mono (subset_univ _)) hy
    ((s.contMDiff _).mdifferentiableAt one_ne_zero)).symm

/-- **The realization on smooth sections.** If `∇ s` is a continuous one-form `η` for a `C¹`
section `s`, then the realization of `∇` sends the Sobolev section of `s` to the Sobolev section of
`η`. -/
theorem coe_sobolevL_ofContMDiffSection {s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); E →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯}
    (h : ∀ x, cov s x = η x) :
    hcov.sobolevL hs A μ p (SobolevSection.ofContMDiffSection A μ p 1 s) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p 0 η := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
  filter_upwards [chartValueL_sobolevL_ofContMDiffSection_ae hcov hs A μ p s i,
    (SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom μ p 0 η i).filter_mono
      (ae_mono (Measure.restrict_mono (by rw [A.image_tangentHom i]) le_rfl))]
    with y h₁ h₂
  rw [h₁, h₂]
  exact congrArg (fun σ ↦ A.tangentHom.coord i σ y) (funext h)

/-! ### The connection norm -/

/-- In chart `i`, the weak derivative of the chart data of an order-one Sobolev section is
controlled by the chart data of its covariant derivative and by its own chart data: the weak
derivative is `(∇u)ᵢ - Zᵢ uᵢ`. -/
private theorem exists_norm_chartDerivL_le (i : Fin A.n) :
    ∃ C, 0 ≤ C ∧ ∀ w : SobolevSection A μ p 1,
      ‖A.sectionChartData.chartDerivL μ p i w‖ ≤
        ‖A.tangentHom.sectionChartData.chartValueL μ p 0 i
          (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0)‖ +
        C * ‖A.sectionChartData.chartValueL μ p 1 i w‖ := by
  obtain ⟨C, hC⟩ := A.exists_norm_chartZeroOrder_apply_le_of_continuousOn
    (hcov.contDiffOn_chartZeroOrder hs A i).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w ↦ ?_⟩
  -- Read `∇u` in chart `i` as an `Lᵖ` function on the chart image of `A`, rather than on that of
  -- the atlas of one-forms; the two images are the same set.
  have hν : μ.restrict (A.tangentHom.sectionChartData.image i : Set E) =
      μ.restrict (A.sectionChartData.image i : Set E) := by
    rw [sectionChartData_image_tangentHom, A.sectionChartData_image]
  have hG : MemLp (⇑(A.tangentHom.sectionChartData.chartValueL μ p 0 i
      (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0))) p
      (μ.restrict (A.sectionChartData.image i : Set E)) := by
    rw [← hν]
    exact Lp.memLp _
  have hnorm : ‖hG.toLp‖ = ‖(A.tangentHom.sectionChartData.chartValueL μ p 0 i
      (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0))‖ := by
    rw [Lp.norm_toLp, Lp.norm_def]
    exact congrArg (fun ν ↦ (eLpNorm (⇑(A.tangentHom.sectionChartData.chartValueL μ p 0 i
      (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0))) p ν).toReal)
      hν.symm
  rw [← hnorm]
  have key := Lp.norm_le_add_of_ae_norm_le (f := A.sectionChartData.chartDerivL μ p i w)
    (g := hG.toLp) (h := A.sectionChartData.chartValueL μ p 1 i w) zero_le_one (le_max_right C 0)
    ?_
  · rwa [one_mul] at key
  have himage : (A.sectionChartData.image i : Set E) = A.image i := by
    rw [A.sectionChartData_image]
  have hD := chartValueL_sobolevL_ae hcov hs A μ p w
    (A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset himage.subset hD, hG.coeFn_toLp,
    ae_restrict_mem (A.sectionChartData.image i).isOpen.measurableSet] with y h₁ h₂ hy
  rw [one_mul, h₂, h₁]
  have hZ := hC y (subset_closure (himage.subset hy)) (A.sectionChartData.chartValueL μ p 1 i w y)
  generalize A.sectionChartData.chartDerivL μ p i w y = d
  generalize A.sectionChartData.chartValueL μ p 1 i w y = u at hZ ⊢
  calc ‖d‖ = ‖(d + A.chartZeroOrder cov i y u) - A.chartZeroOrder cov i y u‖ := by
        rw [add_sub_cancel_right]
    _ ≤ ‖d + A.chartZeroOrder cov i y u‖ + ‖A.chartZeroOrder cov i y u‖ := norm_sub_le _ _
    _ ≤ ‖d + A.chartZeroOrder cov i y u‖ + max C 0 * ‖u‖ := by
        linarith [mul_le_mul_of_nonneg_right (le_max_left C 0) (norm_nonneg u)]

include hcov hs in
/-- **The finite-chart norm is bounded by the connection norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas, there is `C` with
`‖u‖_{W^{1,p}} ≤ C (‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ})` for every `u ∈ W^{1,p}(V)`, where `‖u‖_{Lᵖ}` is the norm
of `u` in `W^{0,p}(V)` and `‖∇u‖_{Lᵖ}` that of its covariant derivative in `W^{0,p}(T*M ⊗ V)`. -/
theorem exists_norm_le_mul_norm_add_norm_sobolevL :
    ∃ C, ∀ w : SobolevSection A μ p 1,
      ‖w‖ ≤ C * (‖A.sectionChartData.lowerOrderL μ p 0 w‖ + ‖hcov.sobolevL hs A μ p w‖) := by
  choose C hC0 hC using exists_norm_chartDerivL_le hcov hs A μ p
  -- The constant collects, chart by chart and component by component, the norms of the coordinate
  -- functional, of the chart-value maps and of the connection form.
  set c : Fin (finrank ℝ F) → ℝ := fun j ↦
    ‖LinearMap.toContinuousLinearMap ((finBasis ℝ F).coord j)‖ with hc
  set K : Fin A.n → ℝ := fun i ↦ ‖A.sectionChartData.chartValueL μ p 0 i‖ with hK
  set K' : Fin A.n → ℝ := fun i ↦ ‖A.tangentHom.sectionChartData.chartValueL μ p 0 i‖ with hK'
  refine ⟨∑ i, ∑ j, c j * ((1 + C i) * K i + K' i), fun w ↦ ?_⟩
  set a := ‖A.sectionChartData.lowerOrderL μ p 0 w‖ with ha
  set b := ‖hcov.sobolevL hs A μ p w‖ with hb
  have key (i : Fin A.n) (j : Fin (finrank ℝ F)) :
      ‖(w : A.sectionChartData.SobolevData μ p 1) i j‖ ≤
        c j * ((1 + C i) * K i + K' i) * (a + b) := by
    -- the chart data of `u` are those of `u` in `W^{0,p}`
    have hu : ‖A.sectionChartData.chartValueL μ p 1 i w‖ ≤ K i * a :=
      (congrArg norm (A.sectionChartData.chartValueL_coe_lowerOrderL μ p 0 w i)).symm.trans_le
        ((A.sectionChartData.chartValueL μ p 0 i).le_opNorm
          (A.sectionChartData.lowerOrderL μ p 0 w))
    have hG : ‖A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0)‖ ≤
          K' i * b :=
      (A.tangentHom.sectionChartData.chartValueL μ p 0 i).le_opNorm _
    have hCu := mul_le_mul_of_nonneg_left hu (hC0 i)
    have hpos : 0 ≤ (1 + C i) * K i * b + K' i * a := by
      have : 0 ≤ K i := by simp only [hK]; exact norm_nonneg _
      have : 0 ≤ K' i := by
        simp only [hK']; exact norm_nonneg (A.tangentHom.sectionChartData.chartValueL μ p 0 i)
      have : 0 ≤ a := by rw [ha]; exact norm_nonneg _
      have : 0 ≤ b := by rw [hb]; exact norm_nonneg _
      have : 0 ≤ 1 + C i := by linarith [hC0 i]
      positivity
    calc ‖(w : A.sectionChartData.SobolevData μ p 1) i j‖
        ≤ c j * (‖A.sectionChartData.chartValueL μ p 1 i w‖ +
            ‖A.sectionChartData.chartDerivL μ p i w‖) :=
          A.sectionChartData.norm_le_mul_norm_chartValueL_add_norm_chartDerivL μ p i w j
      _ ≤ c j * (((1 + C i) * K i + K' i) * (a + b)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by simp only [hc]; exact norm_nonneg _)
          linarith [hC i w]
      _ = c j * ((1 + C i) * K i + K' i) * (a + b) := (mul_assoc _ _ _).symm
  calc ‖w‖ ≤ ∑ i, ∑ j, c j * ((1 + C i) * K i + K' i) * (a + b) :=
        A.sectionChartData.norm_le_sum_of_norm_le μ p 1 key
    _ = _ := by simp only [Finset.sum_mul]

end IsCovariantDerivativeOn
