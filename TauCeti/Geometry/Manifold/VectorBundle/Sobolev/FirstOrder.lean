/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.SmoothCoefficients
public import TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.CovariantDerivative
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Chart.Deriv
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.ContMDiffSection
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Transfer

/-!
# First-order operators with smooth zeroth-order term on Sobolev sections

Let `V → M` be a smooth real vector bundle with finite-dimensional model fibre `F` and a finite
bundle atlas `A`, over a manifold modelled on a finite-dimensional real inner product space `E`.
Let `D` be an operator from sections of `V` to `V`-valued one-forms, with zeroth-order term
`Zᵢ = A.chartZeroOrder D i` in chart `i`, and let `L` be a continuous linear map of
`E →L[ℝ] F`, the leading part. If every `Zᵢ` is smooth near the chart image, and the formula
`L (d uᵢ) + Zᵢ uᵢ` is compatible with the change of charts, that formula realizes `D` as a bounded
operator

`W^{1,p}(V) → L^p(T*M ⊗ V)`

from the Sobolev space `TauCeti.SobolevSection A μ p 1` of sections to the space
`TauCeti.SobolevSection A.tangentHom μ p 0` of `Lᵖ` one-forms with values in `V`, for every
`1 ≤ p ≤ ∞` (`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`). The weak derivative of the chart data
`uᵢ` replaces the derivative. Compatibility with the change of charts asks, on the overlap of two
charts, for the coordinate change `g` of `V` and the chart transition `τ`, that

* `L (g ∘ X ∘ dτ) = g ∘ L X ∘ dτ` for every `X`, and
* `L (d (g v)) + Zᵢ' (g v) = g ∘ Zᵢ v ∘ dτ` for every `v`.

When `D` reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on smooth sections, the realization agrees
with `D` on them (`TauCeti.FiniteBundleAtlas.firstOrderSobolevL_ofContMDiffSection`).

Two operators are realized this way: a smooth covariant derivative, with `L` the identity
(`IsCovariantDerivativeOn.sobolevL`), and a smooth real Cauchy–Riemann operator on a closed
surface, with `L` the complex antilinear part `∂bar`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`). The realization from `W^{k+1,p}` to `W^{k,p}`,
for every `k`, is `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL`.

## Main definitions

* `TauCeti.FiniteBundleAtlas.zeroOrderL`: the zeroth-order term `Zᵢ` of `D` in chart `i`, as a
  bounded map from order-`k + 1` chart data to order-`k` components, at every order `k`.
* `TauCeti.FiniteBundleAtlas.firstOrderSobolevL`: the bounded realization of `L (d uᵢ) + Zᵢ uᵢ`
  from `W^{1,p}` sections to `Lᵖ` one-forms.

## Main results

* `TauCeti.FiniteBundleAtlas.zeroOrderL_apply_ae`: the components of the zeroth-order term are
  those of `Zᵢ uᵢ`.
* `TauCeti.FiniteBundleAtlas.lowerOrderL_zeroOrderL`: the zeroth-order term commutes with
  forgetting the highest weak derivative.
* `TauCeti.FiniteBundleAtlas.exists_norm_zeroOrderL_apply_le`: the zeroth-order term is bounded by
  the norm of the tuple with its highest weak derivative forgotten.
* `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevL_ae`: in chart `i` the realization is
  `L (Duᵢ) + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevL_ofContMDiffSection_ae`,
  `TauCeti.FiniteBundleAtlas.firstOrderSobolevL_ofContMDiffSection`: on `C¹` sections the
  realization is `D`.
-/

public section

noncomputable section

open Bundle MeasureTheory Module Set
open scoped Manifold ContDiff ENNReal

universe u

namespace TauCeti

namespace FiniteBundleAtlas

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  (A : FiniteBundleAtlas E M F V) (μ : Measure E) [μ.IsAddHaarMeasure] (p : ℝ≥0∞) [Fact (1 ≤ p)]
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x}

/-! ### The zeroth-order term -/

/-- The zeroth-order term `Zᵢ` of `D` in chart `i`, applied at order `k` to the components of a
tuple of order `k + 1`: the multiplier `TauCeti.Wkp.contDiffOnCLMApplyL` by the smooth coefficient
`Zᵢ`, after forgetting the highest weak derivative of each component. -/
def zeroOrderL (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
    A.sectionChartData.SobolevData μ p (k + 1) →L[ℝ]
      (Fin (finrank ℝ (E →L[ℝ] F)) → Wkp μ (A.sectionChartData.image i) p k) :=
  (Wkp.contDiffOnCLMApplyL (Omega := A.sectionChartData.image i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
    (A.isCompact_closure_image i)
    (A.closure_image_subset_target_inter_preimage_baseSet i) k (finBasis ℝ F)
    (finBasis ℝ (E →L[ℝ] F)) hZ).comp
    ((ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p (k + 1)) i))

/-- The zeroth-order term is the multiplier `TauCeti.Wkp.contDiffOnCLMApplyL` by `Zᵢ` applied to
the chart-`i` components of the tuple with their highest weak derivative forgotten. -/
theorem zeroOrderL_apply (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))
    (w : A.sectionChartData.SobolevData μ p (k + 1)) :
    A.zeroOrderL μ p k hZ w =
      Wkp.contDiffOnCLMApplyL (Omega := A.sectionChartData.image i)
        ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
        (A.isCompact_closure_image i)
        (A.closure_image_subset_target_inter_preimage_baseSet i) k (finBasis ℝ F)
        (finBasis ℝ (E →L[ℝ] F)) hZ
        (SectionChartData.SobolevData.mapL (fun _ ↦ Wkp.lowerOrderL k) w i) := by
  simp only [zeroOrderL, ContinuousLinearMap.comp_apply]
  congr 1
  funext j
  exact (SectionChartData.SobolevData.mapL_apply (fun _ ↦ Wkp.lowerOrderL k) w i j).symm

/-- The components of the zeroth-order term are, almost everywhere, those of `Zᵢ` applied to the
chart data. -/
theorem zeroOrderL_apply_ae (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))
    (w : A.sectionChartData.SobolevData μ p (k + 1)) :
    ∀ᵐ y ∂μ.restrict (A.sectionChartData.image i), ∀ c,
      Wkp.value k (A.zeroOrderL μ p k hZ w c) y =
        (finBasis ℝ (E →L[ℝ] F)).repr (A.chartZeroOrder D i y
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
    (finBasis ℝ (E →L[ℝ] F)) hZ (fun j ↦ Wkp.lowerOrderL k (w i j)) c
  -- the chart value of the lowered tuple is that of `w` (`chartValueL_lowerOrderL`)
  filter_upwards [hz, A.sectionChartData.chartValueL_apply_ae μ p k i
    (fun i j ↦ Wkp.lowerOrderL k (w i j))] with y hy hv
  simp only [zeroOrderL, ContinuousLinearMap.comp_apply, hvalues, hy,
    ← A.sectionChartData.chartValueL_lowerOrderL μ p k i w, hv]

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the zeroth-order
term of a tuple of order `k + 2` gives the zeroth-order term of the tuple regarded as one of order
`k + 1`. -/
theorem lowerOrderL_zeroOrderL (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))
    (w : A.sectionChartData.SobolevData μ p (k + 1 + 1)) (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    Wkp.lowerOrderL k (A.zeroOrderL μ p (k + 1) hZ w c) =
      A.zeroOrderL μ p k hZ (fun i j ↦ Wkp.lowerOrderL (k + 1) (w i j)) c := by
  refine Wkp.ext k (Lp.ext ?_)
  filter_upwards [A.zeroOrderL_apply_ae μ p (k + 1) hZ w,
    A.zeroOrderL_apply_ae μ p k hZ (fun i j ↦ Wkp.lowerOrderL (k + 1) (w i j))] with y h₁ h₂
  rw [Wkp.lowerOrderL_apply, ← Wkp.value_succ, h₁, h₂,
    A.sectionChartData.chartValueL_lowerOrderL μ p (k + 1) i w]

/-- **The zeroth-order term only sees one order less.** There is `K` such that every component of
the zeroth-order term `Zᵢ` applied to a tuple `w` of order `k + 1` has `W^{k,p}` norm at most `K`
times the norm of `w` with its highest weak derivative forgotten. -/
theorem exists_norm_zeroOrderL_apply_le (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
    ∃ K, ∀ (w : A.sectionChartData.SobolevData μ p (k + 1)) (c : Fin (finrank ℝ (E →L[ℝ] F))),
      ‖A.zeroOrderL μ p k hZ w c‖ ≤
        K * ‖SectionChartData.SobolevData.mapL (fun _ ↦ Wkp.lowerOrderL k) w‖ := by
  set T := Wkp.contDiffOnCLMApplyL (Omega := A.sectionChartData.image i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
    (A.isCompact_closure_image i)
    (A.closure_image_subset_target_inter_preimage_baseSet i) k (finBasis ℝ F)
    (finBasis ℝ (E →L[ℝ] F)) hZ (mu := μ) (p := p)
  refine ⟨‖T‖, fun w c ↦ ?_⟩
  calc ‖A.zeroOrderL μ p k hZ w c‖ ≤ ‖A.zeroOrderL μ p k hZ w‖ := norm_le_pi_norm _ c
    _ ≤ ‖T‖ * ‖(SectionChartData.SobolevData.mapL fun _ ↦ Wkp.lowerOrderL k) w i‖ := by
        rw [A.zeroOrderL_apply μ p k hZ w]
        exact T.le_opNorm _
    _ ≤ _ := mul_le_mul_of_nonneg_left
        (norm_le_pi_norm ((SectionChartData.SobolevData.mapL fun _ ↦ Wkp.lowerOrderL k) w) i)
        (norm_nonneg _)

/-! ### The realization -/

section Realization

variable (L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
  (hZ : ∀ i, ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
    ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))

/-- The `c`th component in chart `i` of the realization, on the image of chart `i`: the `c`th
component of `L` applied to the weak derivative of `uᵢ`, plus the matrix of `Zᵢ` applied to the
components of `uᵢ`. -/
private def chartL (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    A.sectionChartData.SobolevData μ p 1 →L[ℝ] Lp ℝ p (μ.restrict (A.sectionChartData.image i)) :=
  (((LinearMap.toContinuousLinearMap ((finBasis ℝ (E →L[ℝ] F)).coord c)).comp L).compLpL p _).comp
      (A.sectionChartData.chartDerivL μ p i) +
    (ContinuousLinearMap.proj c).comp (A.zeroOrderL μ p 0 (hZ i))

/-- The components of the realization, before restricting to Sobolev sections. -/
private def dataL :
    A.sectionChartData.SobolevData μ p 1 →L[ℝ] A.tangentHom.sectionChartData.SobolevData μ p 0 :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun c ↦
    (Wkp.restrictL (sectionChartData_image_tangentHom A i).le 0).comp (chartL A μ p L hZ i c)

/-- The `c`th component of the realization is, almost everywhere on the chart image, the
coordinate of `L` applied to the weak derivative plus `Zᵢ` applied to the actual chart value. -/
private theorem chartL_ae (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F)))
    (w : A.sectionChartData.SobolevData μ p 1) :
    (chartL A μ p L hZ i c w : E → ℝ) =ᵐ[μ.restrict (A.image i)] fun y ↦
      (finBasis ℝ (E →L[ℝ] F)).coord c (L (A.sectionChartData.chartDerivL μ p i w y)) +
        (finBasis ℝ (E →L[ℝ] F)).coord c
          (A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y)) := by
  filter_upwards [Lp.coeFn_add ((((LinearMap.toContinuousLinearMap
      ((finBasis ℝ (E →L[ℝ] F)).coord c)).comp L).compLpL p _)
        (A.sectionChartData.chartDerivL μ p i w)) (A.zeroOrderL μ p 0 (hZ i) w c),
    ContinuousLinearMap.coeFn_compLpL (p := p) (μ := μ.restrict (A.sectionChartData.image i))
      ((LinearMap.toContinuousLinearMap ((finBasis ℝ (E →L[ℝ] F)).coord c)).comp L)
      (A.sectionChartData.chartDerivL μ p i w),
    A.zeroOrderL_apply_ae μ p 0 (hZ i) w] with y h₁ h₂ h₃
  simp only [chartL, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  rw [h₁, Pi.add_apply, h₂, ← Wkp.value_zero (A.zeroOrderL μ p 0 (hZ i) w c), h₃ c]
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Basis.coord_apply]

/-- In chart `i`, the chart data of the realization of an order-one tuple `w` are
`L (Duᵢ) + Zᵢ uᵢ` almost everywhere, where `uᵢ` are the chart data of `w` and `Duᵢ` is their weak
derivative `chartDerivL`. -/
private theorem chartValueL_dataL_ae (w : A.sectionChartData.SobolevData μ p 1) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i (dataL A μ p L hZ w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        L (A.sectionChartData.chartDerivL μ p i w y) +
          A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y) := by
  have h₀ := (ae_image_tangentHom_iff A μ i).1
    (A.tangentHom.sectionChartData.chartValueL_apply_ae μ p 0 i (dataL A μ p L hZ w))
  have hres := (ae_image_tangentHom_iff A μ i).1 <| ae_all_iff.2 fun c ↦
    Wkp.value_restrictL_ae (sectionChartData_image_tangentHom A i).le 0 (chartL A μ p L hZ i c w)
  filter_upwards [h₀, hres, ae_all_iff.2 fun c ↦ chartL_ae A μ p L hZ i c w] with y h₁ h₂ h₃
  rw [h₁]
  calc
    _ = ∑ c, ((finBasis ℝ (E →L[ℝ] F)).coord c (L (A.sectionChartData.chartDerivL μ p i w y)) +
        (finBasis ℝ (E →L[ℝ] F)).coord c
          (A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y))) •
        finBasis ℝ (E →L[ℝ] F) c := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      exact congrArg (· • _) ((h₂ c).trans ((congrArg
        (fun f : Lp ℝ p (μ.restrict (A.sectionChartData.image i)) ↦ (f : E → ℝ) y)
        (Wkp.value_zero (chartL A μ p L hZ i c w))).trans (h₃ c)))
    _ = _ := by
      simp only [Basis.coord_apply, ← Finsupp.add_apply, ← map_add, Basis.sum_repr]

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)]
  (hL : ∀ ⦃i i' : Fin A.n⦄ ⦃y : E⦄, y ∈ A.overlap i i' → ∀ X : E →L[ℝ] F,
    L (((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        (X.comp (fderiv ℝ (A.transition i i') y))) =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((L X).comp (fderiv ℝ (A.transition i i') y)))
  (hZ' : ∀ ⦃i i' : Fin A.n⦄ ⦃y : E⦄, y ∈ A.overlap i i' → ∀ v : F,
    L (fderiv ℝ (fun z ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) y) +
      A.chartZeroOrder D i' y ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) v) =
    ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
      ((A.chartZeroOrder D i (A.transition i i' y) v).comp (fderiv ℝ (A.transition i i') y)))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
include hL hZ' in
/-- The pointwise identity behind the compatibility of the realization on overlaps: if
`X' = g ∘ X ∘ dτ + (dg) v` and `v' = g v`, then `L X' + Z' v' = g ∘ (L X + Z v) ∘ dτ`. -/
private theorem chartData_overlap_eq {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i')
    {X X' : E →L[ℝ] F} {v v' : F}
    (hX : X' = ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        (X.comp (fderiv ℝ (A.transition i i') y)) +
      (fderiv ℝ (fun z ↦ ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) :
        F →L[ℝ] F)) y).flip v)
    (hv : v' = ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F) v) :
    L X' + A.chartZeroOrder D i' y v' =
      ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y) : F →L[ℝ] F).comp
        ((L X + A.chartZeroOrder D i (A.transition i i' y) v).comp
          (fderiv ℝ (A.transition i i') y)) := by
  have hcoord := (A.contDiffOn_coordChangeL_transferDomain (n := 1) i i').mono
    (A.overlap_subset_transferDomain i i')
  have hd : DifferentiableAt ℝ (fun z ↦ ((A.triv i).coordChangeL ℝ (A.triv i')
      ((A.chart i').symm z) : F →L[ℝ] F)) y :=
    (hcoord.differentiableOn one_ne_zero y hy).differentiableAt
      ((A.isOpen_overlap i i').mem_nhds hy)
  -- the derivative of `z ↦ g z v` is that of `g` applied to `v`
  have hfd : fderiv ℝ (fun z ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) v) y =
      (fderiv ℝ (fun z ↦ ((A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm z) :
        F →L[ℝ] F)) y).flip v := by
    ext u
    exact fderiv_clm_apply_const_apply hd v u
  rw [hX, hv, map_add, hL hy, add_assoc, ← hfd, ContinuousLinearEquiv.coe_coe, hZ' hy,
    ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_add]

include hL hZ' in
/-- **Compatibility on overlaps.** The chart data of the realization of an order-one Sobolev
section satisfy the cocycle relation of one-forms on the overlap of every two charts: the term
`L (d g)` produced by differentiating the coordinate change `g` of `V` is the difference of the
zeroth-order terms of the two charts. -/
private theorem compatible_dataL (w : A.sectionChartData.sobolevSections μ p 1) (i i' : Fin A.n) :
    A.tangentHom.sectionChartData.Compatible μ p 0 (dataL A μ p L hZ w) i i' := by
  have hC := A.aeTransition_sectionChartData μ
  have h₁ := ae_restrict_of_ae_restrict_of_subset (A.overlap_subset_image i i')
    (chartValueL_dataL_ae A μ p L hZ w i')
  have h₂ := (A.sectionChartData.aeTransition_iff.1 hC) (i := i) (i' := i')
    (chartValueL_dataL_ae A μ p L hZ w i)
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
  exact chartData_overlap_eq A L hL hZ' hy h₄ h₃

include hL hZ' in
/-- The components of the realization of an order-one Sobolev section are those of a one-form. -/
private theorem dataL_mem (w : A.sectionChartData.sobolevSections μ p 1) :
    dataL A μ p L hZ w ∈ A.tangentHom.sectionChartData.sobolevSections μ p 0 :=
  (SectionChartData.mem_sobolevSections_iff_forall_compatible
    (A.tangentHom.aeTransition_sectionChartData μ)).2 fun i i' ↦
      compatible_dataL A μ p L hZ hL hZ' w i i'

/-- **The realization of a first-order operator** with leading part `L` and smooth zeroth-order
terms `Zᵢ`, as a bounded operator `W^{1,p}(V) → Lᵖ(T*M ⊗ V)`, for `1 ≤ p ≤ ∞`. In chart `i` it
sends a Sobolev section with chart data `uᵢ` to `L (Duᵢ) + Zᵢ uᵢ`, for the weak derivative `Duᵢ` of
`uᵢ` (`TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevL_ae`). The hypotheses `hL` and `hZ'`
make this formula compatible with the change of charts. -/
def firstOrderSobolevL : SobolevSection A μ p 1 →L[ℝ] SobolevSection A.tangentHom μ p 0 :=
  ((dataL A μ p L hZ).comp (A.sectionChartData.sobolevSections μ p 1).subtypeL).codRestrict
    (A.tangentHom.sectionChartData.sobolevSections μ p 0) (dataL_mem A μ p L hZ hL hZ')

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
with chart data `uᵢ` is `L (Duᵢ) + Zᵢ uᵢ` almost everywhere on the image of the chart, where `Duᵢ`
is any weak derivative of `uᵢ`. -/
theorem chartValueL_firstOrderSobolevL_ae (w : SobolevSection A μ p 1) {i : Fin A.n}
    {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p 1 i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (A.firstOrderSobolevL μ p L hZ hL hZ' w : A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        L (Du y) + A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p 1 i w y) := by
  filter_upwards [chartValueL_dataL_ae A μ p L hZ w i,
    (A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w).ae_eq hDu] with y h hy
  rw [← hy]
  exact h

variable {A μ p L hZ hL hZ'}

/-- **Agreement on smooth sections.** If `D` reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹`
sections `s`, the realization sends the Sobolev section of a `C¹` section `s` to the one-form whose
chart data are the readings of `D s`. -/
theorem chartValueL_firstOrderSobolevL_ofContMDiffSection_ae
    (hD : ∀ (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) {z : E}, z ∈ A.image i →
      A.tangentHom.coord i (D s) z =
        L (fderiv ℝ (A.coord i s) z) + A.chartZeroOrder D i z (A.coord i s z))
    (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (A.firstOrderSobolevL μ p L hZ hL hZ' (SobolevSection.ofContMDiffSection A μ p 1 s) :
          A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (D s) := by
  have hcoord := SobolevSection.chartValueL_ofContMDiffSection_ae A μ p 1 s i
  have hc : ContDiffOn ℝ 1 (A.coord i s) (A.image i) :=
    (A.contDiffOn_coord s.contMDiff i).mono
      (A.image_subset_target_inter_preimage_baseSet i)
  filter_upwards [A.chartValueL_firstOrderSobolevL_ae μ p L hZ hL hZ' _
      ((hc.hasWeakFDerivOn_fderiv (μ := μ) (Ω := A.image i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hc' hy
  rw [h, hc']
  exact (hD s i hy).symm

/-- **The realization on smooth sections.** If `D` reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on
`C¹` sections `s`, and `D s` is a continuous one-form `η` for a `C¹` section `s`, then the
realization sends the Sobolev section of `s` to the Sobolev section of `η`. -/
theorem firstOrderSobolevL_ofContMDiffSection
    (hD : ∀ (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) {z : E}, z ∈ A.image i →
      A.tangentHom.coord i (D s) z =
        L (fderiv ℝ (A.coord i s) z) + A.chartZeroOrder D i z (A.coord i s z))
    {s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); E →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯}
    (h : ∀ x, D s x = η x) :
    A.firstOrderSobolevL μ p L hZ hL hZ' (SobolevSection.ofContMDiffSection A μ p 1 s) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p 0 η := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun i ↦ (ae_image_tangentHom_iff A μ i).2 ?_
  filter_upwards
    [chartValueL_firstOrderSobolevL_ofContMDiffSection_ae (μ := μ) (p := p) hD s i,
    (SobolevSection.chartValueL_ofContMDiffSection_ae A.tangentHom μ p 0 η i).filter_mono
      (ae_mono (Measure.restrict_mono (by rw [A.image_tangentHom i]) le_rfl))]
    with y h₁ h₂
  rw [h₁, h₂]
  exact congrArg (fun σ ↦ A.tangentHom.coord i σ y) (funext h)

end Realization

end FiniteBundleAtlas

end TauCeti
