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
import TauCeti.LinearAlgebra.Matrix.ToLin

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

The same formula realizes `D` at every order, as a bounded operator

`W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`

(`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL`). The components of the weak derivative of
`uᵢ` are Sobolev functions of order `k` (`TauCeti.SectionChartData.chartDerivDataL`), on which `L`
acts by a constant matrix, and multiplication by `Zᵢ` is bounded on Sobolev functions of order `k`.
The chart data obtained in this way are, almost everywhere, those of the order-one realization of
the same section, so they are the chart data of a one-form. Multiplication by `Zᵢ` only involves
the section regarded as one of order `k`
(`TauCeti.FiniteBundleAtlas.exists_norm_zeroOrderL_le_norm_lowerOrderL`).

Two operators are realized this way: a smooth covariant derivative, with `L` the identity
(`IsCovariantDerivativeOn.sobolevL`, `IsCovariantDerivativeOn.sobolevSuccL`), and a smooth real
Cauchy–Riemann operator on a closed surface, with `L` the complex antilinear part `∂bar`
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`,
`TauCeti.IsRealCauchyRiemannOperator.sobolevSuccL`).

## Main definitions

* `TauCeti.FiniteBundleAtlas.zeroOrderMulL`: multiplication by the zeroth-order term `Zᵢ` of `D`
  in chart `i`, as a bounded map on order-`k` components.
* `TauCeti.FiniteBundleAtlas.zeroOrderL`: the zeroth-order term `Zᵢ` of `D` in chart `i`, as a
  bounded map from order-`k + 1` chart data to order-`k` components, at every order `k`.
* `TauCeti.FiniteBundleAtlas.firstOrderSobolevL`: the bounded realization of `L (d uᵢ) + Zᵢ uᵢ`
  from `W^{1,p}` sections to `Lᵖ` one-forms.
* `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL`: the same realization from `W^{k+1,p}`
  sections to `W^{k,p}` one-forms.

## Main results

* `TauCeti.FiniteBundleAtlas.value_zeroOrderMulL_ae`: the components of the multiplier by `Zᵢ` are,
  almost everywhere, those of `Zᵢ` applied to the values of the factors.
* `TauCeti.FiniteBundleAtlas.zeroOrderL_apply`, `TauCeti.FiniteBundleAtlas.zeroOrderL_apply_ae`:
  the zeroth-order term is the multiplier by `Zᵢ` applied to the lowered chart data, so its
  components are those of `Zᵢ uᵢ`.
* `TauCeti.FiniteBundleAtlas.lowerOrderL_zeroOrderL`: the zeroth-order term commutes with
  forgetting the highest weak derivative.
* `TauCeti.FiniteBundleAtlas.exists_norm_zeroOrderL_le_norm_lowerOrderL`: the zeroth-order term of
  a section of order `k + 1` is bounded by its `W^{k,p}` norm.
* `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevL_ae`: in chart `i` the realization is
  `L (Duᵢ) + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevL_ofContMDiffSection_ae`,
  `TauCeti.FiniteBundleAtlas.firstOrderSobolevL_ofContMDiffSection`: on `C¹` sections the
  realization is `D`.
* `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_apply`,
  `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevSuccL_ae`: the components and the chart
  formula `L (Duᵢ) + Zᵢ uᵢ` of the realization at order `k + 1`.
* `TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_zero`,
  `TauCeti.FiniteBundleAtlas.lowerOrdersL_firstOrderSobolevSuccL_add`,
  `TauCeti.FiniteBundleAtlas.lowerOrderL_firstOrderSobolevSuccL`: at `k = 0` it is
  `firstOrderSobolevL`, and it commutes with forgetting any number of weak derivatives.
* `TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae`: on
  `C^{k+1}` sections the realization at order `k + 1` is `D`.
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

/-- Multiplication by the zeroth-order term `Zᵢ` of `D` in chart `i` on order-`k` components: the
multiplier `TauCeti.Wkp.contDiffOnCLMApplyL` by the smooth coefficient `Zᵢ`, which is smooth on a
neighbourhood of the compact closure of the chart image. -/
def zeroOrderMulL (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
    (Fin (finrank ℝ F) → Wkp μ (A.sectionChartData.image i) p k) →L[ℝ]
      (Fin (finrank ℝ (E →L[ℝ] F)) → Wkp μ (A.sectionChartData.image i) p k) :=
  Wkp.contDiffOnCLMApplyL (Omega := A.sectionChartData.image i)
    ((A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet).uniqueDiffOn
    (A.isCompact_closure_image i)
    (A.closure_image_subset_target_inter_preimage_baseSet i) k (finBasis ℝ F)
    (finBasis ℝ (E →L[ℝ] F)) hZ

/-- The components of the multiplier by `Zᵢ` are, almost everywhere, those of `Zᵢ` applied to the
vector whose components are the values of the factors. -/
theorem value_zeroOrderMulL_ae (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))
    (u : Fin (finrank ℝ F) → Wkp μ (A.sectionChartData.image i) p k) :
    ∀ᵐ y ∂μ.restrict (A.sectionChartData.image i), ∀ c,
      Wkp.value k (A.zeroOrderMulL μ p k hZ u c) y =
        (finBasis ℝ (E →L[ℝ] F)).repr
          (A.chartZeroOrder D i y (∑ j, Wkp.value k (u j) y • finBasis ℝ F j)) c :=
  ae_all_iff.2 fun c ↦ Wkp.value_contDiffOnCLMApplyL_ae _ _ _ k _ _ hZ u c

/-- The zeroth-order term `Zᵢ` of `D` in chart `i`, applied at order `k` to the components of a
tuple of order `k + 1`: the multiplier `TauCeti.FiniteBundleAtlas.zeroOrderMulL` by `Zᵢ`, after
forgetting the highest weak derivative of each component. -/
def zeroOrderL (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
    A.sectionChartData.SobolevData μ p (k + 1) →L[ℝ]
      (Fin (finrank ℝ (E →L[ℝ] F)) → Wkp μ (A.sectionChartData.image i) p k) :=
  (A.zeroOrderMulL μ p k hZ).comp
    ((ContinuousLinearMap.piMap fun _ : Fin (finrank ℝ F) ↦ Wkp.lowerOrderL k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun i : Fin A.sectionChartData.n ↦
        ∀ _ : Fin (finrank ℝ F), Wkp μ (A.sectionChartData.image i) p (k + 1)) i))

/-- The zeroth-order term is the multiplier by `Zᵢ` applied to the chart-`i` components of the tuple
with their highest weak derivatives forgotten. -/
theorem zeroOrderL_apply (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))
    (w : A.sectionChartData.SobolevData μ p (k + 1)) :
    A.zeroOrderL μ p k hZ w = A.zeroOrderMulL μ p k hZ (fun j ↦ Wkp.lowerOrderL k (w i j)) := by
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
  simp only [zeroOrderL, ContinuousLinearMap.comp_apply, hvalues]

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
  -- the chart value of the lowered tuple is that of `w` (`chartValueL_lowerOrderL`)
  filter_upwards [A.value_zeroOrderMulL_ae μ p k hZ (fun j ↦ Wkp.lowerOrderL k (w i j)),
    A.sectionChartData.chartValueL_apply_ae μ p k i
    (fun i j ↦ Wkp.lowerOrderL k (w i j))] with y hy hv c
  rw [zeroOrderL_apply, hy, ← A.sectionChartData.chartValueL_lowerOrderL μ p k i w, hv]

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

/-- **The zeroth-order term loses no derivative.** The zeroth-order term of a Sobolev section of
order `k + 1` is bounded by the `W^{k,p}` norm of the section, not only by its `W^{k+1,p}` norm:
multiplication by the smooth coefficient `Zᵢ` acts on the section regarded as one of order `k`. -/
theorem exists_norm_zeroOrderL_le_norm_lowerOrderL (k : ℕ) {i : Fin A.n}
    (hZ : ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet)) :
    ∃ K, 0 ≤ K ∧ ∀ w : SobolevSection A μ p (k + 1),
      ‖A.zeroOrderL μ p k hZ (w : A.sectionChartData.SobolevData μ p (k + 1))‖ ≤
        K * ‖A.sectionChartData.lowerOrderL μ p k w‖ := by
  set Φ := A.zeroOrderMulL μ p k hZ
  refine ⟨‖Φ‖, norm_nonneg _, fun w ↦ ?_⟩
  -- the zeroth-order term is `Φ` applied to the chart-`i` components of the lowered section
  have h : A.zeroOrderL μ p k hZ (w : A.sectionChartData.SobolevData μ p (k + 1)) =
      Φ ((A.sectionChartData.lowerOrderL μ p k w : A.sectionChartData.SobolevData μ p k) i) :=
    (A.zeroOrderL_apply μ p k hZ w).trans (congrArg Φ (funext fun j ↦
      (Wkp.lowerOrderL_apply k _).trans (A.sectionChartData.lowerOrderL_apply μ p k w i j).symm))
  rw [h]
  exact Φ.le_opNorm_of_le (norm_le_pi_norm
    (A.sectionChartData.lowerOrderL μ p k w : A.sectionChartData.SobolevData μ p k) i)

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

/-! ### The realization at higher order -/

section HigherOrder

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] (k : ℕ) (L : (E →L[ℝ] F) →L[ℝ] E →L[ℝ] F)
  (hZ : ∀ i, ContDiffOn ℝ ∞ (A.chartZeroOrder D i)
    ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet))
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

/-- The `c`th component in chart `i` of the realization at order `k + 1`: the `c`th component of
`L` applied to the components of the weak derivative of `uᵢ`, plus that of the zeroth-order term
applied to `uᵢ`. -/
private def chartSuccL (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    A.sectionChartData.SobolevData μ p (k + 1) →L[ℝ] Wkp μ (A.sectionChartData.image i) p k :=
  (ContinuousLinearMap.proj c).comp
    ((SectionChartData.fiberMap μ p k L le_rfl).comp
      (A.sectionChartData.chartDerivDataL μ p k i)) +
    (ContinuousLinearMap.proj c).comp (A.zeroOrderL μ p k (hZ i))

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The `c`th component in chart `i` of the realization at order `k + 1` is that of `L` applied to
the components of the weak derivative plus that of the zeroth-order term. -/
private theorem chartSuccL_apply (i : Fin A.n) (c : Fin (finrank ℝ (E →L[ℝ] F)))
    (w : A.sectionChartData.SobolevData μ p (k + 1)) :
    chartSuccL A μ p k L hZ i c w =
      SectionChartData.fiberMap μ p k L le_rfl (A.sectionChartData.chartDerivDataL μ p k i w) c +
        A.zeroOrderL μ p k (hZ i) w c :=
  rfl

/-- The components of the realization at order `k + 1`, before restricting to Sobolev sections. -/
private def dataSuccL :
    A.sectionChartData.SobolevData μ p (k + 1) →L[ℝ]
      A.tangentHom.sectionChartData.SobolevData μ p k :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun c ↦
    (Wkp.restrictL (sectionChartData_image_tangentHom A i).le k).comp
      (chartSuccL A μ p k L hZ i c)

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- The components of `dataSuccL` are the restrictions of those of `chartSuccL`. -/
private theorem dataSuccL_apply (w : A.sectionChartData.SobolevData μ p (k + 1)) (i : Fin A.n)
    (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    dataSuccL A μ p k L hZ w i c =
      Wkp.restrictL (sectionChartData_image_tangentHom A i).le k (chartSuccL A μ p k L hZ i c w) :=
  rfl

/-- The weak derivative of the chart data in chart `i`, assembled from its components. -/
private def chartDeriv (i : Fin A.n) (w : A.sectionChartData.SobolevData μ p (k + 1))
    (y : E) : E →L[ℝ] F :=
  ∑ a, Wkp.value k (A.sectionChartData.chartDerivDataL μ p k i w a) y •
    finBasis ℝ (E →L[ℝ] F) a

omit [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
/-- In chart `i`, the chart data of the realization of a tuple `w` of order `k + 1` are
`L (Duᵢ) + Zᵢ uᵢ` almost everywhere, where `uᵢ` are the chart data of `w` and `Duᵢ` is the weak
derivative assembled from `chartDerivDataL`. -/
private theorem chartValueL_dataSuccL_ae (w : A.sectionChartData.SobolevData μ p (k + 1))
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i (dataSuccL A μ p k L hZ w)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        L (chartDeriv A μ p k i w y) +
          A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  have h₀ := (ae_image_tangentHom_iff A μ i).1
    (A.tangentHom.sectionChartData.chartValueL_apply_ae μ p k i (dataSuccL A μ p k L hZ w))
  have hres := (ae_image_tangentHom_iff A μ i).1 <| ae_all_iff.2 fun c ↦
    Wkp.value_restrictL_ae (sectionChartData_image_tangentHom A i).le k
      (chartSuccL A μ p k L hZ i c w)
  have hadd (c : Fin (finrank ℝ (E →L[ℝ] F))) := Wkp.value_add_ae k
    (SectionChartData.fiberMap μ p k L le_rfl (A.sectionChartData.chartDerivDataL μ p k i w) c)
    (A.zeroOrderL μ p k (hZ i) w c)
  filter_upwards [h₀, hres, ae_all_iff.2 hadd,
    SectionChartData.value_fiberMap_ae μ p k L le_rfl
      (A.sectionChartData.chartDerivDataL μ p k i w),
    A.zeroOrderL_apply_ae μ p k (hZ i) w] with y h₁ h₂ h₃ h₄ h₅
  rw [h₁]
  have hc (c : Fin (finrank ℝ (E →L[ℝ] F))) :
      Wkp.value k ((dataSuccL A μ p k L hZ w) i c) y =
        (LinearMap.toMatrix (finBasis ℝ (E →L[ℝ] F)) (finBasis ℝ (E →L[ℝ] F))
          L.toLinearMap).mulVec
            (fun a ↦ Wkp.value k (A.sectionChartData.chartDerivDataL μ p k i w a) y) c +
        (finBasis ℝ (E →L[ℝ] F)).repr (A.chartZeroOrder D i y
          (A.sectionChartData.chartValueL μ p (k + 1) i w y)) c := by
    rw [dataSuccL_apply, h₂ c, chartSuccL_apply]
    refine (h₃ c).trans ?_
    rw [Pi.add_apply, h₄ c, h₅ c]
  simp_rw [hc, add_smul, Finset.sum_add_distrib, Basis.sum_repr,
    LinearMap.sum_toMatrix_mulVec_smul, ContinuousLinearMap.coe_coe, chartDeriv]

/-- The order-one Sobolev section underlying a Sobolev section of order `k + 1`. -/
private def toOrderOne (w : SobolevSection A μ p (k + 1)) : SobolevSection A μ p 1 :=
  A.sectionChartData.lowerOrdersL μ p 1 k ((Nat.add_comm k 1) ▸ w)

omit [IsManifold 𝓘(ℝ, E) ∞ M] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, E)] in
private theorem chartValueL_toOrderOne (w : SobolevSection A μ p (k + 1)) (i : Fin A.n) :
    A.sectionChartData.chartValueL μ p 1 i (toOrderOne A μ p k w) =
      A.sectionChartData.chartValueL μ p (k + 1) i w :=
  (A.sectionChartData.chartValueL_lowerOrdersL μ p 1 k _ i).trans
    (A.sectionChartData.chartValueL_eqRec μ p (Nat.add_comm k 1) w i)

/-- The chart data of the realization of `w` at order `k + 1` are, almost everywhere, those of the
order-one realization of `w`. -/
private theorem chartValueL_dataSuccL_ae_firstOrderSobolevL (w : SobolevSection A μ p (k + 1))
    (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i (dataSuccL A μ p k L hZ w)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (A.firstOrderSobolevL μ p L hZ hL hZ' (toOrderOne A μ p k w) :
          A.tangentHom.sectionChartData.SobolevData μ p 0) := by
  have hDu : HasWeakFDerivOn μ (A.image i)
      (A.sectionChartData.chartValueL μ p 1 i (toOrderOne A μ p k w))
      (chartDeriv A μ p k i w) := by
    rw [chartValueL_toOrderOne]
    exact A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w
  filter_upwards [chartValueL_dataSuccL_ae A μ p k L hZ w i,
    A.chartValueL_firstOrderSobolevL_ae μ p L hZ hL hZ' (toOrderOne A μ p k w) hDu]
    with y h₁ h₂
  rw [h₁, h₂, chartValueL_toOrderOne]

include hL hZ' in
/-- The components of the realization of a Sobolev section of order `k + 1` are those of a
`V`-valued one-form of order `k`, since they are almost everywhere those of the order-one
realization. -/
private theorem dataSuccL_mem (w : SobolevSection A μ p (k + 1)) :
    dataSuccL A μ p k L hZ w ∈ A.tangentHom.sectionChartData.sobolevSections μ p k := by
  obtain ⟨s, hs⟩ := A.tangentHom.sectionChartData.exists_section μ p 0
    (A.firstOrderSobolevL μ p L hZ hL hZ' (toOrderOne A μ p k w))
  exact (A.tangentHom.sectionChartData.mem_sobolevSections_iff μ p k).2
    ⟨s, fun i ↦ Filter.EventuallyEq.trans ((ae_image_tangentHom_iff A μ i).2
      (chartValueL_dataSuccL_ae_firstOrderSobolevL A μ p k L hZ hL hZ' w i)) (hs i)⟩

/-- **The realization of a first-order operator at order `k + 1`**, with leading part `L` and
smooth zeroth-order terms `Zᵢ`, as a bounded operator `W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`, for
`1 ≤ p ≤ ∞`. In chart `i` it sends a Sobolev section with chart data `uᵢ` to `L (Duᵢ) + Zᵢ uᵢ`, for
the weak derivative `Duᵢ` of `uᵢ`
(`TauCeti.FiniteBundleAtlas.chartValueL_firstOrderSobolevSuccL_ae`). At `k = 0` it is
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`
(`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL_zero`). -/
def firstOrderSobolevSuccL :
    SobolevSection A μ p (k + 1) →L[ℝ] SobolevSection A.tangentHom μ p k :=
  ((dataSuccL A μ p k L hZ).comp
    (A.sectionChartData.sobolevSections μ p (k + 1)).subtypeL).codRestrict
      (A.tangentHom.sectionChartData.sobolevSections μ p k)
      (dataSuccL_mem A μ p k L hZ hL hZ')

/-- The underlying tuple of the realization of a Sobolev section is `dataSuccL`. -/
private theorem coe_firstOrderSobolevSuccL (w : SobolevSection A μ p (k + 1)) :
    (A.firstOrderSobolevSuccL μ p k L hZ hL hZ' w :
        A.tangentHom.sectionChartData.SobolevData μ p k) = dataSuccL A μ p k L hZ w :=
  rfl

/-- **The components of the realization.** The `c`th component in chart `i` of the realization of
a Sobolev section `w` of order `k + 1` is the restriction to the chart image of the atlas of
one-forms of the `c`th component of `L` applied to the components `chartDerivDataL` of the weak
derivative of the chart data of `w`, plus that of the zeroth-order term. -/
theorem firstOrderSobolevSuccL_apply (w : SobolevSection A μ p (k + 1)) (i : Fin A.n)
    (c : Fin (finrank ℝ (E →L[ℝ] F))) :
    (A.firstOrderSobolevSuccL μ p k L hZ hL hZ' w :
        A.tangentHom.sectionChartData.SobolevData μ p k) i c =
      Wkp.restrictL (sectionChartData_image_tangentHom A i).le k
        (SectionChartData.fiberMap μ p k L le_rfl
            (A.sectionChartData.chartDerivDataL μ p k i w) c +
          A.zeroOrderL μ p k (hZ i) w c) := by
  rw [coe_firstOrderSobolevSuccL, dataSuccL_apply, chartSuccL_apply]

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
of order `k + 1` with chart data `uᵢ` is `L (Duᵢ) + Zᵢ uᵢ` almost everywhere on the image of the
chart, where `Duᵢ` is any weak derivative of `uᵢ`. -/
theorem chartValueL_firstOrderSobolevSuccL_ae (w : SobolevSection A μ p (k + 1)) {i : Fin A.n}
    {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (A.firstOrderSobolevSuccL μ p k L hZ hL hZ' w :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        L (Du y) + A.chartZeroOrder D i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) := by
  rw [coe_firstOrderSobolevSuccL]
  filter_upwards [chartValueL_dataSuccL_ae A μ p k L hZ w i,
    (A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p k i w).ae_eq hDu]
    with y h hy
  rw [← hy]
  exact h

/-- **Agreement at order one.** The realization from `W^{1,p}` (the case `k = 0`) is
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`. -/
@[simp]
theorem firstOrderSobolevSuccL_zero :
    A.firstOrderSobolevSuccL μ p 0 L hZ hL hZ' = A.firstOrderSobolevL μ p L hZ hL hZ' := by
  refine ContinuousLinearMap.ext fun w ↦ SectionChartData.eq_of_chartValueL_ae_eq
    fun (i : Fin A.n) ↦ (ae_image_tangentHom_iff A μ i).2 ?_
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL μ p i w
  filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p 0 L hZ hL hZ' w hDu,
    A.chartValueL_firstOrderSobolevL_ae μ p L hZ hL hZ' w hDu] with y h₁ h₂
  rw [h₁, h₂]

/-- **Compatibility with the order.** Forgetting the `d` highest weak derivatives of the
realization of a Sobolev section of order `k + d + 1` gives the realization of the section regarded
as one of order `k + 1`. -/
theorem lowerOrdersL_firstOrderSobolevSuccL_add (d : ℕ) (w : SobolevSection A μ p (k + d + 1)) :
    A.tangentHom.sectionChartData.lowerOrdersL μ p k d
        (A.firstOrderSobolevSuccL μ p (k + d) L hZ hL hZ' w) =
      A.firstOrderSobolevSuccL μ p k L hZ hL hZ'
        (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) := by
  refine SectionChartData.eq_of_chartValueL_ae_eq fun (i : Fin A.n) ↦
    (ae_image_tangentHom_iff A μ i).2 ?_
  have hDu := A.sectionChartData.hasWeakFDerivOn_chartValueL_chartDerivDataL μ p (k + d) i w
  have hlow : A.sectionChartData.chartValueL μ p (k + 1) i
      (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) =
        A.sectionChartData.chartValueL μ p (k + d + 1) i w :=
    (A.sectionChartData.chartValueL_lowerOrdersL μ p (k + 1) d _ i).trans
      (A.sectionChartData.chartValueL_eqRec μ p (Nat.add_right_comm k d 1) w i)
  rw [A.tangentHom.sectionChartData.chartValueL_lowerOrdersL μ p k d _ i]
  filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p (k + d) L hZ hL hZ' w hDu,
    A.chartValueL_firstOrderSobolevSuccL_ae μ p k L hZ hL hZ' _ (hlow ▸ hDu)] with y h₁ h₂
  rw [h₁, h₂, hlow]

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the realization of
a Sobolev section of order `k + 2` gives the realization of the section regarded as one of order
`k + 1`. -/
@[simp]
theorem lowerOrderL_firstOrderSobolevSuccL (w : SobolevSection A μ p (k + 1 + 1)) :
    A.tangentHom.sectionChartData.lowerOrderL μ p k
        (A.firstOrderSobolevSuccL μ p (k + 1) L hZ hL hZ' w) =
      A.firstOrderSobolevSuccL μ p k L hZ hL hZ'
        (A.sectionChartData.lowerOrderL μ p (k + 1) w) := by
  have h := A.lowerOrdersL_firstOrderSobolevSuccL_add μ p k L hZ hL hZ' 1 w
  rw [SectionChartData.lowerOrdersL_one, SectionChartData.lowerOrdersL_one] at h
  exact h

variable {A μ p k L hZ hL hZ'} in
/-- **Agreement on smooth sections.** If `D` reads in every chart as `L (d sᵢ) + Zᵢ sᵢ` on `C¹`
sections `s`, the realization at order `k + 1` sends the Sobolev section of a `C^{k+1}` section
`s` to the one-form whose chart data are the readings of `D s`. -/
theorem chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae
    (hD : ∀ (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) {z : E}, z ∈ A.image i →
      A.tangentHom.coord i (D s) z =
        L (fderiv ℝ (A.coord i s) z) + A.chartZeroOrder D i z (A.coord i s z))
    (s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (A.firstOrderSobolevSuccL μ p k L hZ hL hZ'
          (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
            A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (D s) := by
  have hcoord := SobolevSection.chartValueL_ofContMDiffSection_ae A μ p (k + 1) s i
  have hc : ContDiffOn ℝ 1 (A.coord i s) (A.image i) :=
    ((A.contDiffOn_coord s.contMDiff i).of_le (by exact_mod_cast Nat.le_add_left 1 k)).mono
      (A.image_subset_target_inter_preimage_baseSet i)
  filter_upwards [A.chartValueL_firstOrderSobolevSuccL_ae μ p k L hZ hL hZ' _
      ((hc.hasWeakFDerivOn_fderiv (μ := μ) (Ω := A.image i)).congr_ae hcoord.symm),
    hcoord, ae_restrict_mem (A.image i).isOpen.measurableSet] with y h hc' hy
  rw [h, hc']
  exact (hD ⟨s, s.contMDiff.of_le (by exact_mod_cast Nat.le_add_left 1 k)⟩ i hy).symm

end HigherOrder

end FiniteBundleAtlas

end TauCeti
