/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder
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
realization is `∇` (`IsCovariantDerivativeOn.coe_sobolevL_ofContMDiffSection`). The realization is
the general one of first-order operators with smooth zeroth-order term,
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL`, with the identity as leading part. That
construction is shared with the realization of real Cauchy–Riemann operators on closed surfaces
(`TauCeti.IsRealCauchyRiemannOperator.sobolevL`), whose leading part is the complex antilinear part
`∂bar` of the derivative rather than the whole derivative.

**The connection norm.** The finite-chart norm of `W^{1,p}(V)` controls the weak derivatives of
the chart data. Measuring the derivative through `∇` instead gives an equivalent norm: there is `C`
with

`‖u‖_{W^{1,p}} ≤ C (‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ})`

for every `u ∈ W^{1,p}(V)`
(`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevL`), while
`‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ} ≤ C' ‖u‖_{W^{1,p}}` holds because both maps are bounded
(`IsCovariantDerivativeOn.exists_norm_lowerOrderL_add_norm_sobolevL_le`). Here `‖u‖_{Lᵖ}`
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
* `IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevL`: the
  finite-chart norm of `W^{1,p}(V)` is bounded by the connection norm `‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ}`.
* `IsCovariantDerivativeOn.exists_norm_lowerOrderL_add_norm_sobolevL_le`: the connection norm is
  bounded by the finite-chart norm, so the two norms are equivalent.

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
/-- **The realization of a smooth covariant derivative** `∇` as a bounded operator
`W^{1,p}(V) → Lᵖ(T*M ⊗ V)`, for `1 ≤ p ≤ ∞`: the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevL` with leading part the identity. In chart `i` it sends
a Sobolev section with chart data `uᵢ` to `Duᵢ + Zᵢ uᵢ`, for the weak derivative `Duᵢ` of `uᵢ` and
the connection form `Zᵢ` of `∇` in chart `i` (`IsCovariantDerivativeOn.chartValueL_sobolevL_ae`); on
smooth sections it is `∇` (`IsCovariantDerivativeOn.chartValueL_sobolevL_ofContMDiffSection_ae`). -/
def sobolevL : SobolevSection A μ p 1 →L[ℝ] SobolevSection A.tangentHom μ p 0 :=
  A.firstOrderSobolevL μ p (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (fun _ ↦ (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) (fun _ _ _ _ _ ↦ rfl)
    fun _ _ _ hy v ↦ (hcov.mono (subset_univ _)).fderiv_coordChangeL_add_chartZeroOrder hy v

/-- **The chart formula of the realization.** In chart `i`, the realization of a Sobolev section
with chart data `uᵢ` is `Duᵢ + Zᵢ uᵢ` almost everywhere on the image of the chart, where `Duᵢ` is
any weak derivative of `uᵢ` and `Zᵢ` is the connection form of `∇` in chart `i`. -/
theorem chartValueL_sobolevL_ae (w : SobolevSection A μ p 1) {i : Fin A.n} {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p 1 i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (hcov.sobolevL hs A μ p w : A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Du y + A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p 1 i w y) :=
  A.chartValueL_firstOrderSobolevL_ae μ p _ _ _ _ w hDu

/-- **Agreement on smooth sections.** The realization of `∇` sends the Sobolev section of a `C¹`
section `s` to the one-form whose chart data are the readings of `∇ s`. -/
theorem chartValueL_sobolevL_ofContMDiffSection_ae (s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p 0 i
        (hcov.sobolevL hs A μ p (SobolevSection.ofContMDiffSection A μ p 1 s) :
          A.tangentHom.sectionChartData.SobolevData μ p 0)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (cov s) :=
  chartValueL_firstOrderSobolevL_ofContMDiffSection_ae (fun s _ _ hz ↦
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) s i

/-- **The realization on smooth sections.** If `∇ s` is a continuous one-form `η` for a `C¹`
section `s`, then the realization of `∇` sends the Sobolev section of `s` to the Sobolev section of
`η`. -/
theorem coe_sobolevL_ofContMDiffSection {s : Cₛ^1⟮𝓘(ℝ, E); F, V⟯}
    {η : Cₛ^((0 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); E →L[ℝ] F,
      fun x : M ↦ TangentSpace 𝓘(ℝ, E) x →L[ℝ] V x⟯}
    (h : ∀ x, cov s x = η x) :
    hcov.sobolevL hs A μ p (SobolevSection.ofContMDiffSection A μ p 1 s) =
      SobolevSection.ofContMDiffSection A.tangentHom μ p 0 η :=
  firstOrderSobolevL_ofContMDiffSection (fun s _ _ hz ↦
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) h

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
    ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder (A := A) (i := i) hs).continuousOn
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
theorem exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevL :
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

include hcov hs in
/-- **The connection norm is bounded by the finite-chart norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas, there is `C` with
`‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ} ≤ C ‖u‖_{W^{1,p}}` for every `u ∈ W^{1,p}(V)`. Together with
`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevL`, the finite-chart
and connection norms of `W^{1,p}(V)` are equivalent. -/
theorem exists_norm_lowerOrderL_add_norm_sobolevL_le :
    ∃ C, ∀ w : SobolevSection A μ p 1,
      ‖A.sectionChartData.lowerOrderL μ p 0 w‖ + ‖hcov.sobolevL hs A μ p w‖ ≤ C * ‖w‖ :=
  ⟨‖A.sectionChartData.lowerOrderL μ p 0‖ + ‖hcov.sobolevL hs A μ p‖, fun w ↦ by
    rw [add_mul]
    exact add_le_add ((A.sectionChartData.lowerOrderL μ p 0).le_opNorm _)
      ((hcov.sobolevL hs A μ p).le_opNorm w)⟩

end IsCovariantDerivativeOn
