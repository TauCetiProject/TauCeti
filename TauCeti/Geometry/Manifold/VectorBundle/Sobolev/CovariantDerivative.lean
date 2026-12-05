/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder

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

**Higher orders.** The same formula realizes `∇` as a bounded operator

`∇ : W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`

for every natural number `k` (`IsCovariantDerivativeOn.sobolevSuccL`), the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with the identity as leading part. At `k = 0`
it is `IsCovariantDerivativeOn.sobolevL` (`IsCovariantDerivativeOn.sobolevSuccL_zero`), and it
commutes with forgetting any number of weak derivatives
(`IsCovariantDerivativeOn.lowerOrdersL_sobolevSuccL_add`, and
`IsCovariantDerivativeOn.lowerOrderL_sobolevSuccL` for the highest one).

**The connection norm.** The finite-chart norm of `W^{k+1,p}(V)` controls the weak derivatives of
the chart data. Measuring the highest derivative through `∇` instead gives an equivalent norm: there
is `C` with

`‖u‖_{W^{k+1,p}} ≤ C (‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}})`

for every `u ∈ W^{k+1,p}(V)`
(`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL`), while
`‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}} ≤ C' ‖u‖_{W^{k+1,p}}` holds because both maps are bounded
(`IsCovariantDerivativeOn.exists_norm_lowerOrderL_add_norm_sobolevSuccL_le`). Here `‖u‖_{W^{k,p}}`
is the norm of `u` regarded as a section of order `k`, and `‖∇u‖_{W^{k,p}}` that of `∇u` in
`W^{k,p}(T*M ⊗ V)`, both measured in the charts of `A`. At `k = 0` this is the connection norm
`‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ}` of `W^{1,p}(V)`. Indeed, in chart `i` the weak derivative of `uᵢ` is
`(∇u)ᵢ - Zᵢ uᵢ`; multiplication by the smooth connection form `Zᵢ` is bounded on Sobolev functions
of order `k`, and the `W^{k+1,p}` norm of a function is controlled by its `W^{k,p}` norm and the
`W^{k,p}` norms of its weak first derivatives
(`TauCeti.SectionChartData.exists_norm_le_norm_lowerOrder_add_mul_norm_chartDerivDataL`).

## Main definitions

* `IsCovariantDerivativeOn.sobolevL`: the bounded realization of a smooth covariant derivative
  from `W^{1,p}` sections to `Lᵖ` one-forms.
* `IsCovariantDerivativeOn.sobolevSuccL`: the bounded realization from `W^{k+1,p}` sections to
  `W^{k,p}` one-forms.

## Main results

* `IsCovariantDerivativeOn.chartValueL_sobolevL_ae`,
  `IsCovariantDerivativeOn.chartValueL_sobolevSuccL_ae`: in chart `i` the realization is
  `Duᵢ + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `IsCovariantDerivativeOn.sobolevSuccL_apply`: the components of the realization at order
  `k + 1` are those of the weak derivative of the chart data plus those of the connection form
  applied to them.
* `IsCovariantDerivativeOn.lowerOrdersL_sobolevSuccL_add`,
  `IsCovariantDerivativeOn.lowerOrderL_sobolevSuccL`: the realizations at different orders commute
  with forgetting weak derivatives.
* `IsCovariantDerivativeOn.chartValueL_sobolevL_ofContMDiffSection_ae`,
  `IsCovariantDerivativeOn.coe_sobolevL_ofContMDiffSection`,
  `IsCovariantDerivativeOn.chartValueL_sobolevSuccL_ofContMDiffSection_ae`: on `C^{k+1}` sections
  the realization is `∇`.
* `IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL`: the
  finite-chart norm of `W^{k+1,p}(V)` is bounded by `‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}}`.
* `IsCovariantDerivativeOn.exists_norm_lowerOrderL_add_norm_sobolevSuccL_le`: conversely, so the
  two norms are equivalent.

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

/-! ### The realization at higher order -/

include hcov hs in
/-- **The realization of a smooth covariant derivative at order `k + 1`** `∇` as a bounded operator
`W^{k+1,p}(V) → W^{k,p}(T*M ⊗ V)`, for `1 ≤ p ≤ ∞`: the realization
`TauCeti.FiniteBundleAtlas.firstOrderSobolevSuccL` with leading part the identity. In chart `i` it
sends a Sobolev section with chart data `uᵢ` to `Duᵢ + Zᵢ uᵢ`, for the weak derivative `Duᵢ` of `uᵢ`
and the connection form `Zᵢ` of `∇` in chart `i`
(`IsCovariantDerivativeOn.chartValueL_sobolevSuccL_ae`). At `k = 0` it is
`IsCovariantDerivativeOn.sobolevL` (`IsCovariantDerivativeOn.sobolevSuccL_zero`). -/
def sobolevSuccL (k : ℕ) : SobolevSection A μ p (k + 1) →L[ℝ] SobolevSection A.tangentHom μ p k :=
  A.firstOrderSobolevSuccL μ p k (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
    (fun _ ↦ (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) (fun _ _ _ _ _ ↦ rfl)
    fun _ _ _ hy v ↦ (hcov.mono (subset_univ _)).fderiv_coordChangeL_add_chartZeroOrder hy v

/-- **The chart formula of the realization.** In chart `i`, the realization at order `k + 1` of a
Sobolev section with chart data `uᵢ` is `Duᵢ + Zᵢ uᵢ` almost everywhere on the image of the chart,
where `Duᵢ` is any weak derivative of `uᵢ` and `Zᵢ` is the connection form of `∇` in chart `i`. -/
theorem chartValueL_sobolevSuccL_ae (k : ℕ) (w : SobolevSection A μ p (k + 1)) {i : Fin A.n}
    {Du : E → E →L[ℝ] F}
    (hDu : HasWeakFDerivOn μ (A.image i) (A.sectionChartData.chartValueL μ p (k + 1) i w) Du) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (hcov.sobolevSuccL hs A μ p k w : A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] fun y ↦
        Du y + A.chartZeroOrder cov i y (A.sectionChartData.chartValueL μ p (k + 1) i w y) :=
  A.chartValueL_firstOrderSobolevSuccL_ae μ p k _ _ _ _ w hDu

/-- **The components of the realization.** The `a`th component in chart `i` of the realization at
order `k + 1` of a Sobolev section `w` is the restriction to the chart image of the atlas of
one-forms of the `a`th component `chartDerivDataL` of the weak derivative of the chart data of `w`,
plus that of the connection form applied to `w`. -/
theorem sobolevSuccL_apply (k : ℕ) (w : SobolevSection A μ p (k + 1)) (i : Fin A.n)
    (a : Fin (finrank ℝ (E →L[ℝ] F))) :
    (hcov.sobolevSuccL hs A μ p k w : A.tangentHom.sectionChartData.SobolevData μ p k) i a =
      Wkp.restrictL (sectionChartData_image_tangentHom A i).le k
        (A.sectionChartData.chartDerivDataL μ p k i w a +
          A.zeroOrderL μ p k ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) w a) := by
  -- the identity acts on the components as the identity
  have hid (U : TopologicalSpace.Opens E) (d : Fin (finrank ℝ (E →L[ℝ] F)) → Wkp μ U p k) :
      SectionChartData.fiberMap μ p k (ContinuousLinearMap.id ℝ (E →L[ℝ] F)) le_rfl d a = d a := by
    rw [SectionChartData.fiberMap_apply]
    simp [Matrix.one_apply]
  refine (A.firstOrderSobolevSuccL_apply μ p k _ _ _ _ w i a).trans ?_
  rw [hid]
  -- the two sides differ only in the chart index type, `Fin A.n` or
  -- `Fin A.tangentHom.sectionChartData.n`
  rfl

/-- **Agreement at order one.** The realization from `W^{1,p}` (the case `k = 0`) is
`IsCovariantDerivativeOn.sobolevL`. -/
@[simp]
theorem sobolevSuccL_zero : hcov.sobolevSuccL hs A μ p 0 = hcov.sobolevL hs A μ p :=
  A.firstOrderSobolevSuccL_zero μ p _ _ _ _

/-- **Compatibility with the order.** Forgetting the `d` highest weak derivatives of the covariant
derivative of a Sobolev section of order `k + d + 1` gives the covariant derivative of the section
regarded as one of order `k + 1`. -/
theorem lowerOrdersL_sobolevSuccL_add (k d : ℕ) (w : SobolevSection A μ p (k + d + 1)) :
    A.tangentHom.sectionChartData.lowerOrdersL μ p k d (hcov.sobolevSuccL hs A μ p (k + d) w) =
      hcov.sobolevSuccL hs A μ p k
        (A.sectionChartData.lowerOrdersL μ p (k + 1) d ((Nat.add_right_comm k d 1) ▸ w)) :=
  A.lowerOrdersL_firstOrderSobolevSuccL_add μ p k _ _ _ _ d w

/-- **Compatibility with the order.** Forgetting the highest weak derivative of the covariant
derivative of a Sobolev section of order `k + 2` gives the covariant derivative of the section
regarded as one of order `k + 1`. -/
@[simp]
theorem lowerOrderL_sobolevSuccL (k : ℕ) (w : SobolevSection A μ p (k + 1 + 1)) :
    A.tangentHom.sectionChartData.lowerOrderL μ p k (hcov.sobolevSuccL hs A μ p (k + 1) w) =
      hcov.sobolevSuccL hs A μ p k (A.sectionChartData.lowerOrderL μ p (k + 1) w) :=
  A.lowerOrderL_firstOrderSobolevSuccL μ p k _ _ _ _ w

/-- **Agreement on smooth sections.** The realization of `∇` at order `k + 1` sends the Sobolev
section of a `C^{k+1}` section `s` to the one-form whose chart data are the readings of `∇ s`. -/
theorem chartValueL_sobolevSuccL_ofContMDiffSection_ae (k : ℕ)
    (s : Cₛ^((k + 1 : ℕ) : WithTop ℕ∞)⟮𝓘(ℝ, E); F, V⟯) (i : Fin A.n) :
    A.tangentHom.sectionChartData.chartValueL μ p k i
        (hcov.sobolevSuccL hs A μ p k (SobolevSection.ofContMDiffSection A μ p (k + 1) s) :
          A.tangentHom.sectionChartData.SobolevData μ p k)
      =ᵐ[μ.restrict (A.image i)] A.tangentHom.coord i (cov s) :=
  chartValueL_firstOrderSobolevSuccL_ofContMDiffSection_ae (fun s _ _ hz ↦
    (hcov.mono (subset_univ _)).coord_tangentHom_eq_fderiv_add_chartZeroOrder hz
      ((s.contMDiff _).mdifferentiableAt one_ne_zero)) s i

/-! ### The connection norm -/

/-- In chart `i`, the components of the weak derivative of the chart data of a Sobolev section of
order `k + 1` are those of its covariant derivative, read on the chart image of `A`, minus those
of the connection form applied to the section. -/
private theorem chartDerivDataL_eq_sub (k : ℕ) (w : SobolevSection A μ p (k + 1)) (i : Fin A.n)
    (a : Fin (finrank ℝ (E →L[ℝ] F))) :
    A.sectionChartData.chartDerivDataL μ p k i w a =
      Wkp.restrictL (U := A.sectionChartData.image i)
          (Omega := A.tangentHom.sectionChartData.image i)
          (sectionChartData_image_tangentHom A i).ge k
          ((hcov.sobolevSuccL hs A μ p k w : A.tangentHom.sectionChartData.SobolevData μ p k) i a) -
        A.zeroOrderL μ p k ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) w a := by
  -- restricting the components of `∇w` back to the chart image of `A` undoes `restrictL`
  have h := congrArg (Wkp.restrictL (U := A.sectionChartData.image i)
    (Omega := A.tangentHom.sectionChartData.image i) (sectionChartData_image_tangentHom A i).ge k)
    (hcov.sobolevSuccL_apply hs A μ p k w i a)
  exact eq_sub_of_add_eq (Eq.symm (h.trans ((Wkp.restrictL_restrictL _ _ k _).trans
    (Wkp.restrictL_self k _))))

include hcov hs in
/-- **The finite-chart norm is bounded by the connection norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas, there is `C` with
`‖u‖_{W^{k+1,p}} ≤ C (‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}})` for every `u ∈ W^{k+1,p}(V)`, where
`‖∇u‖_{W^{k,p}}` is the norm of the covariant derivative in `W^{k,p}(T*M ⊗ V)`. At `k = 0` the
right-hand side is the connection norm `‖u‖_{Lᵖ} + ‖∇u‖_{Lᵖ}`. -/
theorem exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL (k : ℕ) :
    ∃ C, ∀ w : SobolevSection A μ p (k + 1),
      ‖w‖ ≤ C * (‖A.sectionChartData.lowerOrderL μ p k w‖ + ‖hcov.sobolevSuccL hs A μ p k w‖) := by
  obtain ⟨K, hK0, hK⟩ :=
    A.sectionChartData.exists_norm_le_norm_lowerOrder_add_mul_norm_chartDerivDataL μ p k
  choose Z hZ0 hZ using fun i : Fin A.n ↦ A.exists_norm_zeroOrderL_le_norm_lowerOrderL μ p k
    ((hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder (i := i) hs)
  refine ⟨∑ i : Fin A.n, ∑ _j : Fin (finrank ℝ F), (1 + K * Z i + K), fun w ↦ ?_⟩
  set a := ‖A.sectionChartData.lowerOrderL μ p k w‖
  set b := ‖hcov.sobolevSuccL hs A μ p k w‖
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  -- In chart `i`, the weak derivative of the chart data is `(∇u)ᵢ - Zᵢ uᵢ`, and multiplication by
  -- the connection form `Zᵢ` only needs the lower-order part of `u`.
  have hd (i : Fin A.n) : ‖A.sectionChartData.chartDerivDataL μ p k i w‖ ≤ b + Z i * a := by
    refine (pi_norm_le_iff_of_nonneg (add_nonneg hb0 (mul_nonneg (hZ0 i) ha0))).2 fun c ↦ ?_
    refine (congrArg norm (chartDerivDataL_eq_sub hcov hs A μ p k w i c)).trans_le
      ((norm_sub_le _ _).trans (add_le_add ?_ ?_))
    · exact (Wkp.norm_restrictL_le _ k _).trans
        (SectionChartData.norm_component_le (hcov.sobolevSuccL hs A μ p k w) i c)
    · exact (norm_le_pi_norm _ c).trans (hZ i w)
  have hcomp (i : Fin A.n) (j : Fin (finrank ℝ F)) :
      ‖(w : A.sectionChartData.SobolevData μ p (k + 1)) i j‖ ≤ (1 + K * Z i + K) * (a + b) := by
    have hlow : ‖Wkp.lowerOrder k ((w : A.sectionChartData.SobolevData μ p (k + 1)) i j)‖ ≤ a :=
      (congrArg norm (A.sectionChartData.lowerOrderL_apply μ p k w i j)).symm.trans_le
        (SectionChartData.norm_component_le (A.sectionChartData.lowerOrderL μ p k w) i j)
    calc ‖(w : A.sectionChartData.SobolevData μ p (k + 1)) i j‖
        ≤ a + K * (b + Z i * a) :=
          (hK i w j).trans (add_le_add hlow (mul_le_mul_of_nonneg_left (hd i) hK0))
      _ ≤ (a + K * (b + Z i * a)) + (K * a + (1 + K * Z i) * b) :=
          le_add_of_nonneg_right (add_nonneg (mul_nonneg hK0 ha0)
            (mul_nonneg (add_nonneg zero_le_one (mul_nonneg hK0 (hZ0 i))) hb0))
      _ = (1 + K * Z i + K) * (a + b) := by ring
  calc ‖w‖ ≤ ∑ i, ∑ _j : Fin (finrank ℝ F), (1 + K * Z i + K) * (a + b) :=
        A.sectionChartData.norm_le_sum_of_norm_le μ p (k + 1) hcomp
    _ = _ := by simp only [Finset.sum_mul]

include hcov hs in
/-- **The connection norm is bounded by the finite-chart norm.** For a smooth covariant derivative
`∇` on a vector bundle with a finite bundle atlas, there is `C` with
`‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}} ≤ C ‖u‖_{W^{k+1,p}}` for every `u ∈ W^{k+1,p}(V)`. Together with
`IsCovariantDerivativeOn.exists_norm_le_mul_norm_lowerOrderL_add_norm_sobolevSuccL`, the
finite-chart norm of `W^{k+1,p}(V)` is equivalent to `‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}}`. -/
theorem exists_norm_lowerOrderL_add_norm_sobolevSuccL_le (k : ℕ) :
    ∃ C, ∀ w : SobolevSection A μ p (k + 1),
      ‖A.sectionChartData.lowerOrderL μ p k w‖ + ‖hcov.sobolevSuccL hs A μ p k w‖ ≤ C * ‖w‖ :=
  ⟨‖A.sectionChartData.lowerOrderL μ p k‖ + ‖hcov.sobolevSuccL hs A μ p k‖, fun w ↦ by
    rw [add_mul]
    exact add_le_add ((A.sectionChartData.lowerOrderL μ p k).le_opNorm _)
      ((hcov.sobolevSuccL hs A μ p k).le_opNorm w)⟩

end IsCovariantDerivativeOn
