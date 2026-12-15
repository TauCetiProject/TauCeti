/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.FirstOrder

/-!
# Covariant derivatives on Sobolev sections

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

The realization of `∇` from `W^{k+1,p}` for every `k`, and the equivalence of the finite-chart
norm of `W^{k+1,p}(V)` with the connection norm `‖u‖_{W^{k,p}} + ‖∇u‖_{W^{k,p}}`, are in
`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CovariantDerivative.HigherOrder`.

## Main definitions

* `IsCovariantDerivativeOn.sobolevL`: the bounded realization of a smooth covariant derivative
  from `W^{1,p}` sections to `Lᵖ` one-forms.

## Main results

* `IsCovariantDerivativeOn.chartValueL_sobolevL_ae`: in chart `i` the realization is
  `Duᵢ + Zᵢ uᵢ`, for any weak derivative `Duᵢ` of the chart data `uᵢ`.
* `IsCovariantDerivativeOn.chartValueL_sobolevL_ofContMDiffSection_ae`,
  `IsCovariantDerivativeOn.coe_sobolevL_ofContMDiffSection`: on `C¹` sections the realization is
  `∇`.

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

/-- The realization of `∇` is the realization `TauCeti.FiniteBundleAtlas.firstOrderSobolevL` with
the identity as leading part. -/
theorem sobolevL_eq_firstOrderSobolevL :
    hcov.sobolevL hs A μ p =
      A.firstOrderSobolevL μ p (ContinuousLinearMap.id ℝ (E →L[ℝ] F))
        (fun _ ↦ (hcov.mono (subset_univ _)).contDiffOn_chartZeroOrder hs) (fun _ _ _ _ _ ↦ rfl)
        fun _ _ _ hy v ↦ (hcov.mono (subset_univ _)).fderiv_coordChangeL_add_chartZeroOrder hy v :=
  (rfl)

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

end IsCovariantDerivativeOn
