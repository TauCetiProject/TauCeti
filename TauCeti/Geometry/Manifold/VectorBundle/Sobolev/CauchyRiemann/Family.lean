/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Fredholm
public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.CauchyRiemann.Incidence
import TauCeti.Topology.UniformSpace.HeineCantor

/-!
# Continuous families of real Cauchy–Riemann operators

Let `M` be a closed complex curve and `V → M` a complex vector bundle with a finite bundle atlas
`A`. The determinant orientations and incidence signs of real Cauchy–Riemann operators on `V` are
transported along families `t ↦ L t` whose realizations `W^{1,p}(M, V) → Lᵖ(M, Λ^{0,1} ⊗ V)`
depend continuously on `t` in operator norm
(`TauCeti.IsRealCauchyRiemannOperator.detLineOrientationTransport_canonicalDetLineOrientation`,
`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_forall_bijective`). This file reduces
that continuity to a condition on the coefficients of the operators.

Two smooth real Cauchy–Riemann operators on `V` differ by a term of order zero, and the
realization depends Lipschitz continuously on it: in the charts of the atlas, the realizations
differ in norm by at most a constant times the supremum of the difference of the zeroth-order
terms (`TauCeti.FiniteBundleAtlas.chartZeroOrder`) on the chart images
(`TauCeti.IsRealCauchyRiemannOperator.exists_forall_norm_sobolevL_sub_le`). Hence:

* if the zeroth-order terms of `L t` converge uniformly on the chart images to those of `D` along a
  filter, the realizations of `L t` converge to that of `D` in operator norm
  (`TauCeti.IsRealCauchyRiemannOperator.tendsto_sobolevL_of_tendstoUniformlyOn`);
* if the zeroth-order terms of `L t` are jointly continuous in the parameter and the chart
  coordinate at every point `(t₀, y)` with `y` in the closure of a chart image, the realizations
  are continuous at `t₀`
  (`TauCeti.IsRealCauchyRiemannOperator.continuousAt_sobolevL_of_continuousAt_chartZeroOrder`). The
  closures of the chart images are compact, so joint continuity there gives uniform convergence
  (`IsCompact.tendstoUniformlyOn_of_continuousAt`);
* if the zeroth-order terms of `L t` are jointly continuous on the product of a set `s` of
  parameters with the closure of each chart image, the realizations are continuous on `s`
  (`TauCeti.IsRealCauchyRiemannOperator.continuousOn_sobolevL_of_continuousOn_chartZeroOrder`), by
  the transverse uniform continuity `IsCompact.mem_uniformity_of_prod`.

Consequently the incidence sign of a family whose zeroth-order terms are jointly continuous on an
interval of parameters is constant as long as its incidence operators at the points stay bijective
(`TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_forall_bijective_of_continuousOn`). For
the normal operators of an embedded pseudoholomorphic curve along a path of almost complex
structures, once they are read on a fixed bundle, the hypothesis is a condition on their
coefficients in the charts of the atlas; under it the sign with which the curve is counted through
fixed points can only change where its incidence operator degenerates.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.tendsto_sobolevL_of_tendstoUniformlyOn`: convergence of the
  realizations from uniform convergence of the zeroth-order terms on the chart images.
* `TauCeti.IsRealCauchyRiemannOperator.continuousAt_sobolevL_of_continuousAt_chartZeroOrder`,
  `TauCeti.IsRealCauchyRiemannOperator.continuousOn_sobolevL_of_continuousOn_chartZeroOrder` and
  `TauCeti.IsRealCauchyRiemannOperator.continuous_sobolevL_of_continuousOn_chartZeroOrder`:
  continuity of the realizations from joint continuity of the zeroth-order terms.
* `TauCeti.IsRealCauchyRiemannOperator.incidenceSign_eq_of_forall_bijective_of_continuousOn`: the
  incidence sign is constant along families with jointly continuous zeroth-order terms whose
  incidence operators stay bijective.

## References

* D. McDuff, D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition, AMS
  Colloquium Publications 52 (2012), Appendix C.2 (real Cauchy–Riemann operators and their
  realizations).
* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  44 (1996), 818–893 (the signs of curves along paths of almost complex structures).
-/

public section

noncomputable section

open Bundle MeasureTheory Set Filter Topology
open scoped Manifold ENNReal ContDiff TauCeti.ComplexManifold

namespace TauCeti

open SmoothAlmostComplexStructure

namespace IsRealCauchyRiemannOperator

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℂ F V]

local instance instVectorBundleRealCauchyRiemannFamily : VectorBundle ℝ F V :=
  VectorBundle.restrictScalars ℝ ℂ F V

variable [ContMDiffVectorBundle ∞ F V 𝓘(ℝ, ℂ)] (A : FiniteBundleAtlas ℂ M F V)
  {D : (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hD : IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) D)
  (hDs : ContMDiffCovariantDerivativeOn F ∞ D univ) (μ : Measure ℂ) [μ.IsAddHaarMeasure]
  {ι : Type*} {L : ι → (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
  (hL : ∀ t, IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) (L t))
  (hLs : ∀ t, ContMDiffCovariantDerivativeOn F ∞ (L t) univ)
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Convergence of the realizations from convergence of the coefficients.** Let `L t` be smooth
real Cauchy–Riemann operators on `V`, along a filter `l`, whose zeroth-order terms in the charts of
the atlas (`TauCeti.FiniteBundleAtlas.chartZeroOrder`) converge uniformly on the chart images to
those of a smooth real Cauchy–Riemann operator `D`. Then their realizations `W^{1,p} → Lᵖ`,
`1 ≤ p < ∞`, converge to that of `D` in operator norm. -/
theorem tendsto_sobolevL_of_tendstoUniformlyOn {l : Filter ι} (hp_top : p ≠ ⊤)
    (h : ∀ i, TendstoUniformlyOn (fun t ↦ A.chartZeroOrder (L t) i) (A.chartZeroOrder D i) l
      (A.image i)) :
    Tendsto (fun t ↦ (hL t).sobolevL A (hLs t) μ p) l (𝓝 (hD.sobolevL A hDs μ p)) := by
  obtain ⟨C, hC, hCL⟩ := exists_forall_norm_sobolevL_sub_le A μ hp_top
  refine (Metric.tendsto_nhds (u := fun t ↦ (hL t).sobolevL A (hLs t) μ p)).2 fun ε hε ↦ ?_
  have hδ : 0 < ε / (2 * (C + 1)) := by positivity
  have hZ : ∀ i, ∀ᶠ t in l, ∀ y ∈ A.image i,
      dist (A.chartZeroOrder D i y) (A.chartZeroOrder (L t) i y) < ε / (2 * (C + 1)) :=
    fun i ↦ Metric.tendstoUniformlyOn_iff.1 (h i) _ hδ
  filter_upwards [eventually_all.2 hZ] with t ht
  -- The zeroth-order terms are within `δ = ε / (2 (C + 1))`, so the realizations within `C δ < ε`.
  have hle := hCL hD hDs (hL t) (hLs t) hδ.le fun i y hy ↦
    ((dist_eq_norm (A.chartZeroOrder (L t) i y) (A.chartZeroOrder D i y)).symm.trans
      (dist_comm _ _)).trans_le (ht i y hy).le
  calc dist ((hL t).sobolevL A (hLs t) μ p) (hD.sobolevL A hDs μ p)
      = ‖(hL t).sobolevL A (hLs t) μ p - hD.sobolevL A hDs μ p‖ :=
        dist_eq_norm ((hL t).sobolevL A (hLs t) μ p) (hD.sobolevL A hDs μ p)
    _ ≤ C * (ε / (2 * (C + 1))) := hle
    _ < ε := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith

/-- **Continuity of the realizations in a parameter.** Let `L t` be smooth real Cauchy–Riemann
operators on `V`, indexed by a topological space, whose zeroth-order terms in the charts of the
atlas are jointly continuous in the parameter and the chart coordinate at every point `(t₀, y)`
with `y` in the closure of a chart image. Then their realizations `W^{1,p} → Lᵖ`, `1 ≤ p < ∞`, are
continuous in operator norm at `t₀`. -/
theorem continuousAt_sobolevL_of_continuousAt_chartZeroOrder [TopologicalSpace ι] {t₀ : ι}
    (hp_top : p ≠ ⊤)
    (h : ∀ i, ∀ y ∈ closure (A.image i : Set ℂ),
      ContinuousAt (fun q : ι × ℂ ↦ A.chartZeroOrder (L q.1) i q.2) (t₀, y)) :
    ContinuousAt (fun t ↦ (hL t).sobolevL A (hLs t) μ p) t₀ :=
  tendsto_sobolevL_of_tendstoUniformlyOn A (hL t₀) (hLs t₀) μ hL hLs hp_top fun i ↦
    (((A.isCompact_chart_image_closure_dom i).of_isClosed_subset isClosed_closure
      (A.closure_image_subset_chart_image_closure_dom i)).tendstoUniformlyOn_of_continuousAt
        (h i)).mono subset_closure

/-- **Continuity of the realizations on a set of parameters.** Let `L t` be smooth real
Cauchy–Riemann operators on `V`, indexed by a topological space, whose zeroth-order terms in the
charts of the atlas are jointly continuous in the parameter and the chart coordinate on `s` times
the closure of each chart image. Then their realizations `W^{1,p} → Lᵖ`, `1 ≤ p < ∞`, are
continuous on `s` in operator norm. -/
theorem continuousOn_sobolevL_of_continuousOn_chartZeroOrder [TopologicalSpace ι] {s : Set ι}
    (hp_top : p ≠ ⊤)
    (h : ∀ i, ContinuousOn (fun q : ι × ℂ ↦ A.chartZeroOrder (L q.1) i q.2)
      (s ×ˢ closure (A.image i : Set ℂ))) :
    ContinuousOn (fun t ↦ (hL t).sobolevL A (hLs t) μ p) s := fun t₀ ht₀ ↦
  tendsto_sobolevL_of_tendstoUniformlyOn A (hL t₀) (hLs t₀) μ hL hLs hp_top fun i u hu ↦ by
    have hi : ContinuousOn (Function.uncurry fun t y ↦ A.chartZeroOrder (L t) i y)
        (s ×ˢ closure (A.image i : Set ℂ)) := h i
    obtain ⟨v, hv, hvu⟩ := ((A.isCompact_chart_image_closure_dom i).of_isClosed_subset
      isClosed_closure (A.closure_image_subset_chart_image_closure_dom i)).mem_uniformity_of_prod
        hi ht₀ (symm_le_uniformity hu)
    filter_upwards [hv] with t ht y hy
    exact hvu t ht y (subset_closure hy)

/-- **Continuity of the realizations of a family.** If the zeroth-order terms of smooth real
Cauchy–Riemann operators `L t` in the charts of the atlas are jointly continuous in the parameter
and the chart coordinate on the product of the parameter space with the closure of each chart
image, their realizations `W^{1,p} → Lᵖ`, `1 ≤ p < ∞`, depend continuously on `t` in operator
norm. -/
theorem continuous_sobolevL_of_continuousOn_chartZeroOrder [TopologicalSpace ι] (hp_top : p ≠ ⊤)
    (h : ∀ i, ContinuousOn (fun q : ι × ℂ ↦ A.chartZeroOrder (L q.1) i q.2)
      (univ ×ˢ closure (A.image i : Set ℂ))) :
    Continuous fun t ↦ (hL t).sobolevL A (hLs t) μ p :=
  continuousOn_univ.1 (continuousOn_sobolevL_of_continuousOn_chartZeroOrder A μ hL hLs hp_top h)

/-- **The incidence sign is constant along families with continuous coefficients.** Let `L t` be
smooth real Cauchy–Riemann operators on `V` whose zeroth-order terms in the charts of the atlas
are jointly continuous in `t` and the chart coordinate on the product of the interval between `a`
and `b` with the closure of each chart image, and whose incidence operators at the points `x`
are bijective for every such `t`, `1 < p < ∞`. Then `L a` and `L b` have the same incidence sign
at `x`. -/
theorem incidenceSign_eq_of_forall_bijective_of_continuousOn [∀ x, ContinuousSMul ℂ (V x)]
    {L : ℝ → (Π x : M, V x) → Π x : M, TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] V x}
    (hL : ∀ t, IsRealCauchyRiemannOperator F (ofComplexManifold ℂ M) (L t))
    (hLs : ∀ t, ContMDiffCovariantDerivativeOn F ∞ (L t) univ) {a b : ℝ}
    (hcont : ∀ i, ContinuousOn (fun q : ℝ × ℂ ↦ A.chartZeroOrder (L q.1) i q.2)
      (uIcc a b ×ˢ closure (A.image i : Set ℂ)))
    (hp : 1 < p) (hp_top : p ≠ ⊤)
    (hc : SobolevSection.HasContinuousRepresentatives A volume p 1) {ι' : Type*} [Finite ι']
    (x : ι' → M)
    (hb : ∀ t ∈ uIcc a b, Function.Bijective (sobolevLIncidence A (hL t) (hLs t) hc x)) :
    (hL a).incidenceSign A (hLs a) hp hp_top hc x =
      (hL b).incidenceSign A (hLs b) hp hp_top hc x :=
  incidenceSign_eq_of_forall_bijective A hL hLs
    (continuousOn_sobolevL_of_continuousOn_chartZeroOrder A volume hL hLs hp_top hcont) hp hp_top
    hc x hb

end IsRealCauchyRiemannOperator

end TauCeti
