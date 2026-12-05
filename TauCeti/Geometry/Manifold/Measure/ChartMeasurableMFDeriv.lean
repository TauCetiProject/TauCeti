/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import TauCeti.Geometry.Manifold.Measure.Atlas
import Mathlib.MeasureTheory.Integral.IntegrableOn
import TauCeti.Geometry.Manifold.ExtChartAt.Image

/-!
# Measurable differential coefficients of a map between manifolds

Let `u : M → N` be a map between manifolds modelled on real normed spaces `E` and `E'`, and let
`Du x : T_xM →L[ℝ] T_{u x}N` be a family of linear maps along `u`, such as a candidate weak
differential. The family need not be continuous, nor `u`, so `Du` is not a section of a continuous
bundle over `M`. Its *coefficients* in a source chart `φ = extChartAt I x₀` and a target chart
`ψ = extChartAt J y₀` are the maps `y ↦ dψ_{u(φ⁻¹ y)} ∘ Du (φ⁻¹ y) ∘ dφ⁻¹_y : E →L[ℝ] E'`
(`TauCeti.chartMFDerivCoeff`), read on the part of the target of `φ` that is mapped into the source
of `ψ`. This set need not be open. The family is *chart measurable*,
`TauCeti.IsChartMeasurableMFDeriv I J u Du`, when every such coefficient map is almost everywhere
strongly measurable on that set for the measure `volume` on the model.

* Changing `Du` on a null set of `M` (`TauCeti.Manifold.ae`) keeps chart measurability
  (`TauCeti.IsChartMeasurableMFDeriv.congr_ae`).
* For maps between normed spaces seen as manifolds over themselves, chart measurability is almost
  everywhere strong measurability of `Du`
  (`TauCeti.isChartMeasurableMFDeriv_modelWithCornersSelf_iff`).
* On a boundaryless source, the differential of a `C¹` map is chart measurable
  (`ContMDiff.isChartMeasurableMFDeriv_mfderiv`): its coefficients are the derivatives of the
  coordinate expressions `ψ ∘ u ∘ φ⁻¹`, continuous on the open set where they are read.

This is the measurability notion for differentials of maps of SobolevMapsBetweenManifolds §3.2,
there called `IsChartMeasurableMFDeriv`; it is stated for models with corners `I`, `J`.

## References

* A. Convent, J. Van Schaftingen, *Intrinsic colocal weak derivatives and Sobolev spaces between
  manifolds*, Ann. Sc. Norm. Super. Pisa Cl. Sci. (5) 16 (2016), §1.1 (measurability on a
  manifold, defined in charts).
-/

public section

open MeasureTheory Set
open scoped Manifold

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N] {u : M → N}
  {Du Du' : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)}

variable (I J) in
/-- The coefficients of a family `Du x : T_xM →L[ℝ] T_{u x}N` along `u` in the preferred charts
`φ` at `x₀` and `ψ` at `y₀`: the map `y ↦ dψ_{u(φ⁻¹ y)} ∘ Du (φ⁻¹ y) ∘ dφ⁻¹_y` on the model. -/
@[expose] noncomputable def chartMFDerivCoeff (x₀ : M) (y₀ : N) (u : M → N)
    (Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)) (y : E) : E →L[ℝ] E' :=
  (mvfderiv J (extChartAt J y₀) (u ((extChartAt I x₀).symm y))).comp
    ((Du ((extChartAt I x₀).symm y)).comp (mfderiv 𝓘(ℝ, E) I (extChartAt I x₀).symm y))

variable (I J) in
/-- The set on which the coefficients of a family along `u` in the preferred charts at `x₀` and
`y₀` are read: the points of the target of the chart at `x₀` that `u` maps into the source of the
chart at `y₀`. -/
@[expose] noncomputable def chartMFDerivDomain (x₀ : M) (y₀ : N) (u : M → N) : Set E :=
  (extChartAt I x₀).target ∩ (extChartAt I x₀).symm ⁻¹' (u ⁻¹' (extChartAt J y₀).source)

variable [MeasureSpace E]

variable (I J) in
/-- A family `Du x : T_xM →L[ℝ] T_{u x}N` along `u` is *chart measurable* when, for every source
chart at `x₀` and target chart at `y₀`, its coefficients are almost everywhere strongly measurable,
for the measure `volume` on the model, on the set of points of the source chart target that `u`
maps into the target chart source. -/
def IsChartMeasurableMFDeriv (u : M → N)
    (Du : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (u x)) : Prop :=
  ∀ (x₀ : M) (y₀ : N), AEStronglyMeasurable (chartMFDerivCoeff I J x₀ y₀ u Du)
    (volume.restrict (chartMFDerivDomain I J x₀ y₀ u))

/-- Unfolding characterization of `IsChartMeasurableMFDeriv`. -/
theorem isChartMeasurableMFDeriv_iff :
    IsChartMeasurableMFDeriv I J u Du ↔ ∀ (x₀ : M) (y₀ : N),
      AEStronglyMeasurable (chartMFDerivCoeff I J x₀ y₀ u Du)
        (volume.restrict (chartMFDerivDomain I J x₀ y₀ u)) :=
  Iff.rfl

/-- For maps between normed spaces seen as manifolds over themselves, a family along `u` is chart
measurable exactly when it is almost everywhere strongly measurable. -/
theorem isChartMeasurableMFDeriv_modelWithCornersSelf_iff {u : E → E'}
    {Du : (x : E) → TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E') (u x)} :
    IsChartMeasurableMFDeriv 𝓘(ℝ, E) 𝓘(ℝ, E') u Du ↔
      AEStronglyMeasurable (β := E →L[ℝ] E') Du volume := by
  have hcoeff (x₀ : E) (y₀ : E') :
      chartMFDerivCoeff 𝓘(ℝ, E) 𝓘(ℝ, E') x₀ y₀ u Du = Du := by
    have h₁ : ⇑(extChartAt 𝓘(ℝ, E) x₀).symm = id := by simp
    have h₂ : ⇑(extChartAt 𝓘(ℝ, E') y₀) = id := by simp
    ext y v
    unfold chartMFDerivCoeff mvfderiv
    rw [h₁, h₂, mfderiv_id, mfderiv_id]
    rfl
  have hdom (x₀ : E) (y₀ : E') : chartMFDerivDomain 𝓘(ℝ, E) 𝓘(ℝ, E') x₀ y₀ u = univ := by
    simp [chartMFDerivDomain]
  simp only [isChartMeasurableMFDeriv_iff, hcoeff, hdom, Measure.restrict_univ, forall_const]

/-! ### Almost-everywhere changes and `C¹` maps -/

section Atlas

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M]

/-- Changing a family along `u` on a null set of `M` keeps chart measurability. -/
theorem IsChartMeasurableMFDeriv.congr_ae (hDu : IsChartMeasurableMFDeriv I J u Du)
    (h : ∀ᶠ x in Manifold.ae I M, Du x = Du' x) : IsChartMeasurableMFDeriv I J u Du' :=
  fun x₀ y₀ ↦ by
  have hae := Manifold.ae_extend_of_ae h (IsManifold.chart_mem_maximalAtlas x₀) volume
  refine (hDu x₀ y₀).congr (ae_restrict_of_ae_restrict_of_subset inter_subset_left ?_)
  refine (ae_restrict_iff' (measurableSet_extChartAt_target x₀)).2 ?_
  filter_upwards [hae] with y hy hyt
  have hy' : Du ((extChartAt I x₀).symm y) = Du' ((extChartAt I x₀).symm y) := hy hyt
  unfold chartMFDerivCoeff
  rw [hy']

omit [(volume : Measure E).IsAddHaarMeasure] in
/-- On a boundaryless source, the differential of a `C¹` map is chart measurable: its coefficients
in a pair of preferred charts are the derivatives of the coordinate expression `ψ ∘ u ∘ φ⁻¹`, which
are continuous on the open set where they are read. -/
theorem _root_.ContMDiff.isChartMeasurableMFDeriv_mfderiv [I.Boundaryless] [IsManifold J 1 N]
    (hu : ContMDiff I J 1 u) : IsChartMeasurableMFDeriv I J u (fun x ↦ mfderiv I J u x) :=
  fun x₀ y₀ ↦ by
  set φ := extChartAt I x₀
  set ψ := extChartAt J y₀
  have hΩ : IsOpen (chartMFDerivDomain I J x₀ y₀ u) :=
    isOpen_extChartAt_target_inter_preimage
      (hu.continuous.isOpen_preimage _ (isOpen_extChartAt_source y₀)) x₀
  -- The coordinate expression is `C¹` on the open set where the coefficients are read.
  have hC1 : ContDiffOn ℝ 1 (ψ ∘ u ∘ φ.symm) (chartMFDerivDomain I J x₀ y₀ u) :=
    (contMDiff_iff.1 hu).2 x₀ y₀
  -- Its derivative is the coefficient map, by the chain rule.
  have hcoeff : ∀ y ∈ chartMFDerivDomain I J x₀ y₀ u,
      fderiv ℝ (ψ ∘ u ∘ φ.symm) y = chartMFDerivCoeff I J x₀ y₀ u (fun x ↦ mfderiv I J u x) y := by
    intro y hy
    have hsymm : MDifferentiableAt 𝓘(ℝ, E) I φ.symm y :=
      (mdifferentiableOn_extChartAt_symm (I := I) (x := x₀) y hy.1).mdifferentiableAt
        ((isOpen_extChartAt_target x₀).mem_nhds hy.1)
    have hψ : MDifferentiableAt J 𝓘(ℝ, E') ψ (u (φ.symm y)) := by
      have h := hy.2
      rw [mem_preimage, mem_preimage, extChartAt_source] at h
      exact mdifferentiableAt_extChartAt h
    have h₁ := mfderiv_comp y (hu.mdifferentiableAt one_ne_zero) hsymm
    have h₂ := mfderiv_comp y hψ ((hu.mdifferentiableAt one_ne_zero).comp y hsymm)
    rw [h₁, mfderiv_eq_fderiv] at h₂
    -- The tangent spaces of the models are the models, and the casts are identities.
    exact ContinuousLinearMap.ext fun v ↦ congrArg (· v) h₂
  refine ((hC1.continuousOn_fderiv_of_isOpen hΩ le_rfl).aestronglyMeasurable
    hΩ.measurableSet).congr ?_
  exact ae_restrict_of_forall_mem hΩ.measurableSet hcoeff

end Atlas

end TauCeti
