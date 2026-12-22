/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred

/-!
# Sobolev maps and maps that read as the identity in preferred charts

The class `W^{1,p}_loc(M, N)` (`TauCeti.IsSobolevMap`) and the weak differential
(`TauCeti.HasWeakMFDerivMap`) are defined by reading a map in the preferred charts. They are
therefore transported, with no analysis, along maps between manifolds with the same model that read
as the identity in preferred charts. The inclusion of an open subset with the inherited charts, and
the identity between two copies of a manifold carrying different metrics
(`TauCeti.WithMetric`), are such maps.

* On the source side, `θ : M' → M` is continuous, the target of the chart at `x` lies in the target
  of the chart at `θ x`, and `θ` carries the inverse of the first chart to the inverse of the second
  there. Then `f ∘ θ` inherits membership from `f`
  (`TauCeti.IsSobolevMap.comp_of_extChartAt_symm_eq`), and the weak differential
  `x ↦ Df (θ x) ∘ dθ_x` (`TauCeti.HasWeakMFDerivMap.comp_of_extChartAt_symm_eq`).
* On the target side, `ι : N → N'` is inducing, the source of the chart at `y` is the preimage of
  the source of the chart at `ι y`, and the second chart after `ι` is the first. Then `ι ∘ g` is a
  member exactly when `g` is (`TauCeti.isSobolevMap_comp_iff_of_extChartAt_eq`), and
  `x ↦ dι_{g x} ∘ Dg x` is a weak differential of `ι ∘ g` exactly when `Dg` is one of `g`
  (`TauCeti.hasWeakMFDerivMap_comp_iff_of_extChartAt_eq`).

Neither side assumes the manifolds boundaryless.
-/

public section

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M M' E' H' N N' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace M'] [ChartedSpace H M']
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace N'] [ChartedSpace H' N']
  {f : M → N} {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {p : ℝ≥0∞}

/-! ### Precomposition -/

section Source

variable {θ : M' → M}

/-- A continuous map that carries the inverse preferred charts of `M'` to those of `M` is
differentiable: it reads as the identity in the preferred charts. -/
private theorem mdifferentiableAt_of_extChartAt_symm_eq (hθ : Continuous θ)
    (htarget : ∀ x, (extChartAt I x).target ⊆ (extChartAt I (θ x)).target)
    (hsymm : ∀ x, ∀ y ∈ (extChartAt I x).target,
      θ ((extChartAt I x).symm y) = (extChartAt I (θ x)).symm y) (x : M') :
    MDifferentiableAt I I θ x := by
  refine (hθ.continuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    (ContinuousLinearMap.id ℝ E) ?_).mdifferentiableAt
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
  rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, hsymm x y hy,
    (extChartAt I (θ x)).right_inv (htarget x hy), ContinuousLinearMap.id_apply]

/-- The chart expression of `x ↦ Df (θ x) ∘ dθ_x` in the preferred chart at `x` is that of `Df` in
the preferred chart at `θ x`, when `θ` carries the inverse of the first chart to that of the
second. -/
theorem chartTangentHom_comp_of_extChartAt_symm_eq [IsManifold I 1 M'] (hθ : Continuous θ)
    (htarget : ∀ x, (extChartAt I x).target ⊆ (extChartAt I (θ x)).target)
    (hsymm : ∀ x, ∀ y ∈ (extChartAt I x).target,
      θ ((extChartAt I x).symm y) = (extChartAt I (θ x)).symm y)
    (ψ : OpenPartialHomeomorph N H') (x : M') {y : E} (hy : y ∈ (extChartAt I x).target) :
    chartTangentHom I J (chartAt H x) ψ (f ∘ θ) (fun z ↦ (Df (θ z)).comp (mfderiv I I θ z)) y =
      chartTangentHom I J (chartAt H (θ x)) ψ f Df y := by
  have hev : θ ∘ (extChartAt I x).symm =ᶠ[𝓝[range I] y] (extChartAt I (θ x)).symm :=
    Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin_of_mem hy) (hsymm x)
  have hyr : y ∈ range I := extChartAt_target_subset_range x hy
  have hmf := hev.mfderivWithin_eq (I := 𝓘(ℝ, E)) (I' := I) (hsymm x y hy)
  rw [mfderiv_comp_mfderivWithin y (mdifferentiableAt_of_extChartAt_symm_eq hθ htarget hsymm _)
    (mdifferentiableWithinAt_extChartAt_symm hy)
    (I.uniqueMDiffOn y hyr)] at hmf
  ext v
  rw [chartTangentHom_apply, chartTangentHom_apply]
  exact apply_eq_of_tangentSpaceCast (I := I) (fun z ξ ↦ mvfderiv J (ψ.extend J) (f z) (Df z ξ))
    (hsymm x y hy) (DFunLike.congr_fun hmf _)

/-- The domain of the representative of `f ∘ θ` at `x` lies in that of `f` at `θ x`. -/
private theorem chartDomain_comp_subset
    (htarget : ∀ x, (extChartAt I x).target ⊆ (extChartAt I (θ x)).target)
    (hsymm : ∀ x, ∀ y ∈ (extChartAt I x).target,
      θ ((extChartAt I x).symm y) = (extChartAt I (θ x)).symm y) (x : M') :
    chartDomain I J (f ∘ θ) x ≤ chartDomain I J f (θ x) := by
  rw [← SetLike.coe_subset_coe, coe_chartDomain, coe_chartDomain]
  refine interior_mono fun y hy ↦ ⟨htarget x hy.1, ?_⟩
  have hy' := hy.2
  rwa [mem_preimage, mem_preimage, Function.comp_apply, Function.comp_apply, hsymm x y hy.1] at hy'

variable [MeasureSpace E]

/-- **Precomposition with a map reading as the identity.** If `f` is in `W^{1,p}_loc(M, N)` and the
continuous map `θ : M' → M` carries the inverses of the preferred charts of `M'` to those of `M`,
then `f ∘ θ` is in `W^{1,p}_loc(M', N)`. -/
theorem IsSobolevMap.comp_of_extChartAt_symm_eq [OpensMeasurableSpace E]
    (hf : IsSobolevMap I J p f) (hθ : Continuous θ)
    (htarget : ∀ x, (extChartAt I x).target ⊆ (extChartAt I (θ x)).target)
    (hsymm : ∀ x, ∀ y ∈ (extChartAt I x).target,
      θ ((extChartAt I x).symm y) = (extChartAt I (θ x)).symm y) :
    IsSobolevMap I J p (f ∘ θ) := by
  refine isSobolevMap_iff.2 ⟨hf.continuous.comp hθ, fun x ↦ ?_⟩
  refine (hf.memW1pLoc (θ x)).congr_mono (fun y hy ↦ ?_) (chartDomain_comp_subset htarget hsymm x)
  simp only [writtenInExtChartAt, Function.comp_apply, hsymm x y (chartDomain_subset hy).1]

/-- **Precomposition with a map reading as the identity.** If `Df` is a weak differential of `f`
and the continuous map `θ : M' → M` carries the inverses of the preferred charts of `M'` to those of
`M`, then `x ↦ Df (θ x) ∘ dθ_x` is a weak differential of `f ∘ θ`. -/
theorem HasWeakMFDerivMap.comp_of_extChartAt_symm_eq [OpensMeasurableSpace E] [IsManifold I 1 M']
    (h : HasWeakMFDerivMap I J f Df) (hθ : Continuous θ)
    (htarget : ∀ x, (extChartAt I x).target ⊆ (extChartAt I (θ x)).target)
    (hsymm : ∀ x, ∀ y ∈ (extChartAt I x).target,
      θ ((extChartAt I x).symm y) = (extChartAt I (θ x)).symm y) :
    HasWeakMFDerivMap I J (f ∘ θ) fun x ↦ (Df (θ x)).comp (mfderiv I I θ x) := by
  refine hasWeakMFDerivMap_iff.2 fun x ↦ ?_
  have hΩ := (chartDomain I J (f ∘ θ) x).isOpen.measurableSet
  refine (((hasWeakMFDerivMap_iff.1 h (θ x)).mono
    (chartDomain_comp_subset htarget hsymm x)).congr_ae ?_).congr_ae_deriv ?_
  · refine ae_restrict_of_forall_mem hΩ fun y hy ↦ ?_
    simp only [writtenInExtChartAt, Function.comp_apply, hsymm x y (chartDomain_subset hy).1]
  · exact ae_restrict_of_forall_mem hΩ fun y hy ↦ (chartTangentHom_comp_of_extChartAt_symm_eq hθ
      htarget hsymm (chartAt H' (f (θ x))) x (chartDomain_subset hy).1).symm

end Source

/-! ### Postcomposition -/

section Target

variable {ι : N → N'} {g : M → N} {Dg : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (g x)}

/-- The domain of the representative of `ι ∘ g` at `x` is that of `g`. -/
private theorem chartDomain_comp_eq
    (hsource : ∀ y, ι ⁻¹' (extChartAt J (ι y)).source = (extChartAt J y).source) (x : M) :
    chartDomain I J (ι ∘ g) x = chartDomain I J g x :=
  Opens.ext <| by
    simp only [coe_chartDomain, Function.comp_apply, preimage_comp, hsource]

/-- The chart expression of `x ↦ dι_{g x} ∘ Dg x` in the preferred chart at `ι y₀` is that of `Dg`
in the preferred chart at `y₀`, when the first chart after `ι` is the second. -/
private theorem chartTangentHom_comp_of_extChartAt_eq [IsManifold J 1 N']
    (hι : Continuous ι)
    (hsource : ∀ y, ι ⁻¹' (extChartAt J (ι y)).source = (extChartAt J y).source)
    (hchart : ∀ y z, extChartAt J (ι y) (ι z) = extChartAt J y z)
    (φ : OpenPartialHomeomorph M H) (y₀ : N) {y : E}
    (hy : g ((φ.extend I).symm y) ∈ (extChartAt J y₀).source) :
    chartTangentHom I J φ (chartAt H' (ι y₀)) (ι ∘ g)
        (fun x ↦ (mfderiv J J ι (g x)).comp (Dg x)) y =
      chartTangentHom I J φ (chartAt H' y₀) g Dg y := by
  set b := g ((φ.extend I).symm y)
  have hιb : MDifferentiableAt J J ι b := by
    refine (hι.continuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
      (ContinuousLinearMap.id ℝ E') ?_).mdifferentiableAt
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := J) b] with w hw
    rw [writtenInExtChartAt, Function.comp_apply, Function.comp_apply, hchart,
      (extChartAt J b).right_inv hw, ContinuousLinearMap.id_apply]
  have hb : ι b ∈ (chartAt H' (ι y₀)).source := by
    rw [← extChartAt_source (I := J)]
    exact (hsource y₀).ge hy
  have hcomp := mvfderiv_comp b (((chartAt H' (ι y₀)).contMDiffAt_extend
    (IsManifold.chart_mem_maximalAtlas (I := J) (n := 1) (ι y₀)) hb).mdifferentiableAt
      one_ne_zero) hιb
  have hfun : (chartAt H' (ι y₀)).extend J ∘ ι = (chartAt H' y₀).extend J := funext (hchart y₀)
  rw [hfun] at hcomp
  ext v
  rw [chartTangentHom_apply, chartTangentHom_apply]
  exact (DFunLike.congr_fun hcomp _).symm

variable [MeasureSpace E]

/-- **Postcomposition with a map reading as the identity.** Let `ι : N → N'` be inducing, and
suppose that the preferred chart of `N` at each `y` is the preferred chart of `N'` at `ι y` read
through `ι`. Then `ι ∘ g` is in `W^{1,p}_loc(M, N')` exactly when `g` is in
`W^{1,p}_loc(M, N)`. -/
theorem isSobolevMap_comp_iff_of_extChartAt_eq (hι : IsInducing ι)
    (hsource : ∀ y, ι ⁻¹' (extChartAt J (ι y)).source = (extChartAt J y).source)
    (hchart : ∀ y z, extChartAt J (ι y) (ι z) = extChartAt J y z) :
    IsSobolevMap I J p (ι ∘ g) ↔ IsSobolevMap I J p g := by
  have hrep (x : M) : writtenInExtChartAt I J x (ι ∘ g) = writtenInExtChartAt I J x g :=
    funext fun _ ↦ hchart _ _
  simp only [isSobolevMap_iff, hrep, chartDomain_comp_eq hsource, hι.continuous_iff]

/-- **Postcomposition with a map reading as the identity.** Let `ι : N → N'` be continuous, and
suppose that the preferred chart of `N` at each `y` is the preferred chart of `N'` at `ι y` read
through `ι`. Then `x ↦ dι_{g x} ∘ Dg x` is a weak differential of `ι ∘ g` exactly when `Dg` is a
weak differential of `g`. -/
theorem hasWeakMFDerivMap_comp_iff_of_extChartAt_eq [OpensMeasurableSpace E]
    [IsManifold J 1 N'] (hι : Continuous ι)
    (hsource : ∀ y, ι ⁻¹' (extChartAt J (ι y)).source = (extChartAt J y).source)
    (hchart : ∀ y z, extChartAt J (ι y) (ι z) = extChartAt J y z) :
    HasWeakMFDerivMap I J (ι ∘ g) (fun x ↦ (mfderiv J J ι (g x)).comp (Dg x)) ↔
      HasWeakMFDerivMap I J g Dg := by
  have hrep (x : M) : writtenInExtChartAt I J x (ι ∘ g) = writtenInExtChartAt I J x g :=
    funext fun _ ↦ hchart _ _
  simp only [hasWeakMFDerivMap_iff, hrep, chartDomain_comp_eq hsource]
  refine forall_congr' fun x ↦ ?_
  have hae := ae_restrict_of_forall_mem (μ := volume) (chartDomain I J g x).isOpen.measurableSet
    fun y hy ↦ chartTangentHom_comp_of_extChartAt_eq (Dg := Dg) hι hsource hchart (chartAt H x)
      (g x) (chartDomain_subset hy).2
  exact ⟨fun h ↦ h.congr_ae_deriv hae, fun h ↦ h.congr_ae_deriv (hae.mono fun _ h ↦ h.symm)⟩

end Target

end TauCeti
