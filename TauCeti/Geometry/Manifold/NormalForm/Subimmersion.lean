/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.NormalForm.ConstantRank
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Comp
import TauCeti.Geometry.Manifold.NormalForm.Theorem
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Subimmersions and the constant rank theorem on Banach manifolds

A map `f : M → N` between manifolds is a `C^n` *subimmersion* at `x`
(`TauCeti.IsSubimmersionAt`) if it reads, in charts of the maximal atlases around `x` and `f x`, as
a continuous linear map with a generalized inverse. Immersions, submersions and, for a boundaryless
target model, constant maps are subimmersions. Diez and Rudolph ask only for a continuous linear
map; the generalized inverse is what makes the subimmersions, on boundaryless Banach manifolds,
exactly the maps with normal-form charts (`TauCeti.NormalFormAt`) of singular part `0`.

The rank of the derivative of a subimmersion of positive order is locally constant. The **constant
rank theorem** is the converse for finite rank: a `C^n` map, `1 ≤ n`, between boundaryless Banach
manifolds over `ℝ` or `ℂ` is a subimmersion at `x` as soon as the rank of its derivative is finite
and constant near `x`. The rank is the cardinal `Module.rank`, so rank `0` means that the
derivative vanishes.

For the constant rank theorem, take normal-form charts of `f` at `x`, in which `f` reads as
an abstract normal form `v ↦ T v + s v`. Its derivative at the image of a point near `x` has the
rank of the derivative of `f` there, so the singular part `s` vanishes near `0`
(`TauCeti.AbstractNormalForm.eventuallyEq_singular_zero_of_eventually_rank_le`).

## Main definitions

* `TauCeti.SubimmersionAtProp`: `f` reads in two given charts as a continuous linear map with a
  generalized inverse.
* `TauCeti.IsSubimmersionAt`: `f` is a `C^n` subimmersion at `x`. It is built from charts by
  `TauCeti.IsSubimmersionAt.mk_of_charts` and `TauCeti.IsSubimmersionAt.mk_of_continuousAt`, and
  provides charts `h.domChart` and `h.codChart` in which `f` reads as the continuous linear map
  `h.linear` (`TauCeti.IsSubimmersionAt.writtenInCharts`).

## Main results

* `TauCeti.isLocalSourceTargetProperty_subimmersionAtProp`: being a subimmersion is a local
  property.
* `Manifold.IsImmersionAt.isSubimmersionAt`, `Manifold.IsSubmersionAt.isSubimmersionAt` and
  `TauCeti.isSubimmersionAt_const`: immersions, submersions and constant maps are subimmersions.
* `ContinuousLinearMap.isSubimmersionAt_iff`: a continuous linear map is a `C^n` subimmersion,
  `1 ≤ n`, exactly when it has a generalized inverse.
* `TauCeti.IsSubimmersionAt.eventually`: a subimmersion at `x` is a subimmersion near `x`.
* `TauCeti.IsSubimmersionAt.hasGeneralizedInverse_mfderiv`: the derivative of a subimmersion has a
  generalized inverse.
* `TauCeti.IsSubimmersionAt.eventually_rank_eq`: the rank of the derivative of a subimmersion is
  locally constant.
* `TauCeti.isSubimmersionAt_iff_exists_normalFormAt`: on boundaryless Banach manifolds, a map is a
  subimmersion at `x` exactly when it has normal-form charts at `x` with singular part `0`.
* `ContMDiffOn.isSubimmersionAt_of_eventually_rank_eq`: the constant rank theorem.
* `ContMDiffOn.isSubimmersionAt_iff_eventually_rank_eq`: at a point of finite rank, being a
  subimmersion is local constancy of the rank.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, the paragraph after Definition 3.2 and
  Proposition 3.3.
* M. Rothgang and S. Naranjo Guevara, the Mathlib modules `Mathlib.Geometry.Manifold.Immersion`,
  `Mathlib.Geometry.Manifold.Submersion` and `Mathlib.Geometry.Manifold.LocalSourceTargetProperty`.
  The definition of subimmersions by a local property of charts of the maximal atlases, the proof
  that this property is local, and the constructors and chart accessors adapt this framework.
-/

public section

noncomputable section

open Filter Manifold Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G}
  {M : Type*} [TopologicalSpace M] {N : Type*} [TopologicalSpace N]

variable (I J M N) in
/-- The local property of being a subimmersion: `f : M → N` reads in the charts `φ` of `M` and `ψ`
of `N` as a continuous linear map with a generalized inverse. -/
@[expose]
def SubimmersionAtProp (f : M → N) (φ : OpenPartialHomeomorph M H)
    (ψ : OpenPartialHomeomorph N G) : Prop :=
  ∃ T : E →L[𝕜] E', T.HasGeneralizedInverse ∧
    EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target

/-- Restricting a chart shrinks the target of its extension: `restr` intersects the target of `φ`
with a preimage, and `extend` takes the preimage of the target under the inverse of the model. -/
private theorem extend_restr_target_subset (φ : OpenPartialHomeomorph M H) (U : Set M) :
    ((φ.restr U).extend I).target ⊆ (φ.extend I).target := by
  simp; grind

/-- Being a subimmersion is a local property. -/
theorem isLocalSourceTargetProperty_subimmersionAtProp :
    IsLocalSourceTargetProperty (SubimmersionAtProp I J M N) where
  mono_source _ := fun ⟨T, hT, hf⟩ ↦ ⟨T, hT, hf.mono (extend_restr_target_subset _ _)⟩
  congr {f g φ ψ} hfg := fun ⟨T, hT, hf⟩ ↦ by
    refine ⟨T, hT, EqOn.trans (fun v hv ↦ ?_) hf⟩
    have hv' : (φ.extend I).symm v ∈ φ.source := by
      simpa only [φ.extend_source] using (φ.extend I).map_target hv
    simp only [Function.comp_apply, hfg hv']

variable [ChartedSpace H M] [ChartedSpace G N]

variable (I J) in
/-- `f : M → N` is a `C^n` *subimmersion* at `x` if there are charts `φ` and `ψ` of the maximal
atlases of `M` and `N` around `x` and `f x`, with `f` mapping `φ.source` into `ψ.source`, in which
`f` reads as a continuous linear map with a generalized inverse.

[Diez–Rudolph, the paragraph after Definition 3.2] ask only for a continuous linear map. -/
@[expose]
def IsSubimmersionAt (n : WithTop ℕ∞) (f : M → N) (x : M) : Prop :=
  LiftSourceTargetPropertyAt I J n f x (SubimmersionAtProp I J M N)

variable {n : WithTop ℕ∞} {f g : M → N} {x : M}

namespace IsSubimmersionAt

/-- A map that sends the source of a chart around `x` into the source of a chart of the target, both
charts of the maximal atlases, and reads in these charts as a continuous linear map with a
generalized inverse, is a subimmersion at `x`. For a map that is continuous at `x`, it is enough
that `f x` lies in the source of the second chart
(`TauCeti.IsSubimmersionAt.mk_of_continuousAt`). -/
theorem mk_of_charts {T : E →L[𝕜] E'} (hT : T.HasGeneralizedInverse)
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N G} (hx : x ∈ φ.source)
    (hφ : φ ∈ IsManifold.maximalAtlas I n M) (hψ : ψ ∈ IsManifold.maximalAtlas J n N)
    (hsource : φ.source ⊆ f ⁻¹' ψ.source)
    (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target) :
    IsSubimmersionAt I J n f x :=
  ⟨φ, ψ, hx, hsource hx, hφ, hψ, hsource, T, hT, h⟩

/-- A map that is continuous at `x` and reads as a continuous linear map with a generalized inverse
in charts of the maximal atlases around `x` and `f x` is a subimmersion at `x`. -/
theorem mk_of_continuousAt (hf : ContinuousAt f x) {T : E →L[𝕜] E'} (hT : T.HasGeneralizedInverse)
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N G} (hx : x ∈ φ.source)
    (hfx : f x ∈ ψ.source) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    (hψ : ψ ∈ IsManifold.maximalAtlas J n N)
    (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target) :
    IsSubimmersionAt I J n f x :=
  LiftSourceTargetPropertyAt.mk_of_continuousAt hf isLocalSourceTargetProperty_subimmersionAtProp
    φ ψ hx hfx hφ hψ ⟨T, hT, h⟩

/-- A chart of `M` around `x`. In the charts `h.domChart` and `h.codChart`, the subimmersion `f`
reads as the continuous linear map `h.linear`. -/
def domChart (h : IsSubimmersionAt I J n f x) : OpenPartialHomeomorph M H :=
  LiftSourceTargetPropertyAt.domChart h

/-- A chart of `N` around `f x`. In the charts `h.domChart` and `h.codChart`, the subimmersion `f`
reads as the continuous linear map `h.linear`. -/
def codChart (h : IsSubimmersionAt I J n f x) : OpenPartialHomeomorph N G :=
  LiftSourceTargetPropertyAt.codChart h

/-- The base point lies in the source of the chart of `M`. -/
theorem mem_domChart_source (h : IsSubimmersionAt I J n f x) : x ∈ h.domChart.source :=
  LiftSourceTargetPropertyAt.mem_domChart_source h

/-- The image of the base point lies in the source of the chart of `N`. -/
theorem mem_codChart_source (h : IsSubimmersionAt I J n f x) : f x ∈ h.codChart.source :=
  LiftSourceTargetPropertyAt.mem_codChart_source h

/-- The chart of `M` belongs to the maximal atlas. -/
theorem domChart_mem_maximalAtlas (h : IsSubimmersionAt I J n f x) :
    h.domChart ∈ IsManifold.maximalAtlas I n M :=
  LiftSourceTargetPropertyAt.domChart_mem_maximalAtlas h

/-- The chart of `N` belongs to the maximal atlas. -/
theorem codChart_mem_maximalAtlas (h : IsSubimmersionAt I J n f x) :
    h.codChart ∈ IsManifold.maximalAtlas J n N :=
  LiftSourceTargetPropertyAt.codChart_mem_maximalAtlas h

/-- The source of the chart of `M` lies in the preimage of the source of the chart of `N`. -/
theorem source_subset_preimage_source (h : IsSubimmersionAt I J n f x) :
    h.domChart.source ⊆ f ⁻¹' h.codChart.source :=
  LiftSourceTargetPropertyAt.source_subset_preimage_source h

/-- The continuous linear map that the subimmersion `f` reads as in the charts `h.domChart` and
`h.codChart`. -/
def linear (h : IsSubimmersionAt I J n f x) : E →L[𝕜] E' :=
  Classical.choose (LiftSourceTargetPropertyAt.property h)

/-- The continuous linear map that a subimmersion reads as in its charts has a generalized
inverse. -/
theorem hasGeneralizedInverse_linear (h : IsSubimmersionAt I J n f x) :
    h.linear.HasGeneralizedInverse :=
  (Classical.choose_spec (LiftSourceTargetPropertyAt.property h)).1

/-- A subimmersion reads as the continuous linear map `h.linear` in the charts `h.domChart` and
`h.codChart`. -/
theorem writtenInCharts (h : IsSubimmersionAt I J n f x) :
    EqOn (h.codChart.extend J ∘ f ∘ (h.domChart.extend I).symm) h.linear
      (h.domChart.extend I).target :=
  (Classical.choose_spec (LiftSourceTargetPropertyAt.property h)).2

/-- A subimmersion at `x` has the property `TauCeti.SubimmersionAtProp` in charts of the maximal
atlases around `x` and `f x`, so that the results on `Manifold.LiftSourceTargetPropertyAt` apply. -/
theorem property (h : IsSubimmersionAt I J n f x) :
    LiftSourceTargetPropertyAt I J n f x (SubimmersionAtProp I J M N) :=
  h

/-- A map that agrees near `x` with a subimmersion at `x` is a subimmersion at `x`. -/
theorem congr_of_eventuallyEq (hf : IsSubimmersionAt I J n f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsSubimmersionAt I J n g x :=
  LiftSourceTargetPropertyAt.congr_of_eventuallyEq isLocalSourceTargetProperty_subimmersionAtProp
    hf.property hfg

/-- **Subimmersions at `x` are subimmersions near `x`.** -/
theorem eventually (h : IsSubimmersionAt I J n f x) : ∀ᶠ y in 𝓝 x, IsSubimmersionAt I J n f y :=
  IsOpen.liftSourceTargetPropertyAt.mem_nhds h

end IsSubimmersionAt

/-- Maps that agree near `x` are subimmersions at `x` together. -/
theorem isSubimmersionAt_congr (hfg : f =ᶠ[𝓝 x] g) :
    IsSubimmersionAt I J n f x ↔ IsSubimmersionAt I J n g x :=
  ⟨fun h ↦ h.congr_of_eventuallyEq hfg, fun h ↦ h.congr_of_eventuallyEq hfg.symm⟩

/-! ### Immersions, submersions and constant maps -/

/-- An immersion with a given complement is a subimmersion. -/
theorem _root_.Manifold.IsImmersionAtOfComplement.isSubimmersionAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (h : IsImmersionAtOfComplement F I J n f x) :
    IsSubimmersionAt I J n f x :=
  .mk_of_charts (T := h.equiv ∘L .inl 𝕜 E F)
    (h.equiv.hasLeftInverse.comp .inl).hasGeneralizedInverse h.mem_domChart_source
    h.domChart_mem_maximalAtlas h.codChart_mem_maximalAtlas h.source_subset_preimage_source
    (h.writtenInCharts.trans fun v _ ↦ by simp)

/-- **Immersions are subimmersions.** -/
theorem _root_.Manifold.IsImmersionAt.isSubimmersionAt (h : IsImmersionAt I J n f x) :
    IsSubimmersionAt I J n f x :=
  h.isImmersionAtOfComplement_complement.isSubimmersionAt

/-- A submersion with a given complement is a subimmersion. -/
theorem _root_.Manifold.IsSubmersionAtOfComplement.isSubimmersionAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (h : IsSubmersionAtOfComplement F I J n f x) :
    IsSubimmersionAt I J n f x :=
  .mk_of_charts (T := .fst 𝕜 E' F ∘L h.equiv)
    (ContinuousLinearMap.HasRightInverse.fst.comp h.equiv.hasRightInverse).hasGeneralizedInverse
    h.mem_domChart_source h.domChart_mem_maximalAtlas h.codChart_mem_maximalAtlas
    h.source_subset_preimage_source
    (h.writtenInCharts.trans fun v _ ↦ by simp)

/-- **Submersions are subimmersions.** -/
theorem _root_.Manifold.IsSubmersionAt.isSubimmersionAt (h : IsSubmersionAt I J n f x) :
    IsSubimmersionAt I J n f x :=
  h.isSubmersionAtOfComplement_complement.isSubimmersionAt

variable (I J n) in
/-- **Constant maps are subimmersions**, if the model of the target has no boundary: they read as
the zero map in a chart of the target centred at their value. -/
theorem isSubimmersionAt_const [J.Boundaryless] [IsManifold I n M] [IsManifold J n N] (x : M)
    (y : N) : IsSubimmersionAt I J n (fun _ ↦ y) x := by
  have hy := IsManifold.chart_mem_maximalAtlas (I := J) (n := n) y
  obtain ⟨ψ, hψ, hψe⟩ :=
    ((chartAt G y).centeredPartialDiffeomorph hy y).exists_maximalAtlas_extend_eq
  have hyψ : y ∈ ψ.source := by
    rw [← ψ.extend_source (I := J), hψe, OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
    exact mem_chart_source G y
  refine .mk_of_continuousAt continuousAt_const
    ContinuousLinearMap.hasGeneralizedInverse_zero (mem_chart_source H x) hyψ
    (IsManifold.chart_mem_maximalAtlas x) hψ fun v _ ↦ ?_
  rw [Function.comp_apply, Function.comp_apply, hψe, zero_apply]
  exact OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ hy y

/-! ### The derivative of a subimmersion -/

namespace IsSubimmersionAt

/-- A `C^n` subimmersion at `x` is `C^n` on the source of its chart of `M`. -/
theorem contMDiffOn (h : IsSubimmersionAt I J n f x) : ContMDiffOn I J n f h.domChart.source :=
  contMDiffOn_of_eqOn_extend h.domChart_mem_maximalAtlas h.codChart_mem_maximalAtlas
    h.source_subset_preimage_source h.linear.contDiff.contDiffOn h.writtenInCharts

/-- A `C^n` subimmersion at `x` is `C^n` at `x`. -/
theorem contMDiffAt (h : IsSubimmersionAt I J n f x) : ContMDiffAt I J n f x :=
  h.contMDiffOn.contMDiffAt (h.domChart.open_source.mem_nhds h.mem_domChart_source)

/-- Up to continuous linear equivalences, the derivative of a subimmersion of positive order is
`h.linear`, at every point of the source of the chart of `M`. -/
theorem exists_equiv_comp_mfderiv_eq (h : IsSubimmersionAt I J n f x) (hn : 1 ≤ n) {y : M}
    (hy : y ∈ h.domChart.source) :
    ∃ (c : TangentSpace J (f y) ≃L[𝕜] E') (d : TangentSpace I y ≃L[𝕜] E),
      c.toContinuousLinearMap ∘L mfderiv I J f y = h.linear ∘L d.toContinuousLinearMap :=
  exists_equiv_comp_mfderiv_eq_of_eqOn_extend
    (IsManifold.maximalAtlas_subset_of_le hn h.domChart_mem_maximalAtlas)
    (IsManifold.maximalAtlas_subset_of_le hn h.codChart_mem_maximalAtlas)
    h.source_subset_preimage_source h.writtenInCharts hy

/-- **The derivative of a subimmersion has a generalized inverse**, if the order of the
subimmersion is positive. -/
theorem hasGeneralizedInverse_mfderiv (h : IsSubimmersionAt I J n f x) (hn : 1 ≤ n) :
    (mfderiv I J f x).HasGeneralizedInverse := by
  obtain ⟨c, d, hcd⟩ := h.exists_equiv_comp_mfderiv_eq hn h.mem_domChart_source
  rw [← ContinuousLinearMap.hasGeneralizedInverse_equiv_comp_iff (e := c), hcd]
  exact ContinuousLinearMap.hasGeneralizedInverse_comp_equiv_iff.2 h.hasGeneralizedInverse_linear

/-- **The rank of the derivative of a subimmersion is locally constant**, as a cardinal, if the
order of the subimmersion is positive. -/
theorem eventually_rank_eq (h : IsSubimmersionAt I J n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x,
      Module.rank 𝕜 (mfderiv I J f y).range = Module.rank 𝕜 (mfderiv I J f x).range := by
  have hrank (y : M) (hy : y ∈ h.domChart.source) :
      Module.rank 𝕜 (mfderiv I J f y).range = Module.rank 𝕜 h.linear.range := by
    obtain ⟨c, d, hcd⟩ := h.exists_equiv_comp_mfderiv_eq hn hy
    exact (LinearMap.rank_range_eq_of_comp_eq (mfderiv I J f y).toLinearMap c.toLinearEquiv
      d.surjective congr(ContinuousLinearMap.toLinearMap $hcd.symm)).symm
  filter_upwards [h.domChart.open_source.mem_nhds h.mem_domChart_source] with y hy
  rw [hrank y hy, hrank x h.mem_domChart_source]

end IsSubimmersionAt

/-! ### Continuous linear maps -/

/-- A continuous linear map with a generalized inverse is a subimmersion at every point. -/
theorem _root_.ContinuousLinearMap.HasGeneralizedInverse.isSubimmersionAt {T : E →L[𝕜] E'}
    (hT : T.HasGeneralizedInverse) (x : E) : IsSubimmersionAt 𝓘(𝕜, E) 𝓘(𝕜, E') n T x :=
  .mk_of_continuousAt T.continuous.continuousAt hT (mem_chart_source E x)
    (mem_chart_source E' (T x)) (IsManifold.chart_mem_maximalAtlas x)
    (IsManifold.chart_mem_maximalAtlas (T x)) fun v _ ↦ by simp

/-- A continuous linear map is a `C^n` subimmersion at a point, `1 ≤ n`, exactly when it has a
generalized inverse. -/
theorem _root_.ContinuousLinearMap.isSubimmersionAt_iff {T : E →L[𝕜] E'} {x : E} (hn : 1 ≤ n) :
    IsSubimmersionAt 𝓘(𝕜, E) 𝓘(𝕜, E') n T x ↔ T.HasGeneralizedInverse := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.isSubimmersionAt x⟩
  have h' := h.hasGeneralizedInverse_mfderiv hn
  rwa [ContinuousLinearMap.mfderiv_eq] at h'

/-! ### Normal-form charts with vanishing singular part -/

/-- If `f` has normal-form charts at `x` whose linear part has a generalized inverse and whose
singular part vanishes near `0`, then `f` is a subimmersion at `x`. On Banach spaces the linear part
always has a generalized inverse (`TauCeti.AbstractNormalForm.hasGeneralizedInverse_linear`). -/
theorem NormalFormAt.isSubimmersionAt [I.Boundaryless] [J.Boundaryless] [IsManifold I n M]
    [IsManifold J n N] (h : NormalFormAt I J n f x)
    (hT : h.normalForm.linear.HasGeneralizedInverse) (hs : h.normalForm.singular =ᶠ[𝓝 0] 0) :
    IsSubimmersionAt I J n f x := by
  obtain ⟨φ, hφ, ψ, hψ, hφe, -, hx, hmaps, heq⟩ := h.exists_maximalAtlas_eqOn
  -- Restrict the chart of `M` to the points whose image has a neighbourhood where `s = 0`.
  let U : Set M := φ.source ∩ φ.extend I ⁻¹' interior {v | h.normalForm.singular v = 0}
  have hU : IsOpen U := φ.isOpen_extend_preimage isOpen_interior
  have h0 : φ.extend I x = 0 := by
    rw [hφe]
    exact h.domChart_self
  have hxU : x ∈ U := ⟨hx, by rw [mem_preimage, h0]; exact mem_interior_iff_mem_nhds.2 hs⟩
  refine .mk_of_charts hT (φ := φ.restr U) (ψ := ψ) ?_
    (restr_mem_maximalAtlas _ hφ hU) hψ ?_ fun v hv ↦ ?_
  · rw [φ.restr_source' U hU]
    exact ⟨hx, hxU⟩
  · rw [φ.restr_source' U hU]
    exact fun y hy ↦ hmaps hy.1
  · have hvt : v ∈ (φ.extend I).target := extend_restr_target_subset φ U hv
    have hvU : (φ.extend I).symm v ∈ φ.source ∩ U := by
      have := ((φ.restr U).extend I).map_target hv
      rwa [(φ.restr U).extend_source, φ.restr_source' U hU] at this
    have hsv : h.normalForm.singular v = 0 := by
      have := interior_subset hvU.2.2
      rwa [(φ.extend I).right_inv hvt] at this
    have := heq hvt
    rwa [h.normalForm.apply_def, hsv, add_zero] at this

/-- If `f` reads as a continuous linear map `T` in extended charts, it still reads as `T` after the
charts are centred at a point `x` and at `f x`: the translations cancel since `T` is linear. -/
private theorem eqOn_centeredPartialDiffeomorph [I.Boundaryless] [J.Boundaryless] {T : E →L[𝕜] E'}
    {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N G}
    (hφ : φ ∈ IsManifold.maximalAtlas I n M) (hψ : ψ ∈ IsManifold.maximalAtlas J n N)
    (hx : x ∈ φ.source) (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target) :
    EqOn (ψ.centeredPartialDiffeomorph hψ (f x) ∘ f ∘ (φ.centeredPartialDiffeomorph hφ x).symm) T
      (φ.centeredPartialDiffeomorph hφ x).target := by
  intro v hv
  rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_target, mem_preimage] at hv
  have hv' : v + φ.extend I x ∈ (φ.extend I).target := by
    rw [φ.extend_target, I.range_eq_univ, inter_univ]
    exact hv
  have hx' : x ∈ (φ.extend I).source := by rwa [φ.extend_source]
  have hsymm : (φ.centeredPartialDiffeomorph hφ x).symm v =
      (φ.extend I).symm (v + φ.extend I x) := by
    rw [← PartialDiffeomorph.coe_toPartialEquiv_symm,
      OpenPartialHomeomorph.centeredPartialDiffeomorph_symm_apply, φ.extend_coe_symm,
      Function.comp_apply]
  have hreadx : ψ.extend J (f x) = T (φ.extend I x) := by
    simpa only [Function.comp_apply, (φ.extend I).left_inv hx'] using
      h ((φ.extend I).map_source hx')
  have hreadv : ψ.extend J (f ((φ.extend I).symm (v + φ.extend I x))) = T (v + φ.extend I x) :=
    h hv'
  rw [Function.comp_apply, Function.comp_apply, hsymm,
    OpenPartialHomeomorph.centeredPartialDiffeomorph_apply, hreadv, hreadx, ← map_sub,
    add_sub_cancel_right]

/-- On boundaryless models, a subimmersion at `x` has normal-form charts at `x` with singular part
`0`. -/
theorem IsSubimmersionAt.exists_normalFormAt [I.Boundaryless] [J.Boundaryless]
    (h : IsSubimmersionAt I J n f x) :
    ∃ A : NormalFormAt I J n f x, A.normalForm.singular = 0 := by
  obtain ⟨C, hC⟩ := h.hasGeneralizedInverse_linear.closedComplemented_ker.exists_isTopCompl
  obtain ⟨Q, hQ⟩ := h.hasGeneralizedInverse_linear.closedComplemented_range.exists_isTopCompl
  exact ⟨
    { domChart := h.domChart.centeredPartialDiffeomorph h.domChart_mem_maximalAtlas x
      codChart := h.codChart.centeredPartialDiffeomorph h.codChart_mem_maximalAtlas (f x)
      mem_domChart_source := by
        rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
        exact h.mem_domChart_source
      domChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ x
      codChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ (f x)
      mapsTo := by
        rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_source,
          OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
        exact h.source_subset_preimage_source
      normalForm := .ofLinear h.linear C Q hC hQ.symm
      target_subset_source := by
        rw [AbstractNormalForm.ofLinear_source]
        exact subset_univ _
      eqOn := fun v hv ↦ (eqOn_centeredPartialDiffeomorph h.domChart_mem_maximalAtlas
        h.codChart_mem_maximalAtlas h.mem_domChart_source h.writtenInCharts hv).trans
          (AbstractNormalForm.ofLinear_apply ..).symm },
    AbstractNormalForm.ofLinear_singular ..⟩

/-- **Subimmersions are the maps with normal-form charts of singular part `0`**, on boundaryless
Banach manifolds. -/
theorem isSubimmersionAt_iff_exists_normalFormAt [CompleteSpace E] [CompleteSpace E']
    [I.Boundaryless] [J.Boundaryless] [IsManifold I n M] [IsManifold J n N] :
    IsSubimmersionAt I J n f x ↔ ∃ h : NormalFormAt I J n f x, h.normalForm.singular = 0 :=
  ⟨fun h ↦ h.exists_normalFormAt, fun ⟨h, hs⟩ ↦
    h.isSubimmersionAt h.normalForm.hasGeneralizedInverse_linear (.of_eq hs)⟩

end TauCeti

/-! ### The constant rank theorem -/

section ConstantRank

open TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} [I.Boundaryless] [J.Boundaryless]
  {n : WithTop ℕ∞} [IsManifold I n M] [IsManifold J n N] {f : M → N} {s : Set M} {x : M}

/-- **The constant rank theorem on Banach manifolds**, for a rank that does not exceed its value at
`x`. Let `f` be `C^n`, `1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with
boundaryless models, the model of `M` being a Banach space. If the derivative of `f` has finite rank
at `x` and at most this rank near `x`, then `f` is a subimmersion at `x`. -/
theorem ContMDiffOn.isSubimmersionAt_of_eventually_rank_le [CompleteSpace E]
    [FiniteDimensional 𝕜 (mfderiv I J f x).range] (hf : ContMDiffOn I J n f s)
    (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n)
    (hr : ∀ᶠ y in 𝓝 x,
      Module.rank 𝕜 (mfderiv I J f y).range ≤ Module.rank 𝕜 (mfderiv I J f x).range) :
    IsSubimmersionAt I J n f x := by
  obtain ⟨h⟩ := hasNormalFormAt_iff_nonempty.1
    (hf.hasNormalFormAt_of_finiteDimensional_range hs hx hn)
  have hrx := h.rank_range_fderiv_normalForm_eq hn h.mem_domChart_source
  rw [h.domChart_self, h.normalForm.hasFDerivAt_zero.fderiv] at hrx
  have : FiniteDimensional 𝕜 h.normalForm.linear.range :=
    Module.rank_lt_aleph0_iff.1 (hrx ▸ Module.rank_lt_aleph0 𝕜 _)
  refine h.isSubimmersionAt h.normalForm.linear.hasGeneralizedInverse_of_finiteDimensional_range
    (h.normalForm.eventuallyEq_singular_zero_of_eventually_rank_le hn ?_)
  have hcont : Tendsto h.domChart.toPartialEquiv.symm (𝓝 (h.domChart x)) (𝓝 x) := by
    have := (h.domChart.symm.contMDiffOn.continuousOn.continuousAt (h.domChart.open_target.mem_nhds
      (h.domChart.map_source h.mem_domChart_source))).tendsto
    rwa [← PartialDiffeomorph.coe_toPartialEquiv_symm,
      h.domChart.left_inv h.mem_domChart_source] at this
  rw [h.domChart_self] at hcont
  filter_upwards [hcont.eventually hr, h.domChart.open_target.mem_nhds h.zero_mem_domChart_target]
    with v hv hvt
  have hv' := h.rank_range_fderiv_normalForm_eq hn (h.domChart.map_target hvt)
  rw [h.domChart.right_inv hvt] at hv'
  rw [hrx, hv']
  exact hv

/-- **The constant rank theorem on Banach manifolds** [Diez–Rudolph, Proposition 3.3(3)]. Let `f`
be `C^n`, `1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with boundaryless
models, the model of `M` being a Banach space. If the derivative of `f` has the same finite rank `r`
at all points near `x`, then `f` is a subimmersion at `x`. -/
theorem ContMDiffOn.isSubimmersionAt_of_eventually_rank_eq [CompleteSpace E]
    (hf : ContMDiffOn I J n f s) (hs : IsOpen s) (hx : x ∈ s) (hn : 1 ≤ n) {r : ℕ}
    (hr : ∀ᶠ y in 𝓝 x, Module.rank 𝕜 (mfderiv I J f y).range = r) :
    IsSubimmersionAt I J n f x := by
  have hrx := hr.self_of_nhds
  have : FiniteDimensional 𝕜 (mfderiv I J f x).range :=
    Module.rank_lt_aleph0_iff.1 (hrx ▸ Cardinal.natCast_lt_aleph0)
  exact hf.isSubimmersionAt_of_eventually_rank_le hs hx hn
    (hr.mono fun y hy ↦ (hy.trans hrx.symm).le)

/-- At a point where the derivative has finite rank, a `C^n` map, `1 ≤ n`, between manifolds over
`ℝ` or `ℂ` with boundaryless models, the model of the source being a Banach space, is a
subimmersion exactly when the rank of its derivative is locally constant. -/
theorem ContMDiffOn.isSubimmersionAt_iff_eventually_rank_eq [CompleteSpace E]
    [FiniteDimensional 𝕜 (mfderiv I J f x).range] (hf : ContMDiffOn I J n f s) (hs : IsOpen s)
    (hx : x ∈ s) (hn : 1 ≤ n) :
    IsSubimmersionAt I J n f x ↔ ∀ᶠ y in 𝓝 x,
      Module.rank 𝕜 (mfderiv I J f y).range = Module.rank 𝕜 (mfderiv I J f x).range :=
  ⟨fun h ↦ h.eventually_rank_eq hn, fun h ↦
    hf.isSubimmersionAt_of_eventually_rank_le hs hx hn (h.mono fun _ hy ↦ hy.le)⟩

end ConstantRank
