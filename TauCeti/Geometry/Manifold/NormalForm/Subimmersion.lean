/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.Submersion
public import TauCeti.Geometry.Manifold.NormalForm.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Analysis.Calculus.NormalForm.ConstantRank
import TauCeti.Analysis.Normed.Module.ContinuousInverse
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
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
* `TauCeti.IsSubimmersionAt`: `f` is a `C^n` subimmersion at `x`.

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
def SubimmersionAtProp (f : M → N) (φ : OpenPartialHomeomorph M H)
    (ψ : OpenPartialHomeomorph N G) : Prop :=
  ∃ T : E →L[𝕜] E', T.HasGeneralizedInverse ∧
    EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target

/-- The defining property of `TauCeti.SubimmersionAtProp`. -/
theorem subimmersionAtProp_iff {f : M → N} {φ : OpenPartialHomeomorph M H}
    {ψ : OpenPartialHomeomorph N G} :
    SubimmersionAtProp I J M N f φ ψ ↔ ∃ T : E →L[𝕜] E', T.HasGeneralizedInverse ∧
      EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target :=
  Iff.rfl

/-- Being a subimmersion is a local property. -/
theorem isLocalSourceTargetProperty_subimmersionAtProp :
    IsLocalSourceTargetProperty (SubimmersionAtProp I J M N) where
  mono_source _ := fun ⟨T, hT, hf⟩ ↦ ⟨T, hT, hf.mono (by simp; grind)⟩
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
def IsSubimmersionAt (n : WithTop ℕ∞) (f : M → N) (x : M) : Prop :=
  LiftSourceTargetPropertyAt I J n f x (SubimmersionAtProp I J M N)

variable {n : WithTop ℕ∞} {f g : M → N} {x : M}

/-- Being a subimmersion at `x` is the lift of `TauCeti.SubimmersionAtProp` to charts of the maximal
atlases, so that the API of `Manifold.LiftSourceTargetPropertyAt` applies. -/
theorem isSubimmersionAt_iff_liftSourceTargetPropertyAt :
    IsSubimmersionAt I J n f x ↔
      LiftSourceTargetPropertyAt I J n f x (SubimmersionAtProp I J M N) :=
  Iff.rfl

namespace IsSubimmersionAt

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

/-- A map that agrees near `x` with a subimmersion at `x` is a subimmersion at `x`. -/
theorem congr_of_eventuallyEq (hf : IsSubimmersionAt I J n f x) (hfg : f =ᶠ[𝓝 x] g) :
    IsSubimmersionAt I J n g x :=
  LiftSourceTargetPropertyAt.congr_of_eventuallyEq isLocalSourceTargetProperty_subimmersionAtProp
    hf hfg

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
  ⟨h.domChart, h.codChart, h.mem_domChart_source, h.mem_codChart_source,
    h.domChart_mem_maximalAtlas, h.codChart_mem_maximalAtlas, h.source_subset_preimage_source,
    h.equiv ∘L .inl 𝕜 E F,
    (h.equiv.hasLeftInverse.comp .inl).hasGeneralizedInverse,
    h.writtenInCharts.trans fun v _ ↦ by simp⟩

/-- **Immersions are subimmersions.** -/
theorem _root_.Manifold.IsImmersionAt.isSubimmersionAt (h : IsImmersionAt I J n f x) :
    IsSubimmersionAt I J n f x :=
  h.isImmersionAtOfComplement_complement.isSubimmersionAt

/-- A submersion with a given complement is a subimmersion. -/
theorem _root_.Manifold.IsSubmersionAtOfComplement.isSubimmersionAt {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (h : IsSubmersionAtOfComplement F I J n f x) :
    IsSubimmersionAt I J n f x :=
  ⟨h.domChart, h.codChart, h.mem_domChart_source, h.mem_codChart_source,
    h.domChart_mem_maximalAtlas, h.codChart_mem_maximalAtlas, h.source_subset_preimage_source,
    .fst 𝕜 E' F ∘L h.equiv,
    (ContinuousLinearMap.HasRightInverse.fst.comp h.equiv.hasRightInverse).hasGeneralizedInverse,
    h.writtenInCharts.trans fun v _ ↦ by simp⟩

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

section Derivative

variable {T : E →L[𝕜] E'} {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N G}

/-- A map that reads as a continuous linear map in charts of the maximal atlases is `C^n` on the
source of the chart of the source manifold. -/
private theorem contMDiffOn_of_eqOn (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    (hψ : ψ ∈ IsManifold.maximalAtlas J n N) (hmaps : MapsTo f φ.source ψ.source)
    (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target) :
    ContMDiffOn I J n f φ.source := by
  rw [← φ.contMDiffOn_writtenInExtend_iff hφ hψ le_rfl hmaps, ← φ.extend_target_eq_image_source]
  exact T.contMDiff.contMDiffOn.congr h

/-- Up to the invertible derivatives of the charts, the derivative of a map that reads as the
continuous linear map `T` in charts of the maximal atlases is `T`. -/
private theorem exists_equiv_comp_mfderiv_eq (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    (hψ : ψ ∈ IsManifold.maximalAtlas J n N) (hmaps : MapsTo f φ.source ψ.source)
    (h : EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) T (φ.extend I).target) (hn : 1 ≤ n) {y : M}
    (hy : y ∈ φ.source) :
    ∃ (c : TangentSpace J (f y) ≃L[𝕜] E') (d : TangentSpace I y ≃L[𝕜] E),
      c.toContinuousLinearMap ∘L mfderiv I J f y = T ∘L d.toContinuousLinearMap := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hφ' := IsManifold.maximalAtlas_subset_of_le hn hφ
  have hψ' := IsManifold.maximalAtlas_subset_of_le hn hψ
  obtain ⟨c, hc⟩ := isInvertible_mfderiv_extend hψ' (hmaps hy)
  obtain ⟨d, hd⟩ := isInvertible_mfderiv_extend hφ' hy
  have hf : MDifferentiableAt I J f y := ((contMDiffOn_of_eqOn hφ hψ hmaps h).contMDiffAt
    (φ.open_source.mem_nhds hy)).mdifferentiableAt hn0
  have heq : ψ.extend J ∘ f =ᶠ[𝓝 y] T ∘ φ.extend I := by
    filter_upwards [φ.open_source.mem_nhds hy] with z hz
    have hz' : z ∈ (φ.extend I).source := by rwa [φ.extend_source]
    simpa only [Function.comp_apply, (φ.extend I).left_inv hz'] using
      h ((φ.extend I).map_source hz')
  have hcomp := hasMFDerivAt_unique ((ψ.mdifferentiableAt_extend hψ' (hmaps hy)).hasMFDerivAt.comp y
    hf.hasMFDerivAt) ((T.hasMFDerivAt.comp y
      (φ.mdifferentiableAt_extend hφ' hy).hasMFDerivAt).congr_of_eventuallyEq_abuse heq)
  rw [← hc, ← hd] at hcomp
  exact ⟨c, d, hcomp⟩

end Derivative

namespace IsSubimmersionAt

/-- A `C^n` subimmersion at `x` is `C^n` at `x`. -/
theorem contMDiffAt (h : IsSubimmersionAt I J n f x) : ContMDiffAt I J n f x := by
  obtain ⟨φ, ψ, hx, -, hφ, hψ, hmaps, T, -, hT⟩ := h
  exact (contMDiffOn_of_eqOn hφ hψ hmaps hT).contMDiffAt (φ.open_source.mem_nhds hx)

/-- **The derivative of a subimmersion has a generalized inverse**, if the order of the
subimmersion is positive. -/
theorem hasGeneralizedInverse_mfderiv (h : IsSubimmersionAt I J n f x) (hn : 1 ≤ n) :
    (mfderiv I J f x).HasGeneralizedInverse := by
  obtain ⟨φ, ψ, hx, -, hφ, hψ, hmaps, T, hT, heq⟩ := h
  obtain ⟨c, d, hcd⟩ := exists_equiv_comp_mfderiv_eq hφ hψ hmaps heq hn hx
  rw [← ContinuousLinearMap.hasGeneralizedInverse_equiv_comp_iff (e := c), hcd]
  exact ContinuousLinearMap.hasGeneralizedInverse_comp_equiv_iff.2 hT

/-- **The rank of the derivative of a subimmersion is locally constant**, as a cardinal, if the
order of the subimmersion is positive. -/
theorem eventually_rank_eq (h : IsSubimmersionAt I J n f x) (hn : 1 ≤ n) :
    ∀ᶠ y in 𝓝 x,
      Module.rank 𝕜 (mfderiv I J f y).range = Module.rank 𝕜 (mfderiv I J f x).range := by
  obtain ⟨φ, ψ, hx, -, hφ, hψ, hmaps, T, -, heq⟩ := h
  have hrank : ∀ y ∈ φ.source, Module.rank 𝕜 (mfderiv I J f y).range = Module.rank 𝕜 T.range := by
    intro y hy
    obtain ⟨c, d, hcd⟩ := exists_equiv_comp_mfderiv_eq hφ hψ hmaps heq hn hy
    have hrange := LinearMap.map_range_eq_range_of_comp_eq (mfderiv I J f y).toLinearMap
      (e₂ := c.toLinearEquiv.toLinearMap) d.surjective
      congr(ContinuousLinearMap.toLinearMap $hcd.symm)
    exact (LinearEquiv.rank_map_eq c.toLinearEquiv _).symm.trans
      (congrArg (fun p : Submodule 𝕜 E' ↦ Module.rank 𝕜 p) hrange)
  filter_upwards [φ.open_source.mem_nhds hx] with y hy
  rw [hrank y hy, hrank x hx]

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
  refine ⟨φ.restr U, ψ, ?_, hmaps hx, restr_mem_maximalAtlas _ hφ hU, hψ, ?_,
    h.normalForm.linear, hT, fun v hv ↦ ?_⟩
  · rw [φ.restr_source' U hU]
    exact ⟨hx, hxU⟩
  · rw [φ.restr_source' U hU]
    exact fun y hy ↦ hmaps hy.1
  · have hvt : v ∈ (φ.extend I).target :=
      (show ((φ.restr U).extend I).target ⊆ (φ.extend I).target by simp; grind) hv
    have hvU : (φ.extend I).symm v ∈ φ.source ∩ U := by
      have := ((φ.restr U).extend I).map_target hv
      rwa [(φ.restr U).extend_source, φ.restr_source' U hU] at this
    have hsv : h.normalForm.singular v = 0 := by
      have := interior_subset hvU.2.2
      rwa [(φ.extend I).right_inv hvt] at this
    have := heq hvt
    rwa [h.normalForm.apply_def, hsv, add_zero] at this

/-- At every point `y` of the source of the chart of `M`, the derivative of the normal form at the
image of `y` has the rank of the derivative of `f` at `y`, as a cardinal. -/
theorem NormalFormAt.rank_range_fderiv_normalForm_eq (h : NormalFormAt I J n f x) (hn : 1 ≤ n)
    {y : M} (hy : y ∈ h.domChart.source) :
    Module.rank 𝕜 (fderiv 𝕜 h.normalForm (h.domChart y)).range =
      Module.rank 𝕜 (mfderiv I J f y).range := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  obtain ⟨c, hc⟩ := h.codChart.isInvertible_mfderiv hn0 (h.mapsTo hy)
  have hd := (h.domChart.isInvertible_mfderiv hn0 hy).surjective
  have heq := h.mfderiv_eq hn hy
  rw [← hc] at heq
  have hrange := LinearMap.map_range_eq_range_of_comp_eq (mfderiv I J f y).toLinearMap
    (e₂ := c.toLinearEquiv.toLinearMap) hd congr(ContinuousLinearMap.toLinearMap $heq.symm)
  exact (congrArg (fun p : Submodule 𝕜 E' ↦ Module.rank 𝕜 p) hrange.symm).trans
    (LinearEquiv.rank_map_eq c.toLinearEquiv _)

/-- On boundaryless models, a subimmersion at `x` has normal-form charts at `x` with singular part
`0`. -/
theorem IsSubimmersionAt.exists_normalFormAt [I.Boundaryless] [J.Boundaryless]
    (h : IsSubimmersionAt I J n f x) :
    ∃ A : NormalFormAt I J n f x, A.normalForm.singular = 0 := by
  obtain ⟨φ, ψ, hx, -, hφ, hψ, hmaps, T, hT, heq⟩ := h
  obtain ⟨C, hC⟩ := hT.closedComplemented_ker.exists_isTopCompl
  obtain ⟨Q, hQ⟩ := hT.closedComplemented_range.exists_isTopCompl
  -- In the centred charts, `f` still reads as `T`, since `T` is linear.
  have hread (v : E) (hv : v ∈ (φ.extend I).target) :
      ψ.extend J (f ((φ.extend I).symm v)) = T v := heq hv
  have hfx' : ψ.extend J (f x) = T (φ.extend I x) := by
    have hx' : x ∈ (φ.extend I).source := by rwa [φ.extend_source]
    simpa only [(φ.extend I).left_inv hx'] using hread _ ((φ.extend I).map_source hx')
  refine ⟨
    { domChart := φ.centeredPartialDiffeomorph hφ x
      codChart := ψ.centeredPartialDiffeomorph hψ (f x)
      mem_domChart_source := by rwa [OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
      domChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ x
      codChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ (f x)
      mapsTo := by
        rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_source,
          OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
        exact hmaps
      normalForm := .ofLinear T C Q hC hQ.symm
      target_subset_source := by
        rw [AbstractNormalForm.ofLinear_source]
        exact subset_univ _
      eqOn := fun v hv ↦ ?_ }, AbstractNormalForm.ofLinear_singular ..⟩
  rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_target, mem_preimage] at hv
  have hv' : v + φ.extend I x ∈ (φ.extend I).target := by
    rw [φ.extend_target, I.range_eq_univ, inter_univ]
    exact hv
  rw [Function.comp_apply, Function.comp_apply, AbstractNormalForm.ofLinear_apply,
    ← PartialDiffeomorph.coe_toPartialEquiv_symm,
    OpenPartialHomeomorph.centeredPartialDiffeomorph_symm_apply,
    OpenPartialHomeomorph.centeredPartialDiffeomorph_apply, hfx', sub_eq_iff_eq_add, ← map_add,
    ← hread _ hv', φ.extend_coe_symm, Function.comp_apply]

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

/-- **The constant rank theorem on Banach manifolds** [DR, Proposition 3.3(3)]. Let `f` be `C^n`,
`1 ≤ n`, on an open set `s ∋ x`, between manifolds over `ℝ` or `ℂ` with boundaryless models, the
model of `M` being a Banach space. If the derivative of `f` has the same finite rank `r` at all
points near `x`, then `f` is a subimmersion at `x`. -/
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
