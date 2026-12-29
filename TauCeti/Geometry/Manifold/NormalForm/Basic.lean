/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import TauCeti.Analysis.Calculus.NormalForm.Abstract
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Geometry.Manifold.IsManifold.Interior.Chart
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Constructions
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Normal-form charts of maps between manifolds

Let `f : M → N` be a map between manifolds modelled on normed spaces `E` and `E'`. *Normal-form
charts* of `f` at `x` are a chart of `M` centred at `x` and a chart of `N` centred at `f x`, both
`C^n` partial diffeomorphisms onto open subsets of `E` and `E'`, in which `f` reads as an abstract
normal form `A` (`TauCeti.AbstractNormalForm`): `ψ ∘ f ∘ φ⁻¹ = A` on the target of the chart `φ`
of `M`, where `ψ` is the chart of `N`. This is the shape in which the normal form theorem of Diez
and Rudolph presents a `C^n` map whose derivative has a generalized inverse.

On boundaryless models, both charts are extensions of charts of the maximal atlases, in which `f`
reads as the normal form. These charts satisfy the chart, source and `MapsTo` hypotheses of
Mathlib's chart-based constructors of immersions and submersions
(`Manifold.IsImmersionAtOfComplement.mk_of_charts`,
`Manifold.IsSubmersionAtOfComplement.mk_of_charts`). Their chart equation asks more: on Banach
spaces it holds, up to a continuous linear equivalence, when the linear part of the normal form is
injective or its cokernel is trivial (`TauCeti.AbstractNormalForm.eqOn_immersionEquiv`,
`TauCeti.AbstractNormalForm.eqOn_submersionEquiv`). A map with normal-form charts at `x` is `C^n`
on the source of the chart of `M`, and for `1 ≤ n` the chain rule relates its derivative there to
the derivative of the normal form. At `x` the latter is the linear part of the normal form, so on
Banach spaces the derivative of the map at `x` has a generalized inverse.

## Main declarations

* `TauCeti.NormalFormAt I J n f x`: normal-form charts of `f` at `x`, and
  `TauCeti.HasNormalFormAt I J n f x`: `f` has normal-form charts at `x`.
* `TauCeti.NormalFormAt.restr`: the same charts with the chart of `M` restricted to an open
  neighbourhood of `x`.
* `TauCeti.NormalFormAt.congr` and `TauCeti.hasNormalFormAt_congr`: maps that agree near `x` have
  normal-form charts at `x` together.
* `TauCeti.NormalFormAt.exists_maximalAtlas_eqOn`: on boundaryless models, the charts are
  extensions of charts of the maximal atlases.
* `TauCeti.NormalFormAt.contMDiffOn`: a map with normal-form charts is `C^n` on the source of the
  chart of `M`.
* `TauCeti.NormalFormAt.isLocalDiffeomorphAt`: a map with normal-form charts at `x` whose linear
  part is invertible is a local diffeomorphism at `x`.
* `TauCeti.NormalFormAt.mfderiv_eq`: the chain rule in normal-form charts, and
  `TauCeti.NormalFormAt.mfderiv_eq_linear_comp`: its form at `x`, with the linear part of the
  normal form.
* `TauCeti.NormalFormAt.rank_range_fderiv_normalForm_eq`: for `C^n` normal-form charts, `1 ≤ n`, the
  derivatives of the normal form and of the map have the same rank on the source of the chart of
  `M`.
* `TauCeti.NormalFormAt.hasGeneralizedInverse_mfderiv`: on Banach spaces, the derivative at `x` of
  a map with `C^n` normal-form charts, `1 ≤ n`, has a generalized inverse.
* `TauCeti.exists_normalFormAt_id` and `TauCeti.exists_normalFormAt_const`: the identity has
  normal-form charts with linear part `1`, and a constant map has normal-form charts with linear
  part `0`; in both the singular part is `0`.

## References

* T. Diez and G. Rudolph, *Normal form of equivariant maps in infinite dimensions*, Ann. Global
  Anal. Geom. (2021), doi:10.1007/s10455-021-09777-2, Definition 3.2 and the paragraph after it.
-/

public section

noncomputable section

open Function Set
open scoped Manifold Topology

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {G : Type*} [TopologicalSpace G]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

variable (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E' G) (n : WithTop ℕ∞) in
/-- *Normal-form charts* of `f : M → N` at `x`: a `C^n` chart `domChart` of `M` with `x` in its
source and `domChart x = 0`, a `C^n` chart `codChart` of `N` with `codChart (f x) = 0`, both
partial diffeomorphisms onto open subsets of the model vector spaces, such that `f` maps the source
of `domChart` into the source of `codChart` and reads as the abstract normal form `normalForm` in
these charts: `codChart ∘ f ∘ domChart⁻¹ = normalForm` on the target of `domChart`, which lies in
the source of `normalForm`.

This is [Diez–Rudolph, Definition 3.2]. -/
structure NormalFormAt (f : M → N) (x : M) where
  /-- The chart of the source manifold, centred at `x`. -/
  domChart : PartialDiffeomorph I 𝓘(𝕜, E) M E n
  /-- The chart of the target manifold, centred at `f x`. -/
  codChart : PartialDiffeomorph J 𝓘(𝕜, E') N E' n
  /-- The base point lies in the source of the chart of `M`. -/
  mem_domChart_source : x ∈ domChart.source
  /-- The chart of `M` sends the base point to `0`. -/
  domChart_self : domChart x = 0
  /-- The chart of `N` sends the image of the base point to `0`. -/
  codChart_self : codChart (f x) = 0
  /-- `f` maps the source of the chart of `M` into the source of the chart of `N`. -/
  mapsTo : MapsTo f domChart.source codChart.source
  /-- The abstract normal form that `f` reads as in the two charts. -/
  normalForm : AbstractNormalForm 𝕜 E E' n
  /-- The target of the chart of `M` lies in the source of the normal form. -/
  target_subset_source : domChart.target ⊆ normalForm.source
  /-- `f` reads as the normal form in the two charts. -/
  eqOn : EqOn (codChart ∘ f ∘ domChart.symm) normalForm domChart.target

attribute [simp] NormalFormAt.domChart_self NormalFormAt.codChart_self

variable (I : ModelWithCorners 𝕜 E H) (J : ModelWithCorners 𝕜 E' G) (n : WithTop ℕ∞) in
/-- `f` has `C^n` normal-form charts at `x` (`TauCeti.NormalFormAt`). -/
def HasNormalFormAt (f : M → N) (x : M) : Prop :=
  Nonempty (NormalFormAt I J n f x)

variable {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' G} {n : WithTop ℕ∞}
  {f g : M → N} {x : M}

/-- `f` has normal-form charts at `x` exactly when there are normal-form charts of `f` at `x`. -/
theorem hasNormalFormAt_iff_nonempty :
    HasNormalFormAt I J n f x ↔ Nonempty (NormalFormAt I J n f x) :=
  Iff.rfl

namespace NormalFormAt

variable (h : NormalFormAt I J n f x)

/-- A map with normal-form charts at `x` has normal-form charts at `x`. -/
theorem hasNormalFormAt (h : NormalFormAt I J n f x) : HasNormalFormAt I J n f x :=
  hasNormalFormAt_iff_nonempty.2 ⟨h⟩

/-- The image of the base point lies in the source of the chart of `N`. -/
theorem mem_codChart_source : f x ∈ h.codChart.source :=
  h.mapsTo h.mem_domChart_source

/-- `0` lies in the target of the chart of `M`. -/
theorem zero_mem_domChart_target : (0 : E) ∈ h.domChart.target :=
  h.domChart_self ▸ h.domChart.map_source h.mem_domChart_source

/-- On the source of the chart of `M`, `f` followed by the chart of `N` is the chart of `M`
followed by the normal form. -/
theorem eqOn_normalForm_comp :
    EqOn (h.codChart ∘ f) (h.normalForm ∘ h.domChart) h.domChart.source := fun y hy ↦ by
  have hy' := h.eqOn (h.domChart.map_source hy)
  rwa [Function.comp_apply, Function.comp_apply, h.domChart.symm_apply_apply hy] at hy'

/-- On the source of the chart of `M`, `f` is the chart of `M`, followed by the normal form and by
the inverse of the chart of `N`. -/
theorem eqOn_codChart_symm_comp :
    EqOn f (h.codChart.symm ∘ h.normalForm ∘ h.domChart) h.domChart.source := fun y hy ↦ by
  have hy' := h.eqOn_normalForm_comp hy
  rw [Function.comp_apply, Function.comp_apply] at hy'
  rw [Function.comp_apply, Function.comp_apply, ← hy', h.codChart.symm_apply_apply (h.mapsTo hy)]

/-- A map with `C^n` normal-form charts at `x` whose linear part is invertible is a `C^n` local
diffeomorphism at `x`: the singular part vanishes, so near `x` the map is the chart of `M`, followed
by the linear part and by the inverse of the chart of `N`. -/
theorem isLocalDiffeomorphAt (hlin : h.normalForm.linear.IsInvertible) :
    IsLocalDiffeomorphAt I J n f x := by
  obtain ⟨e, he⟩ := hlin
  have hA (u : E) : h.normalForm u = e u := by
    rw [AbstractNormalForm.apply_def, h.normalForm.singular_eq_zero_of_ker_eq_bot
      (LinearMap.ker_eq_bot.2 (he ▸ e.injective)), Pi.zero_apply, add_zero, ← he,
      ContinuousLinearEquiv.coe_coe]
  refine isLocalDiffeomorphAt_of_eqOn
    (Φ := (h.domChart.trans e.toPartialDiffeomorph).trans h.codChart.symm) ?_ fun y hy ↦ ?_
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source,
      e.toPartialDiffeomorph_toPartialEquiv]
    refine ⟨⟨h.mem_domChart_source, mem_univ _⟩, ?_⟩
    rw [mem_preimage, PartialDiffeomorph.coe_trans, comp_apply, h.domChart_self,
      e.coe_toPartialDiffeomorph, map_zero, ← h.codChart_self]
    exact h.codChart.map_source h.mem_codChart_source
  · rw [PartialDiffeomorph.trans_source, PartialDiffeomorph.trans_source] at hy
    rw [h.eqOn_codChart_symm_comp hy.1.1, PartialDiffeomorph.coe_trans,
      PartialDiffeomorph.coe_trans, e.coe_toPartialDiffeomorph]
    simp only [comp_apply, hA]

/-- A map with `C^n` normal-form charts is `C^n` on the source of the chart of `M`. -/
theorem contMDiffOn : ContMDiffOn I J n f h.domChart.source := by
  refine ContMDiffOn.congr ?_ h.eqOn_codChart_symm_comp
  refine h.codChart.symm.contMDiffOn.comp ((contMDiffOn_iff_contDiffOn.2
    h.normalForm.contDiffOn).comp h.domChart.contMDiffOn fun y hy ↦
      h.target_subset_source (h.domChart.map_source hy)) fun y hy ↦ ?_
  rw [PartialDiffeomorph.symm_toPartialEquiv, PartialEquiv.symm_source, mem_preimage,
    ← h.eqOn_normalForm_comp hy, Function.comp_apply]
  exact h.codChart.map_source (h.mapsTo hy)

/-- **The chain rule in normal-form charts.** At every point `y` of the source of the chart of `M`,
the derivative of `f`, followed by that of the chart of `N`, is the derivative of the chart of `M`,
followed by that of the normal form. The derivatives of the charts are invertible
(`PartialDiffeomorph.isInvertible_mfderiv`). -/
theorem mfderiv_eq (hn : 1 ≤ n) {y : M} (hy : y ∈ h.domChart.source) :
    mfderiv J 𝓘(𝕜, E') h.codChart (f y) ∘L mfderiv I J f y =
      fderiv 𝕜 h.normalForm (h.domChart y) ∘L mfderiv I 𝓘(𝕜, E) h.domChart y := by
  have hn' : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  have hfy : MDifferentiableAt I J f y :=
    (h.contMDiffOn.contMDiffAt (h.domChart.open_source.mem_nhds hy)).mdifferentiableAt hn'
  have hA : DifferentiableAt 𝕜 h.normalForm (h.domChart y) :=
    (h.normalForm.contDiffOn.contDiffAt (h.normalForm.isOpen_source.mem_nhds
      (h.target_subset_source (h.domChart.map_source hy)))).differentiableAt hn'
  have h₁ : HasMFDerivAt I 𝓘(𝕜, E') (h.codChart ∘ f) y
      (mfderiv J 𝓘(𝕜, E') h.codChart (f y) ∘L mfderiv I J f y) :=
    (h.codChart.mdifferentiableAt hn' (h.mapsTo hy)).hasMFDerivAt.comp y hfy.hasMFDerivAt
  have h₂ : HasMFDerivAt I 𝓘(𝕜, E') (h.normalForm ∘ h.domChart) y
      (fderiv 𝕜 h.normalForm (h.domChart y) ∘L mfderiv I 𝓘(𝕜, E) h.domChart y) :=
    hA.hasFDerivAt.hasMFDerivAt.comp y (h.domChart.mdifferentiableAt hn' hy).hasMFDerivAt
  exact (HasMFDerivAt.mfderiv h₁).symm.trans (HasMFDerivAt.mfderiv (h₂.congr_of_eventuallyEq
    (h.eqOn_normalForm_comp.eventuallyEq_of_mem (h.domChart.open_source.mem_nhds hy))))

/-- For `1 ≤ n`, at every point `y` of the source of the chart of `M`, the derivative of the normal
form at the image of `y` has the rank of the derivative of `f` at `y`, as a cardinal. -/
theorem rank_range_fderiv_normalForm_eq (hn : 1 ≤ n) {y : M} (hy : y ∈ h.domChart.source) :
    Module.rank 𝕜 (fderiv 𝕜 h.normalForm (h.domChart y)).range =
      Module.rank 𝕜 (mfderiv I J f y).range := by
  have hn0 : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  obtain ⟨c, hc⟩ := h.codChart.isInvertible_mfderiv hn0 (h.mapsTo hy)
  have hd := (h.domChart.isInvertible_mfderiv hn0 hy).surjective
  have heq := h.mfderiv_eq hn hy
  rw [← hc] at heq
  exact LinearMap.rank_range_eq_of_comp_eq (mfderiv I J f y).toLinearMap c.toLinearEquiv hd
    congr(ContinuousLinearMap.toLinearMap $heq.symm)

/-- The chain rule in normal-form charts at `x`: the derivative of `f` at `x`, followed by that of
the chart of `N`, is the derivative of the chart of `M`, followed by the linear part of the normal
form. -/
theorem mfderiv_eq_linear_comp (hn : 1 ≤ n) :
    mfderiv J 𝓘(𝕜, E') h.codChart (f x) ∘L mfderiv I J f x =
      h.normalForm.linear ∘L mfderiv I 𝓘(𝕜, E) h.domChart x := by
  rw [h.mfderiv_eq hn h.mem_domChart_source, h.domChart_self,
    h.normalForm.hasFDerivAt_zero.fderiv]

/-- On Banach spaces, the derivative at `x` of a map with `C^n` normal-form charts at `x`,
`1 ≤ n`, has a generalized inverse: up to the invertible derivatives of the charts, it is the
linear part of the normal form. -/
theorem hasGeneralizedInverse_mfderiv [CompleteSpace E] [CompleteSpace E']
    (h : NormalFormAt I J n f x) (hn : 1 ≤ n) : (mfderiv I J f x).HasGeneralizedInverse := by
  have hn' : n ≠ 0 := (zero_lt_one.trans_le hn).ne'
  obtain ⟨c, hc⟩ := h.codChart.isInvertible_mfderiv hn' h.mem_codChart_source
  obtain ⟨d, hd⟩ := h.domChart.isInvertible_mfderiv hn' h.mem_domChart_source
  have heq := h.mfderiv_eq_linear_comp hn
  rw [← hc, ← hd] at heq
  rw [← ContinuousLinearMap.hasGeneralizedInverse_equiv_comp_iff (e := c), heq]
  exact ContinuousLinearMap.hasGeneralizedInverse_comp_equiv_iff.2
    h.normalForm.hasGeneralizedInverse_linear

/-- Normal-form charts of `f` at `x` with the chart of `M` restricted to an open neighbourhood `U`
of `x` by `PartialDiffeomorph.restrOpen`. The chart of `N` and the normal form are unchanged. -/
def restr (U : Set M) (hU : IsOpen U) (hxU : x ∈ U) : NormalFormAt I J n f x where
  domChart := h.domChart.restrOpen U hU
  codChart := h.codChart
  mem_domChart_source := by
    rw [PartialDiffeomorph.restrOpen_source]
    exact ⟨h.mem_domChart_source, hxU⟩
  domChart_self := by rw [PartialDiffeomorph.coe_restrOpen, h.domChart_self]
  codChart_self := h.codChart_self
  mapsTo := h.mapsTo.mono_left <| by
    rw [PartialDiffeomorph.restrOpen_source]
    exact inter_subset_left
  normalForm := h.normalForm
  target_subset_source := by
    rw [PartialDiffeomorph.restrOpen_target]
    exact inter_subset_left.trans h.target_subset_source
  eqOn := by
    rw [PartialDiffeomorph.coe_restrOpen_symm, PartialDiffeomorph.restrOpen_target]
    exact h.eqOn.mono inter_subset_left

/-- The chart of `M` of the restricted normal-form charts is the restricted chart. -/
@[simp]
theorem restr_domChart (U : Set M) (hU : IsOpen U) (hxU : x ∈ U) :
    (h.restr U hU hxU).domChart = h.domChart.restrOpen U hU :=
  (rfl)

/-- Restricting normal-form charts keeps the chart of `N`. -/
@[simp]
theorem restr_codChart (U : Set M) (hU : IsOpen U) (hxU : x ∈ U) :
    (h.restr U hU hxU).codChart = h.codChart :=
  (rfl)

/-- Restricting normal-form charts keeps the normal form. -/
@[simp]
theorem restr_normalForm (U : Set M) (hU : IsOpen U) (hxU : x ∈ U) :
    (h.restr U hU hxU).normalForm = h.normalForm :=
  (rfl)

/-- Normal-form charts at `x` of a map `g` that agrees with `f` near `x`: the normal-form charts
of `f`, with the chart of `M` restricted to the interior of the set where `f` and `g` agree. -/
def congr (hfg : f =ᶠ[𝓝 x] g) : NormalFormAt I J n g x where
  __ := h.restr (interior {y | f y = g y}) isOpen_interior (mem_interior_iff_mem_nhds.2 hfg)
  codChart_self := by rw [← hfg.eq_of_nhds]; exact h.codChart_self
  mapsTo := fun y hy ↦ by
    rw [restr_domChart, PartialDiffeomorph.restrOpen_source] at hy
    rw [restr_codChart, ← interior_subset hy.2]
    exact h.mapsTo hy.1
  eqOn := fun v hv ↦ by
    rw [restr_domChart, PartialDiffeomorph.restrOpen_target] at hv
    have hfg' : f (h.domChart.symm v) = g (h.domChart.symm v) := by
      rw [← PartialDiffeomorph.coe_toPartialEquiv_symm]
      exact interior_subset hv.2
    rw [restr_codChart, restr_normalForm, restr_domChart, Function.comp_apply, Function.comp_apply,
      PartialDiffeomorph.coe_restrOpen_symm, ← hfg']
    exact h.eqOn hv.1

/-- The chart of `M` of the normal-form charts of `g` is the chart of `M` of those of `f`,
restricted to the interior of the set where `f` and `g` agree. -/
@[simp]
theorem congr_domChart (hfg : f =ᶠ[𝓝 x] g) :
    (h.congr hfg).domChart = h.domChart.restrOpen (interior {y | f y = g y}) isOpen_interior :=
  (rfl)

/-- The normal-form charts of `g` have the chart of `N` of those of `f`. -/
@[simp]
theorem congr_codChart (hfg : f =ᶠ[𝓝 x] g) : (h.congr hfg).codChart = h.codChart :=
  (rfl)

/-- The normal-form charts of `g` have the normal form of those of `f`. -/
@[simp]
theorem congr_normalForm (hfg : f =ᶠ[𝓝 x] g) : (h.congr hfg).normalForm = h.normalForm :=
  (rfl)

/-- On boundaryless models, normal-form charts are extensions of charts `φ` and `ψ` of the maximal
atlases, in which `f` reads as the normal form. This supplies the charts and the source and
`MapsTo` hypotheses of Mathlib's chart-based constructors
`Manifold.IsImmersionAtOfComplement.mk_of_charts` and
`Manifold.IsSubmersionAtOfComplement.mk_of_charts`; their chart equation holds only for special
normal forms (`TauCeti.AbstractNormalForm.eqOn_immersionEquiv`,
`TauCeti.AbstractNormalForm.eqOn_submersionEquiv`). -/
theorem exists_maximalAtlas_eqOn [I.Boundaryless] [J.Boundaryless] [IsManifold I n M]
    [IsManifold J n N] :
    ∃ φ ∈ IsManifold.maximalAtlas I n M, ∃ ψ ∈ IsManifold.maximalAtlas J n N,
      φ.extend I = h.domChart.toPartialEquiv ∧ ψ.extend J = h.codChart.toPartialEquiv ∧
      x ∈ φ.source ∧ MapsTo f φ.source ψ.source ∧
      EqOn (ψ.extend J ∘ f ∘ (φ.extend I).symm) h.normalForm (φ.extend I).target := by
  obtain ⟨φ, hφ, hφe⟩ := h.domChart.exists_maximalAtlas_extend_eq
  obtain ⟨ψ, hψ, hψe⟩ := h.codChart.exists_maximalAtlas_extend_eq
  have hφs : φ.source = h.domChart.source := by rw [← φ.extend_source (I := I), hφe]
  have hψs : ψ.source = h.codChart.source := by rw [← ψ.extend_source (I := J), hψe]
  refine ⟨φ, hφ, ψ, hψ, hφe, hψe, hφs ▸ h.mem_domChart_source, hφs ▸ hψs ▸ h.mapsTo, ?_⟩
  rw [hφe, hψe, PartialDiffeomorph.coe_toPartialEquiv_symm]
  exact h.eqOn

end NormalFormAt

/-- Normal-form charts at `x` pass to every map that agrees with `f` near `x`. -/
theorem HasNormalFormAt.congr (h : HasNormalFormAt I J n f x) (hfg : f =ᶠ[𝓝 x] g) :
    HasNormalFormAt I J n g x :=
  ((hasNormalFormAt_iff_nonempty.1 h).some.congr hfg).hasNormalFormAt

/-- Maps that agree near `x` have normal-form charts at `x` together. -/
theorem hasNormalFormAt_congr (hfg : f =ᶠ[𝓝 x] g) :
    HasNormalFormAt I J n f x ↔ HasNormalFormAt I J n g x :=
  ⟨fun h ↦ h.congr hfg, fun h ↦ h.congr hfg.symm⟩

/-- On Banach spaces, the derivative at `x` of a map with `C^n` normal-form charts at `x`,
`1 ≤ n`, has a generalized inverse. -/
theorem HasNormalFormAt.hasGeneralizedInverse_mfderiv [CompleteSpace E] [CompleteSpace E']
    (h : HasNormalFormAt I J n f x) (hn : 1 ≤ n) : (mfderiv I J f x).HasGeneralizedInverse :=
  (hasNormalFormAt_iff_nonempty.1 h).some.hasGeneralizedInverse_mfderiv hn

/-! ### The identity and constant maps -/

variable (I n) in
/-- On a boundaryless model, the identity has normal-form charts at every point, with linear part
`1` and singular part `0`. -/
theorem exists_normalFormAt_id [I.Boundaryless] [IsManifold I n M] (x : M) :
    ∃ h : NormalFormAt I I n id x, h.normalForm.linear = 1 ∧ h.normalForm.singular = 0 := by
  let c := (chartAt H x).centeredPartialDiffeomorph
    (IsManifold.chart_mem_maximalAtlas (I := I) (n := n) x) x
  have hker : (1 : E →L[𝕜] E).ker.IsTopCompl ⊤ := by
    rw [ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, LinearMap.ker_id]
    exact Submodule.isTopCompl_bot_top
  have hrange : (⊥ : Submodule 𝕜 E).IsTopCompl (1 : E →L[𝕜] E).range := by
    rw [ContinuousLinearMap.toLinearMap_one, Module.End.one_eq_id, LinearMap.range_id]
    exact Submodule.isTopCompl_bot_top
  refine ⟨
    { domChart := c
      codChart := c
      mem_domChart_source := ?_
      domChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ x
      codChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ x
      mapsTo := fun _ hy ↦ hy
      normalForm := .ofLinear 1 ⊤ ⊥ hker hrange
      target_subset_source := ?_
      eqOn := fun v hv ↦ ?_ },
    AbstractNormalForm.ofLinear_linear .., AbstractNormalForm.ofLinear_singular ..⟩
  · rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
    exact mem_chart_source H x
  · rw [AbstractNormalForm.ofLinear_source]
    exact subset_univ _
  · rw [Function.comp_apply, Function.comp_apply, id, c.apply_symm_apply hv,
      AbstractNormalForm.ofLinear_apply, one_apply_eq_self]

variable (I J n) in
/-- On boundaryless models, a constant map has normal-form charts at every point, with linear part
`0`, coimage `⊥`, cokernel `⊤` and singular part `0`. -/
theorem exists_normalFormAt_const [I.Boundaryless] [J.Boundaryless] [IsManifold I n M]
    [IsManifold J n N] (x : M) (y : N) :
    ∃ h : NormalFormAt I J n (fun _ ↦ y) x, h.normalForm.linear = 0 ∧
      h.normalForm.coimage = ⊥ ∧ h.normalForm.cokernel = ⊤ ∧ h.normalForm.singular = 0 := by
  let c := (chartAt H x).centeredPartialDiffeomorph
    (IsManifold.chart_mem_maximalAtlas (I := I) (n := n) x) x
  let d := (chartAt G y).centeredPartialDiffeomorph
    (IsManifold.chart_mem_maximalAtlas (I := J) (n := n) y) y
  have hker : (0 : E →L[𝕜] E').ker.IsTopCompl ⊥ := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.ker_zero]
    exact Submodule.isTopCompl_top_bot
  have hrange : (⊤ : Submodule 𝕜 E').IsTopCompl (0 : E →L[𝕜] E').range := by
    rw [ContinuousLinearMap.toLinearMap_zero, LinearMap.range_zero]
    exact Submodule.isTopCompl_top_bot
  refine ⟨
    { domChart := c
      codChart := d
      mem_domChart_source := ?_
      domChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ x
      codChart_self := OpenPartialHomeomorph.centeredPartialDiffeomorph_self _ _ y
      mapsTo := fun _ _ ↦ ?_
      normalForm := .ofLinear 0 ⊥ ⊤ hker hrange
      target_subset_source := ?_
      eqOn := fun v _ ↦ ?_ },
    AbstractNormalForm.ofLinear_linear .., AbstractNormalForm.ofLinear_coimage ..,
    AbstractNormalForm.ofLinear_cokernel .., AbstractNormalForm.ofLinear_singular ..⟩
  · rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
    exact mem_chart_source H x
  · rw [OpenPartialHomeomorph.centeredPartialDiffeomorph_source]
    exact mem_chart_source G y
  · rw [AbstractNormalForm.ofLinear_source]
    exact subset_univ _
  · rw [Function.comp_apply, Function.comp_apply,
      OpenPartialHomeomorph.centeredPartialDiffeomorph_self, AbstractNormalForm.ofLinear_apply,
      zero_apply]

end TauCeti
