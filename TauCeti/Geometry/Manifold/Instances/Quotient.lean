/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.Instances.Quotient
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import TauCeti.Topology.Algebra.GroupAction.FreeLocus
public import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Quotient manifolds of free properly discontinuous actions

Mathlib equips the orbit space of a free, properly discontinuous action on a charted space with
charts pushed forward along the orbit projection (`MulAction.instChartedSpaceQuotient`). This file
proves that for an action by `C^n` maps on a `C^n` manifold these charts form a `C^n` manifold,
and that the orbit projection is a `C^n` local diffeomorphism.

The argument is local and applies to any surjective local homeomorphism `f : M → M'` with the
pushed-forward charts `IsLocalHomeomorph.chartedSpaceOfRightInverse`. The only input is that
`f` has `C^n` local deck transformations: whenever `f z = f w`, some map that is `C^n` at `z`
sends `z` to `w` and commutes with `f` near `z`. Then every composite of a local inverse of `f`
with `f` is locally such a map, so the transition maps of the pushed-forward atlas are `C^n`
maps of `M` read in charts of `M`. For an orbit projection the deck transformations are the
group elements themselves.

A properly discontinuous action that is not free is free on its free locus `TauCeti.freeLocus`,
an open invariant subset. The free locus inherits the charts of the ambient manifold and the
`C^n` action, so the results above make its orbit space a `C^n` manifold by instance search.

## Main results

* `IsLocalHomeomorph.isManifold_chartedSpaceOfRightInverse`,
  `IsLocalHomeomorph.contMDiff_chartedSpaceOfRightInverse`,
  `IsLocalHomeomorph.isLocalDiffeomorph_chartedSpaceOfRightInverse`: the pushed-forward charts
  of a local homeomorphism with `C^n` local deck transformations form a `C^n` manifold, for which
  the map is a `C^n` local diffeomorphism.
* `IsLocalHomeomorph.exists_trans_eq_of_mem_atlas_chartedSpaceOfRightInverse`: every
  pushed-forward chart is a local section of the map followed by a chart of the source.
* `TauCeti.instIsManifoldQuotient`: the orbit space of a free, properly discontinuous action by
  `C^n` maps on a `C^n` manifold is a `C^n` manifold.
* `TauCeti.isLocalDiffeomorph_quotientMk`: the orbit projection is a `C^n` local
  diffeomorphism.
* `TauCeti.instIsManifoldAddQuotient`, `TauCeti.isLocalDiffeomorph_addQuotientMk`: the same for
  additive actions, on Mathlib's additive orbit space `AddAction.orbitRel.Quotient`.
* `TauCeti.mfderiv_quotientMk_smul_apply`: the derivative of the orbit projection is invariant
  under the derivatives of the group elements.
* `TauCeti.exists_trans_eq_of_mem_atlas_quotient`,
  `TauCeti.exists_trans_eq_of_mem_atlas_addQuotient`: every chart of the orbit space is a local
  section of the orbit projection followed by a chart of `M`.
* `TauCeti.exists_symm_eq_quotientMk_of_mem_atlas_quotient`,
  `TauCeti.exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient`: so the inverse of every chart
  of the orbit space is the inverse of a chart of `M` followed by the orbit projection.
* `TauCeti.symm_eq_quotientMk_of_mem_atlas_quotient`,
  `TauCeti.quotientMk_apply_of_mem_atlas_quotient`, `TauCeti.chartAt_quotient_symm_eq_quotientMk`,
  `TauCeti.comp_chartAt_quotient_symm_eventuallyEq`, `TauCeti.eventuallyEq_comp_chartAt_quotient`
  and their additive versions: for an action on the model space itself, the inverse of every chart
  of the orbit space is the orbit projection, so a function on the orbit space read in a chart is
  its pullback.
* `TauCeti.hasMFDerivAt_quotientMk_chartAt_self`, `TauCeti.mfderiv_quotientMk_chartAt_self` and
  their additive versions: for an action on the model vector space, the orbit projection has
  derivative the identity at the coordinate of each point in its chart.
* `TauCeti.freeLocus.instChartedSpace`, `TauCeti.freeLocus.instIsManifold` and
  `TauCeti.freeLocus.instContMDiffConstSMul`: the free locus of a properly discontinuous action
  is an open submanifold on which the group acts by `C^n` maps.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, second edition, Graduate Texts in
  Mathematics 218, Springer, 2013, Chapter 21 (quotients by discrete group actions).
-/

public section

open Set Filter Topology IsManifold
open scoped Manifold ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}

namespace IsLocalHomeomorph

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {M' : Type*} [TopologicalSpace M']
  {f : M → M'} (hf : IsLocalHomeomorph f)

include hf in
/-- If `f` has `C^n` local deck transformations, then a local inverse of `f` composed with `f` is
`C^n` wherever it is defined. -/
private theorem contMDiffAt_localInverseAt_comp
    (hdeck : ∀ z w, f z = f w → ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f)
    {x z : M} (hz : f z ∈ (hf.localInverseAt x).source) :
    ContMDiffAt I I n (hf.localInverseAt x ∘ f) z := by
  obtain ⟨φ, hφ, hφz, hfφ⟩ :=
    hdeck z (hf.localInverseAt x (f z)) (hf.apply_localInverseAt_of_mem hz).symm
  exact hφ.congr_of_eventuallyEq
    (hf.localInverseAt_comp_eventuallyEq hφ.continuousAt (hφz ▸ (hf.localInverseAt x).map_source hz)
      hfφ)

variable {g : M' → M} (hg : Function.RightInverse g f)

/-- The charts that `f` pushes forward from `M` are the local inverses of `f` at the points chosen
by the right inverse `g`, followed by the charts of `M` at those points. -/
theorem atlas_chartedSpaceOfRightInverse :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    atlas H M' = range fun q ↦ (hf.localInverseAt (g q)).trans (chartAt H (g q)) :=
  rfl

/-- Every chart that `f` pushes forward from `M` is a local section of `f` followed by a chart
of `M`. -/
theorem exists_trans_eq_of_mem_atlas_chartedSpaceOfRightInverse :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    ∀ e ∈ atlas H M', ∃ (s : OpenPartialHomeomorph M' M) (z : M),
      s.trans (chartAt H z) = e ∧ ∀ q ∈ s.source, f (s q) = q := by
  rintro _ ⟨q, rfl⟩
  exact ⟨_, _, rfl, fun x hx ↦ hf.apply_localInverseAt_of_mem hx⟩

/-- The charts that a local homeomorphism `f` with `C^n` local deck transformations pushes forward
from a `C^n` manifold form a `C^n` manifold. -/
theorem isManifold_chartedSpaceOfRightInverse [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w → ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsManifold I n M' := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  refine isManifold_of_contDiffOn I n M' ?_
  rintro _ _ ⟨p, rfl⟩ ⟨q, rfl⟩ u hu
  set La := hf.localInverseAt (g p)
  set Lb := hf.localInverseAt (g q)
  set φa := chartAt H (g p)
  set φb := chartAt H (g q)
  have hLa : ⇑La.symm = f := hf.localInverseAt_symm _
  obtain ⟨⟨⟨hva, -⟩, hvLb, hvφb⟩, huI⟩ : ((I.symm u ∈ φa.target ∧ φa.symm (I.symm u) ∈ La.target) ∧
      f (φa.symm (I.symm u)) ∈ Lb.source ∧ Lb (f (φa.symm (I.symm u))) ∈ φb.source) ∧
      u ∈ range I := by
    simpa only [mfld_simps, hLa] using hu
  set z := φa.symm (I.symm u)
  have hz : z ∈ φa.source := φa.map_target hva
  have key := (contMDiffAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas (g p))
    (chart_mem_maximalAtlas (g q)) hz hvφb).1
    (contMDiffAt_localInverseAt_comp hf hdeck hvLb) |>.2
  have hu' : φa.extend I z = u := by
    simp [z, φa.right_inv hva, I.right_inv huI]
  rw [hu'] at key
  refine (key.mono inter_subset_right).congr_of_mem (fun y _ ↦ ?_) hu
  simp only [mfld_simps, hLa]
  -- the two sides agree once the `set` abbreviations `La`, `Lb`, `φa`, `φb` are unfolded
  rfl

/-- A local homeomorphism with `C^n` local deck transformations is `C^n` for the charts it pushes
forward from a `C^n` manifold. -/
theorem contMDiff_chartedSpaceOfRightInverse [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w → ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    ContMDiff I I n f := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  have := hf.isManifold_chartedSpaceOfRightInverse hg hdeck
  intro z
  have hz : f z ∈ (chartAt H (f z)).source := mem_chart_source H (f z)
  obtain ⟨hzL, hzφ⟩ := hz
  have key := (contMDiffAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas z)
    (chart_mem_maximalAtlas (g (f z))) (mem_chart_source H z) hzφ).1
    (contMDiffAt_localInverseAt_comp hf hdeck hzL) |>.2
  exact (contMDiffAt_iff_of_mem_maximalAtlas (chart_mem_maximalAtlas z)
    (chart_mem_maximalAtlas (f z)) (mem_chart_source H z) (mem_chart_source H (f z))).2
    ⟨hf.continuous.continuousAt, key⟩

include hg in
/-- A local inverse of a local homeomorphism with `C^n` local deck transformations is `C^n` on its
source, for the charts the map pushes forward from a `C^n` manifold. -/
private theorem contMDiffOn_localInverseAt [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w → ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f)
    (x : M) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    ContMDiffOn I I n (hf.localInverseAt x) (hf.localInverseAt x).source := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  have := hf.isManifold_chartedSpaceOfRightInverse hg hdeck
  intro y hy
  refine ContMDiffAt.contMDiffWithinAt ?_
  set L := hf.localInverseAt x
  set La := hf.localInverseAt (g y)
  set φa := chartAt H (g y)
  have hyc : y ∈ (chartAt H y).source := mem_chart_source H y
  have hyLa : y ∈ La.source := hyc.1
  -- `La` is the chart at `y` followed by the inverse of the chart `φa` of `M`.
  have hLa : ContMDiffAt I I n La y := by
    have hc := (contMDiffAt_symm_of_mem_maximalAtlas
      (chart_mem_maximalAtlas (I := I) (n := n) (g y)) (φa.map_source hyc.2)).comp y
      (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I := I) (n := n) y) hyc)
    refine hc.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt H y).open_source.mem_nhds hyc] with y' hy'
    exact (φa.left_inv hy'.2).symm
  -- Near `y`, the local inverse `L` factors through `La` as `(L ∘ f) ∘ La`.
  have hLf : ContMDiffAt I I n (L ∘ f) (La y) :=
    contMDiffAt_localInverseAt_comp hf hdeck (by rwa [hf.apply_localInverseAt_of_mem hyLa])
  refine (hLf.comp y hLa).congr_of_eventuallyEq ?_
  filter_upwards [La.open_source.mem_nhds hyLa] with y' hy'
  exact congrArg L (hf.apply_localInverseAt_of_mem hy').symm

/-- A local homeomorphism with `C^n` local deck transformations is a `C^n` local diffeomorphism
for the charts it pushes forward from a `C^n` manifold. -/
theorem isLocalDiffeomorph_chartedSpaceOfRightInverse [IsManifold I n M]
    (hdeck : ∀ z w, f z = f w → ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧ f ∘ φ =ᶠ[𝓝 z] f) :
    letI := hf.chartedSpaceOfRightInverse (H := H) hg
    IsLocalDiffeomorph I I n f := by
  let := hf.chartedSpaceOfRightInverse (H := H) hg
  intro x
  set L := hf.localInverseAt x
  have hLs : ⇑L.symm = f := hf.localInverseAt_symm x
  let Φ : PartialDiffeomorph I I M M' n :=
    { toPartialEquiv := L.symm.toPartialEquiv.copy f hLs L rfl L.target rfl L.source rfl
      open_source := L.open_target
      open_target := L.open_source
      contMDiffOn_toFun := (hf.contMDiff_chartedSpaceOfRightInverse hg hdeck).contMDiffOn
      contMDiffOn_invFun := hf.contMDiffOn_localInverseAt hg hdeck x }
  exact Φ.isLocalDiffeomorphAt I I n hf.self_mem_localInverseAt_target

end IsLocalHomeomorph

namespace TauCeti

variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {G : Type*} [Group G]
  [MulAction G M]

section Quotient

variable [ContMDiffConstSMul I n G M]

/-- Two points in one orbit are related by the action of a group element, a `C^n` deck
transformation of the orbit projection. -/
@[to_additive addQuotientMk_deck]
private theorem quotientMk_deck (z w : M)
    (h : (Quotient.mk (MulAction.orbitRel G M) z) = Quotient.mk (MulAction.orbitRel G M) w) :
    ∃ φ : M → M, ContMDiffAt I I n φ z ∧ φ z = w ∧
      Quotient.mk (MulAction.orbitRel G M) ∘ φ =ᶠ[𝓝 z] Quotient.mk (MulAction.orbitRel G M) := by
  obtain ⟨γ, hγ⟩ := Quotient.exact h.symm
  exact ⟨(γ • ·), (contMDiff_const_smul γ).contMDiffAt, hγ,
    Eventually.of_forall fun x ↦ Quotient.sound ⟨γ, rfl⟩⟩

variable [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M] [T2Space M]
  [LocallyCompactSpace M]

/-- A chart of the orbit space of a free, properly discontinuous action is a local section of the
orbit projection followed by a chart of `M`. -/
@[to_additive exists_trans_eq_of_mem_atlas_addQuotient /-- A chart of the orbit space of a free,
properly discontinuous additive action is a local section of the orbit projection followed by a
chart of `M`. -/]
theorem exists_trans_eq_of_mem_atlas_quotient
    {e : OpenPartialHomeomorph (MulAction.orbitRel.Quotient G M) H}
    (he : e ∈ atlas H (MulAction.orbitRel.Quotient G M)) :
    ∃ (s : OpenPartialHomeomorph (MulAction.orbitRel.Quotient G M) M) (z : M),
      s.trans (chartAt H z) = e ∧ ∀ x ∈ s.source, Quotient.mk _ (s x) = x :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)).isCoveringMap
    |>.isLocalHomeomorph |>.exists_trans_eq_of_mem_atlas_chartedSpaceOfRightInverse
      Quotient.mk_surjective.hasRightInverse.choose_spec e he

/-- The inverse of a chart of the orbit space of a free, properly discontinuous action is the
inverse of a chart of `M` followed by the orbit projection. -/
@[to_additive exists_symm_eq_addQuotientMk_of_mem_atlas_addQuotient /-- The inverse of a chart of
the orbit space of a free, properly discontinuous additive action is the inverse of a chart of `M`
followed by the orbit projection. -/]
theorem exists_symm_eq_quotientMk_of_mem_atlas_quotient
    {e : OpenPartialHomeomorph (MulAction.orbitRel.Quotient G M) H}
    (he : e ∈ atlas H (MulAction.orbitRel.Quotient G M)) :
    ∃ z : M, ∀ w ∈ e.target, w ∈ (chartAt H z).target ∧
      e.symm w = Quotient.mk _ ((chartAt H z).symm w) := by
  obtain ⟨s, z, rfl, hs⟩ := exists_trans_eq_of_mem_atlas_quotient he
  refine ⟨z, fun w hw ↦ ?_⟩
  rw [OpenPartialHomeomorph.trans_target] at hw
  refine ⟨hw.1, ?_⟩
  -- The local section `s` is inverse to the orbit projection on its source.
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans,
    Function.comp_apply, ← hs _ (s.map_target hw.2), s.right_inv hw.2]

/-- The orbit space of a free, properly discontinuous action by `C^n` maps on a `C^n` manifold is a
`C^n` manifold, for the charts pushed forward along the orbit projection. -/
@[to_additive instIsManifoldAddQuotient /-- The orbit space of a free, properly discontinuous
additive action by `C^n` maps on a `C^n` manifold is a `C^n` manifold, for the charts pushed
forward along the orbit projection. -/]
instance instIsManifoldQuotient [IsManifold I n M] :
    IsManifold I n (MulAction.orbitRel.Quotient G M) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)).isCoveringMap
    |>.isLocalHomeomorph |>.isManifold_chartedSpaceOfRightInverse
      Quotient.mk_surjective.hasRightInverse.choose_spec (quotientMk_deck (G := G) (M := M))

/-- The orbit projection of a free, properly discontinuous action by `C^n` maps on a `C^n` manifold
is a `C^n` local diffeomorphism. -/
@[to_additive isLocalDiffeomorph_addQuotientMk /-- The orbit projection of a free, properly
discontinuous additive action by `C^n` maps on a `C^n` manifold is a `C^n` local
diffeomorphism. -/]
theorem isLocalDiffeomorph_quotientMk [IsManifold I n M] :
    IsLocalDiffeomorph I I n (Quotient.mk (MulAction.orbitRel G M)) :=
  (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul (G := G) (E := M)).isCoveringMap
    |>.isLocalHomeomorph |>.isLocalDiffeomorph_chartedSpaceOfRightInverse
      Quotient.mk_surjective.hasRightInverse.choose_spec (quotientMk_deck (G := G) (M := M))

end Quotient

variable [ContMDiffConstSMul I n G M] [ChartedSpace H (MulAction.orbitRel.Quotient G M)] in
/-- The derivative of the orbit projection at `g • x`, applied to the derivative of `g • ·` at
`x`, is the derivative of the orbit projection at `x`: the orbit projection is invariant. -/
@[to_additive mfderiv_addQuotientMk_vadd_apply /-- The derivative of the additive orbit projection
at `g +ᵥ x`, applied to the derivative of `g +ᵥ ·` at `x`, is the derivative of the orbit
projection at `x`: the orbit projection is invariant. -/]
theorem mfderiv_quotientMk_smul_apply (hn : n ≠ 0) {g : G} {x : M}
    (hq : MDifferentiableAt I I (Quotient.mk (MulAction.orbitRel G M)) (g • x))
    (v : TangentSpace I x) :
    mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) (g • x)
        (mfderiv I I (g • · : M → M) x v) =
      mfderiv I I (Quotient.mk (MulAction.orbitRel G M)) x v := by
  have hinv : Quotient.mk (MulAction.orbitRel G M) ∘ (g • · : M → M) =
      Quotient.mk (MulAction.orbitRel G M) :=
    funext fun y ↦ Quotient.sound ⟨g, rfl⟩
  rw [← ContinuousLinearMap.comp_apply, ← mfderiv_comp x hq
    ((contMDiff_const_smul (I := I) (n := n) g).mdifferentiable hn x), hinv]
  -- The two sides differ only in how the tangent space at the orbit of `x` is written.
  rfl

section QuotientSelf

/-! ### Orbit spaces of actions on the model space

When the action is on the model space `H` itself, with its identity chart, the inverse of every
chart of the orbit space is the orbit projection on the chart target. So a function on the orbit
space, read in a chart, is its pullback to `H`. -/

variable [MulAction G H] [ProperlyDiscontinuousSMul G H]
  [ContinuousConstSMul G H] [IsCancelSMul G H] [T2Space H] [LocallyCompactSpace H]

/-- The inverse of a chart of the orbit space of an action on the model space is the orbit
projection on the chart target. -/
@[to_additive symm_eq_addQuotientMk_of_mem_atlas_addQuotient /-- The inverse of a chart of the
orbit space of an additive action on the model space is the orbit projection on the chart
target. -/]
theorem symm_eq_quotientMk_of_mem_atlas_quotient
    {e : OpenPartialHomeomorph (MulAction.orbitRel.Quotient G H) H}
    (he : e ∈ atlas H (MulAction.orbitRel.Quotient G H)) {w : H} (hw : w ∈ e.target) :
    e.symm w = Quotient.mk (MulAction.orbitRel G H) w := by
  obtain ⟨z, hz⟩ := exists_symm_eq_quotientMk_of_mem_atlas_quotient he
  simpa [chartAt_self_eq] using (hz w hw).2

/-- A chart of the orbit space of an action on the model space sends each point of its source to
a representative of that point. -/
@[to_additive addQuotientMk_apply_of_mem_atlas_addQuotient /-- A chart of the orbit space of an
additive action on the model space sends each point of its source to a representative of that
point. -/]
theorem quotientMk_apply_of_mem_atlas_quotient
    {e : OpenPartialHomeomorph (MulAction.orbitRel.Quotient G H) H}
    (he : e ∈ atlas H (MulAction.orbitRel.Quotient G H)) {x : MulAction.orbitRel.Quotient G H}
    (hx : x ∈ e.source) : Quotient.mk (MulAction.orbitRel G H) (e x) = x := by
  rw [← symm_eq_quotientMk_of_mem_atlas_quotient he (e.map_source hx), e.left_inv hx]

/-- The inverse of the chart at `x` of the orbit space of an action on the model space is the
orbit projection on the chart target. -/
@[to_additive chartAt_addQuotient_symm_eq_addQuotientMk /-- The inverse of the chart at `x` of
the orbit space of an additive action on the model space is the orbit projection on the chart
target. -/]
theorem chartAt_quotient_symm_eq_quotientMk (x : MulAction.orbitRel.Quotient G H) {w : H}
    (hw : w ∈ (chartAt H x).target) :
    (chartAt H x).symm w = Quotient.mk (MulAction.orbitRel G H) w :=
  symm_eq_quotientMk_of_mem_atlas_quotient (chart_mem_atlas H x) hw

/-- The coordinate of `x` in its chart is a representative of `x`. -/
@[to_additive (attr := simp) addQuotientMk_chartAt_self /-- The coordinate of `x` in its chart is
a representative of `x`. -/]
theorem quotientMk_chartAt_self (x : MulAction.orbitRel.Quotient G H) :
    Quotient.mk (MulAction.orbitRel G H) (chartAt H x x) = x :=
  quotientMk_apply_of_mem_atlas_quotient (chart_mem_atlas H x) (mem_chart_source H x)

/-- Read in the chart at `x`, a function on the orbit space is its pullback to `H`. -/
@[to_additive comp_chartAt_addQuotient_symm_eventuallyEq /-- Read in the chart at `x`, a function
on the orbit space is its pullback to `H`. -/]
theorem comp_chartAt_quotient_symm_eventuallyEq {F : Type*}
    (f : MulAction.orbitRel.Quotient G H → F) (x : MulAction.orbitRel.Quotient G H) :
    f ∘ (chartAt H x).symm =ᶠ[𝓝 (chartAt H x x)] f ∘ Quotient.mk (MulAction.orbitRel G H) := by
  filter_upwards [(chartAt H x).open_target.mem_nhds
    ((chartAt H x).map_source (mem_chart_source H x))] with w hw
  simp [chartAt_quotient_symm_eq_quotientMk x hw]

/-- Near `x`, a function on the orbit space is its pullback to `H` composed with the chart at
`x`. -/
@[to_additive eventuallyEq_comp_chartAt_addQuotient /-- Near `x`, a function on the orbit space is
its pullback to `H` composed with the chart at `x`. -/]
theorem eventuallyEq_comp_chartAt_quotient {F : Type*}
    (f : MulAction.orbitRel.Quotient G H → F) (x : MulAction.orbitRel.Quotient G H) :
    f =ᶠ[𝓝 x] (f ∘ Quotient.mk (MulAction.orbitRel G H)) ∘ chartAt H x := by
  filter_upwards [(chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hy
  simp [quotientMk_apply_of_mem_atlas_quotient (chart_mem_atlas H x) hy]

end QuotientSelf

section QuotientModel

/-! ### Orbit spaces of actions on a vector space

For an action on the model vector space `E` itself, the orbit projection is the inverse of a chart
near the coordinate of each point, so its derivative there is the identity. -/

variable [MulAction G E] [ProperlyDiscontinuousSMul G E] [ContinuousConstSMul G E]
  [IsCancelSMul G E] [LocallyCompactSpace E]

/-- At the coordinate of `x` in its chart, the orbit projection of an action on the model vector
space has derivative the identity. -/
@[to_additive hasMFDerivAt_addQuotientMk_chartAt_self /-- At the coordinate of `x` in its chart,
the orbit projection of an additive action on the model vector space has derivative the
identity. -/]
theorem hasMFDerivAt_quotientMk_chartAt_self (x : MulAction.orbitRel.Quotient G E) :
    HasMFDerivAt 𝓘(𝕜, E) 𝓘(𝕜, E) (Quotient.mk (MulAction.orbitRel G E)) (chartAt E x x)
      (ContinuousLinearMap.id 𝕜 E) := by
  refine ⟨continuous_quotient_mk'.continuousAt, ?_⟩
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, modelWithCornersSelf_coe, range_id, hasFDerivWithinAt_univ,
    quotientMk_chartAt_self]
  refine (hasFDerivAt_id _).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_target.mem_nhds
    ((chartAt E x).map_source (mem_chart_source E x))] with w hw
  simp [extChartAt, ← chartAt_quotient_symm_eq_quotientMk x hw, (chartAt E x).right_inv hw]

/-- At the coordinate of `x` in its chart, the derivative of the orbit projection of an action on
the model vector space is the identity. -/
@[to_additive (attr := simp) mfderiv_addQuotientMk_chartAt_self /-- At the coordinate of `x` in
its chart, the derivative of the orbit projection of an additive action on the model vector space
is the identity. -/]
theorem mfderiv_quotientMk_chartAt_self (x : MulAction.orbitRel.Quotient G E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (Quotient.mk (MulAction.orbitRel G E)) (chartAt E x x) =
      ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_quotientMk_chartAt_self x).mfderiv

end QuotientModel

/-! ### The free locus -/

namespace freeLocus

variable [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [T2Space M]
  [LocallyCompactSpace M]

/-- The free locus of a properly discontinuous action is open, so it inherits the charts of the
ambient charted space. -/
noncomputable instance instChartedSpace : ChartedSpace H (freeLocus G M) :=
  inferInstanceAs (ChartedSpace H (⟨_, isOpen_freeLocus G M⟩ : TopologicalSpace.Opens M))

/-- The free locus of a properly discontinuous action on a `C^n` manifold is a `C^n` manifold. -/
instance instIsManifold [IsManifold I n M] : IsManifold I n (freeLocus G M) :=
  inferInstanceAs (IsManifold I n (⟨_, isOpen_freeLocus G M⟩ : TopologicalSpace.Opens M))

/-- An action by `C^n` maps restricts to an action by `C^n` maps on the free locus. -/
instance instContMDiffConstSMul [ContMDiffConstSMul I n G M] :
    ContMDiffConstSMul I n G (freeLocus G M) where
  contMDiff_const_smul γ := by
    let U : TopologicalSpace.Opens M := ⟨_, isOpen_freeLocus G M⟩
    have h : ContMDiff I I n
        (Subtype.val ∘ fun x : U ↦ (⟨γ • (x : M), (freeLocus G M).smul_mem γ x.property⟩ : U)) :=
      (contMDiff_const_smul γ).comp contMDiff_subtypeVal
    exact fun x ↦ (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff _ _ _).1 (h x)

end freeLocus

end TauCeti
