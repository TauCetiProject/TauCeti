/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Manifold derivatives and regularity read in charts

A map `f : M → M'` with manifold derivative `f'` at `x'` becomes, in the extended charts centred at
any `x` and `y` whose sources contain `x'` and `f x'`, a map between model vector spaces. Its
Fréchet derivative within `range I` is `f'` conjugated by the derivatives of the two charts.
Mathlib's `mdifferentiableAt_iff_of_mem_source` records differentiability in such charts, but not
the value of the derivative. Change-of-variables arguments on a manifold need that value, because
they integrate the absolute Jacobian determinant of `f` read in fixed charts.

The preferred-chart identifications used here are in
`TauCeti.Geometry.Manifold.MFDeriv.Chart.Preferred`.

## Main results

* **Arbitrary charts on `C¹` and `C^n` manifolds**:
  - `TauCeti.hasFDerivWithinAt_extChartAt_coordChange`,
    `TauCeti.mfderivWithin_extChartAt_symm_of_subset`, and
    `TauCeti.tangentCoordChange_tangentCoordChange`: derivatives of coordinate changes, inverse
    charts on subsets, and inverse tangent coordinate changes.
  - `TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt`,
    `TauCeti.fderiv_comp_extChartAt_symm_injective`,
    `TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    `TauCeti.mvfderiv_eq_iff_fderiv_comp_extChartAt_symm_eq`,
    and `TauCeti.eventually_mfderiv_eq_zero_iff_extChartAt_symm`: compare differentials, zeros,
    injectivity, and critical points across arbitrary charts for maps into a normed space.
  - `TauCeti.fderivWithin_comp_extChartAt_symm`,
    `TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source`,
    `ContMDiffOn.exists_forall_norm_mvfderiv_le_mul_norm`,
    `ContMDiffOn.exists_isCompact_eventually_norm_mvfderiv_le_mul_norm`,
    `HasMFDerivAt.hasFDerivAt_extChartAt_comp`, `ContinuousAt.fderiv_extChartAt_comp_apply`,
    `ContinuousAt.symmL_fderiv_extChartAt_comp_apply`, and
    `ContinuousAt.eventually_trivializationAt_symm_fderiv_extChartAt_comp_eq_mfderiv`:
    chart-coordinate derivatives, variations of families of maps in tangent coordinates, and
    compact-set bounds for maps out of or into a manifold.
  - `TauCeti.tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp`: convergence of
    `mfderiv` in the tangent bundle, at fixed or moving points, follows from convergence of the
    coordinate derivatives in one chart.
  - `HasMFDerivAt.hasFDerivWithinAt_of_mem_source`,
    `ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm`,
    `MDifferentiableAt.fderivWithin_extChartAt_target_apply`,
    `ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff`, and
    `MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero`: coordinate
    derivatives within `range I` and zero-differential transfer for maps between `C¹` manifolds.
  - `ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm`,
    `ContMDiffOn.contDiffOn_extChartAt_comp`, `ContMDiff.contDiffOn_extChartAt_comp`,
    `TauCeti.contDiffAt_ext_coord_change`, `TauCeti.contDiffAt_ext_coord_change_extChartAt`, and
    `TauCeti.isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt`: `C^n` regularity of maps,
    coordinate changes, and open coordinate domains on `C^n` manifolds.
* **Self-model, composite, and `M × 𝕜` charts**:
  - `ContMDiffAt.contDiffAt_comp_chartAt_symm`, `MDifferentiableAt.differentiableAt_chartAt_comp`,
    `ContinuousAt.fderiv_chartAt_comp`, `TauCeti.mfderiv_chartAt_symm_self`,
    `TauCeti.fderiv_comp_chartAt_symm`, `TauCeti.mdifferentiableAt_of_differentiableAt_comp_symm`,
    `TauCeti.ker_mvfderiv_eq_ker_fderiv_comp_chartAt_symm`,
    `TauCeti.eventually_differentiableAt_chart_comp_of_eventually_mdifferentiableAt`, and
    `TauCeti.eventually_mdifferentiableAt_chart_symm_comp_of_eventually_differentiableAt`:
    regularity, derivatives, kernels, and product-chart differentiability for manifolds modelled on
    their model space.
  - `TauCeti.writtenInExtChartAt_chartAt_comp_eventuallyEq`, `TauCeti.hasMFDerivAt_chartAt_comp`,
    and `TauCeti.contMDiffAt_chartAt_comp`: preferred charts of a composite charted space read as
    the identity near their centre within `range I`.
  - `TauCeti.fderiv_comp_extChartAt_symm_apply_zero_one`,
    `TauCeti.deriv_prodMk_eventuallyEq_fderiv`, `ContMDiff.contMDiff_deriv_prodMk`, and
    `ContMDiff.continuous_deriv_prodMk`: derivatives along the scalar factor of `M × 𝕜` in
    coordinates and their `C^n` / continuity regularity.
* **Strict differentiability over `ℝ` or `ℂ`**: `ContMDiffAt.hasStrictFDerivAt_extChartAt_conj`
  gives strict differentiability of the preferred coordinate expression of a `C¹` map on a
  boundaryless manifold over an `RCLike` field.
-/

public section

open Set
open scoped Manifold Topology

section NontriviallyNormedField

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-! ### Derivatives in arbitrary charts of a `C¹` manifold -/

section C1Manifold

variable [IsManifold I 1 M]

namespace TauCeti

/-- On a subset of a chart overlap, the derivative of the extended coordinate change is its
Fréchet derivative within the full model range, including at boundary and corner points. -/
theorem hasFDerivWithinAt_extChartAt_coordChange (α β : M) {s : Set M}
    (hsub : s ⊆ (extChartAt I α).source ∩ (extChartAt I β).source) :
    ∀ y ∈ (extChartAt I α) '' s,
      HasFDerivWithinAt ((extChartAt I α).symm ≫ extChartAt I β)
        (fderivWithin 𝕜 (extChartAt I β ∘ (extChartAt I α).symm) (Set.range I) y)
        ((extChartAt I α) '' s) y := by
  rintro _ ⟨x, hx, rfl⟩
  exact (hasFDerivWithinAt_tangentCoordChange (I := I) (hsub hx)).mono
    fun _ ⟨_, _, hz⟩ ↦ hz ▸ mem_range_self _

/-- On a subset of the chart target, at a point where it has unique derivatives, the derivative of
the inverse chart within the subset is its derivative within the model range. -/
theorem mfderivWithin_extChartAt_symm_of_subset (x₀ : M) {s : Set E}
    (hs : s ⊆ (extChartAt I x₀).target) {y : E} (hy : y ∈ s) (hsu : UniqueDiffWithinAt 𝕜 s y) :
    mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm s y =
      mfderivWithin 𝓘(𝕜, E) I (extChartAt I x₀).symm (range I) y :=
  mfderivWithin_subset (fun _ hz ↦ extChartAt_target_subset_range x₀ (hs hz))
    hsu.uniqueMDiffWithinAt (mdifferentiableWithinAt_extChartAt_symm (hs hy))

/-- Changing tangent coordinates from the chart at `x` to the chart at `y` and back is the
identity at every point of both chart sources. -/
theorem tangentCoordChange_tangentCoordChange {x y z : M} (hx : z ∈ (extChartAt I x).source)
    (hy : z ∈ (extChartAt I y).source) (v : E) :
    tangentCoordChange I y x z (tangentCoordChange I x y z v) = v := by
  rw [tangentCoordChange_comp ⟨⟨hx, hy⟩, hx⟩, tangentCoordChange_self hx]

end TauCeti

section NormedSpace

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

namespace TauCeti

section SourceCharts

variable {f : M → F} {x y : M}

/-- At a point `y` of the source of the extended chart at `x`, the manifold derivative of a map
into a normed space is the Fréchet derivative of its coordinate expression
`f ∘ (extChartAt I x).symm` at the chart image of `y`, composed with the manifold derivative of
the chart, provided the coordinate expression is Fréchet differentiable there. The chart need not
be centred at `y`. -/
theorem mfderiv_eq_fderiv_comp_mfderiv_extChartAt (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    mfderiv I 𝓘(𝕜, F) f y = (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)).comp
      (mfderiv I 𝓘(𝕜, E) (extChartAt I x) y) := by
  have he : HasMFDerivAt I 𝓘(𝕜, E) (extChartAt I x) y (mfderiv I 𝓘(𝕜, E) (extChartAt I x) y) :=
    (mdifferentiableAt_extChartAt (by simpa using hy)).hasMFDerivAt
  have hfeq : f =ᶠ[𝓝 y] (f ∘ (extChartAt I x).symm) ∘ extChartAt I x := by
    filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
    rw [Function.comp_apply, Function.comp_apply, (extChartAt I x).left_inv hz]
  exact ((hg.hasFDerivAt.hasMFDerivAt.comp y he).congr_of_eventuallyEq_abuse hfeq).mfderiv

/-- Read in a chart, a map into a normed space whose manifold derivative at `y` is injective has
injective Fréchet derivative at the chart image of `y`, provided the coordinate expression is
Fréchet differentiable there. -/
theorem fderiv_comp_extChartAt_symm_injective (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y))
    (hf : Function.Injective (mfderiv I 𝓘(𝕜, F) f y)) :
    Function.Injective (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy hg, ← hL] at hf
  exact Function.Injective.of_comp_right (g := L) hf L.surjective

/-- Read in a chart whose source contains `y`, a map into a normed space with differentiable
coordinate expression has zero manifold derivative at `y` exactly when that coordinate expression
has zero Fréchet derivative at the chart image of `y`. -/
theorem mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero
    (hy : y ∈ (extChartAt I x).source)
    (hg : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)) :
    mfderiv I 𝓘(𝕜, F) f y = 0 ↔
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy hg, ← hL]
  -- `TangentSpace 𝓘(𝕜, E) _` and `TangentSpace 𝓘(𝕜, F) _` unfold to `E` and `F`.
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ L

/-- Read in a chart whose source contains `y`, two maps into a normed space have the same
differential at `y` exactly when, near the chart image of `y`, their coordinate expressions agree
with maps `f'` and `g'` that are differentiable there with the same Fréchet derivative. Taking
`f' = f ∘ (extChartAt I x).symm` and `g' = g ∘ (extChartAt I x).symm` compares the coordinate
expressions themselves. -/
theorem mvfderiv_eq_iff_fderiv_comp_extChartAt_symm_eq {g : M → F} {f' g' : E → F}
    (hy : y ∈ (extChartAt I x).source)
    (hf : f ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x y)] f')
    (hg : g ∘ (extChartAt I x).symm =ᶠ[𝓝 (extChartAt I x y)] g')
    (hf' : DifferentiableAt 𝕜 f' (extChartAt I x y))
    (hg' : DifferentiableAt 𝕜 g' (extChartAt I x y)) :
    mvfderiv I f y = mvfderiv I g y ↔
      fderiv 𝕜 f' (extChartAt I x y) = fderiv 𝕜 g' (extChartAt I x y) := by
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extChartAt hy
  rw [mvfderiv, mvfderiv,
    mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy (hf'.congr_of_eventuallyEq hf),
    mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy (hg'.congr_of_eventuallyEq hg),
    hf.fderiv_eq, hg.fderiv_eq, ← hL]
  -- The model tangent spaces reduce to the model vector spaces on both sides.
  simp only [← ContinuousLinearMap.coe_inj]
  exact LinearMap.cancel_right (g := L.toLinearEquiv.toLinearMap) L.surjective

open Filter in
/-- Transfer of local uniqueness of critical points to the manifold. Suppose that `η q.1` lies in
the target of the extended chart at `x` for `q.1` near `p`, and that near `(p, extChartAt I x x)`
the coordinate expression `fun v ↦ f (q.1, (extChartAt I x).symm v)` is differentiable in `v` and
its Fréchet derivative at `q.2` vanishes exactly when `η q.1 = q.2`. Then near `(p, x)` the manifold
derivative of `fun y ↦ f (q.1, y)` at `q.2` vanishes exactly when
`(extChartAt I x).symm (η q.1) = q.2`. This transfers the equivalence only: it does not assert that
a critical point exists. -/
theorem eventually_mfderiv_eq_zero_iff_extChartAt_symm {P : Type*} [TopologicalSpace P]
    {f : P × M → F} {p : P} {x : M} {η : P → E}
    (hslice : ∀ᶠ q in 𝓝 (p, extChartAt I x x),
      DifferentiableAt 𝕜 (fun v ↦ f (q.1, (extChartAt I x).symm v)) q.2)
    (htarget : ∀ᶠ q in 𝓝 p, η q ∈ (extChartAt I x).target)
    (huniq : ∀ᶠ q in 𝓝 (p, extChartAt I x x),
      fderiv 𝕜 (fun v ↦ f (q.1, (extChartAt I x).symm v)) q.2 = 0 ↔ η q.1 = q.2) :
    ∀ᶠ q in 𝓝 (p, x), mfderiv I 𝓘(𝕜, F) (fun y ↦ f (q.1, y)) q.2 = 0 ↔
      (extChartAt I x).symm (η q.1) = q.2 := by
  let φ := extChartAt I x
  have hmap : ContinuousAt (fun q : P × M ↦ (q.1, φ q.2)) (p, x) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt (I := I) x).comp continuousAt_snd)
  have hsnear : ∀ᶠ q : P × M in 𝓝 (p, x), q.2 ∈ φ.source :=
    continuousAt_snd.preimage_mem_nhds (extChartAt_source_mem_nhds x)
  filter_upwards [hmap.eventually huniq, hmap.eventually hslice, hsnear,
    continuousAt_fst.preimage_mem_nhds htarget] with q hu hg hs ht
  have hg' : DifferentiableAt 𝕜 ((fun y ↦ f (q.1, y)) ∘ φ.symm) (φ q.2) := hg
  rw [mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero hs hg']
  exact hu.trans (φ.symm_apply_eq hs ht).symm

end SourceCharts

/-- The derivative of a model-valued map in an arbitrary preferred chart is its actual
manifold derivative composed with the inverse tangent chart. Both sides vanish when the map is not
differentiable at the point. -/
theorem fderivWithin_comp_extChartAt_symm {f : M → F} {x : M} (α : M)
    (hx : x ∈ (extChartAt I α).source) :
    fderivWithin 𝕜 (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) =
      -- `TangentSpace I x` and `TangentSpace 𝓘(𝕜, F) (f x)` unfold to `E` and `F`.
      (mfderiv I 𝓘(𝕜, F) f x ∘L tangentCoordChange I α x x : E →L[𝕜] F) := by
  have hx' : x ∈ (chartAt H α).source := by simpa only [extChartAt_source] using hx
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · have ht := (extChartAt I α).map_source hx
    have h := mfderiv_comp_mfderivWithin (I := 𝓘(𝕜, E)) (I' := I) (I'' := 𝓘(𝕜, F))
      (extChartAt I α x) (by simpa only [(extChartAt I α).left_inv hx] using hf)
      (mdifferentiableWithinAt_extChartAt_symm ht)
      (I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range α ht)
        |>.uniqueMDiffWithinAt)
    -- The tangent spaces `TangentSpace 𝓘(𝕜, E) _` and `TangentSpace 𝓘(𝕜, F) _` unfold to `E` / `F`.
    rwa [(extChartAt I α).left_inv hx, ← TangentBundle.symmL_trivializationAt hx',
      TangentBundle.symmL_trivializationAt_eq_core hx', mfderivWithin_eq_fderivWithin] at h
  · -- Off the differentiable locus both sides are `0`.
    have hiff : MDifferentiableAt I 𝓘(𝕜, F) f x ↔ DifferentiableWithinAt 𝕜
        (f ∘ (extChartAt I α).symm) (range I) (extChartAt I α x) :=
      (mdifferentiableAt_iff_source_of_mem_source hx').trans
        mdifferentiableWithinAt_iff_differentiableWithinAt
    rw [fderivWithin_zero_of_not_differentiableWithinAt (mt hiff.mpr hf),
      mfderiv_zero_of_not_mdifferentiableAt hf]
    exact (ContinuousLinearMap.zero_comp _).symm

/-- In a boundaryless chart, evaluating the derivative of a model-valued map on a chart vector
is the manifold derivative on the corresponding tangent vector. -/
theorem fderiv_comp_extChartAt_symm_apply [I.Boundaryless] {f : M → F} (α : M) {k : E}
    (hk : k ∈ (extChartAt I α).target) (a : E) :
    let y := (extChartAt I α).symm k
    fderiv 𝕜 (f ∘ (extChartAt I α).symm) k a =
      mvfderiv I f y ((trivializationAt E (TangentSpace I) α).symm y a) := by
  let y := (extChartAt I α).symm k
  let e := trivializationAt E (TangentSpace I) α
  have hy : y ∈ (chartAt H α).source := by
    simpa only [extChartAt_source, y] using (extChartAt I α).map_target hk
  have hye : y ∈ e.baseSet := by simpa [e] using hy
  have hd := fderivWithin_comp_extChartAt_symm (f := f) α ((extChartAt I α).map_target hk)
  rw [I.range_eq_univ, fderivWithin_univ, (extChartAt I α).right_inv hk] at hd
  dsimp only
  rw [← e.symmL_apply (R := 𝕜) hye]
  calc
    _ = (mfderiv I 𝓘(𝕜, F) f y ∘L e.symmL 𝕜 y : E →L[𝕜] F) a := by
      rw [hd, TangentBundle.symmL_trivializationAt_eq_core hy]
    _ = _ := congrArg (fun L : E →L[𝕜] F ↦ L a)
      (mfderiv_comp_eq_mvfderiv_comp (I := I) f (e.symmL 𝕜 y))

/-- On a boundaryless `C¹` manifold, the range of the differential of `f : M → F` at `x` is the
range of the Fréchet derivative of `f` read in any extended chart whose source contains `x`; the
chart need not be centred at `x`, and `f` need not be differentiable. For the preferred chart at
`x` this is `TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm`, which needs no
smoothness of the atlas. -/
theorem range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm_of_mem_source [I.Boundaryless]
    {f : M → F} {a x : M} (hx : x ∈ (extChartAt I a).source) :
    (mvfderiv I f x).range = (fderiv 𝕜 (f ∘ (extChartAt I a).symm) (extChartAt I a x)).range := by
  -- Both chart readings are `mfderiv` after a tangent coordinate change, and the change from the
  -- chart at `x` to itself is the identity at `x`.
  have hd : fderiv 𝕜 (f ∘ (extChartAt I a).symm) (extChartAt I a x) =
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) ∘L tangentCoordChange I a x x := by
    have hid : tangentCoordChange I x x x = ContinuousLinearMap.id 𝕜 E :=
      ContinuousLinearMap.ext fun v ↦ tangentCoordChange_self (mem_extChartAt_source x)
    simp only [← fderivWithin_univ, ← ModelWithCorners.Boundaryless.range_eq_univ (I := I),
      fderivWithin_comp_extChartAt_symm a hx,
      fderivWithin_comp_extChartAt_symm x (mem_extChartAt_source x)]
    rw [hid]
    -- `rw [ContinuousLinearMap.comp_id]` fails: the goal composes maps on `TangentSpace` with
    -- maps on `E`, so `comp_id` is applied as a term instead.
    exact congrArg (ContinuousLinearMap.comp · (tangentCoordChange I a x x))
      (ContinuousLinearMap.comp_id (mfderiv I 𝓘(𝕜, F) f x)).symm
  -- The tangent coordinate change from the chart at `a` to the chart at `x` is onto, with right
  -- inverse the change in the other direction.
  have hT : (tangentCoordChange I a x x : E →ₗ[𝕜] E).range = ⊤ :=
    LinearMap.range_eq_top.2 fun v ↦ ⟨tangentCoordChange I x a x v,
      tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx v⟩
  rw [hd, range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp_of_range_eq_top _ hT]

end TauCeti

/-- **The differential in chart coordinates is bounded on compact sets.** For a `C¹` map into a
normed space and a compact set `L` of coordinates in the target of the extended chart at `x`, there
is a constant `B` with `‖d f_y v‖ ≤ B ‖a‖` for every point `y` of the chart source with coordinate
in `L` and every tangent vector `v` at `y` with coordinates `a` in the chart at `x`. -/
theorem ContMDiffOn.exists_forall_norm_mvfderiv_le_mul_norm {f : M → F} {x : M}
    (hf : ContMDiffOn I 𝓘(𝕜, F) 1 f (extChartAt I x).source) {L : Set E}
    (hL : IsCompact L) (hLt : L ⊆ (extChartAt I x).target) :
    ∃ B, ∀ y ∈ (extChartAt I x).source, extChartAt I x y ∈ L → ∀ v : TangentSpace I y,
      ‖mvfderiv I f y v‖ ≤
        B * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y v‖ := by
  -- The derivative of the coordinate expression is continuous on the chart target.
  set g := f ∘ (extChartAt I x).symm
  have hg : ContDiffOn 𝕜 1 g (extChartAt I x).target :=
    contMDiffOn_iff_contDiffOn.1
      (hf.comp (contMDiffOn_extChartAt_symm x) fun _ hz ↦ (extChartAt I x).map_target hz)
  have hdg : ContinuousOn (fderivWithin 𝕜 g (range I)) (extChartAt I x).target :=
    (hg.continuousOn_fderivWithin (uniqueDiffOn_extChartAt_target x) le_rfl).congr fun z hz ↦
      fderivWithin_of_mem_nhdsWithin (extChartAt_target_mem_nhdsWithin_of_mem hz)
        (I.uniqueDiffOn _ (extChartAt_target_subset_range x hz))
        ((hg.differentiableOn one_ne_zero) z hz)
  obtain ⟨B, hB⟩ := hL.exists_bound_of_continuousOn (hdg.mono hLt)
  refine ⟨B, fun y hy hyL v ↦ ?_⟩
  have hyc : y ∈ (chartAt H x).source := by rwa [← extChartAt_source I]
  have hyT : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet]
  -- Read `v` through its coordinates in the chart at `x`, then use the chart-derivative formula.
  have hv : mvfderiv I f y v = fderivWithin 𝕜 g (range I) (extChartAt I x y)
      ((trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y v) := by
    conv_lhs => rw [← Bundle.Trivialization.symmL_continuousLinearMapAt (R := 𝕜) _ hyT v,
      TangentBundle.symmL_trivializationAt_eq_core hyc]
    rw [TauCeti.fderivWithin_comp_extChartAt_symm x hy, mvfderiv]
    -- `NormedSpace.fromTangentSpace` is the identity on vectors, and `tangentCoordChange` is an
    -- abbreviation of the core coordinate change.
    rfl
  exact hv ▸ (ContinuousLinearMap.le_opNorm _ _).trans (by gcongr; exact hB _ hyL)

/-- **A compact chart window near a point.** For a map `f` into a normed space that is `C¹` on
the source of the extended chart at `x`, there is a compact set `L` of coordinates inside the
target of that chart such that the points near `x` lie in the chart source with coordinates in `L`,
and there the differential of `f` is bounded by a constant times the tangent coordinates in the
chart at `x`. -/
theorem ContMDiffOn.exists_isCompact_eventually_norm_mvfderiv_le_mul_norm [ProperSpace E]
    {f : M → F} {x : M} (hf : ContMDiffOn I 𝓘(𝕜, F) 1 f (extChartAt I x).source) :
    ∃ L ⊆ (extChartAt I x).target, IsCompact L ∧ ∃ B, ∀ᶠ y in 𝓝 x,
      y ∈ (extChartAt I x).source ∧ extChartAt I x y ∈ L ∧ ∀ v : TangentSpace I y,
        ‖mvfderiv I f y v‖ ≤
          B * ‖(trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y v‖ := by
  set φ := extChartAt I x
  -- The compact neighbourhood `L = closedBall (φ x) (r / 2) ∩ range I` of `φ x` in the chart
  -- target, over which `d f` is bounded in the chart coordinates.
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
  set L := Metric.closedBall (φ x) (r / 2) ∩ range I
  have hL : IsCompact L := (isCompact_closedBall _ _).inter_right I.isClosed_range
  have hLt : L ⊆ φ.target := fun y hy ↦
    hrt ⟨Metric.mem_ball.2 ((Metric.mem_closedBall.1 hy.1).trans_lt (half_lt_self hr)), hy.2⟩
  obtain ⟨B, hB⟩ := hf.exists_forall_norm_mvfderiv_le_mul_norm hL hLt
  refine ⟨L, hLt, hL, B, ?_⟩
  filter_upwards [extChartAt_source_mem_nhds (I := I) x,
    (continuousAt_extChartAt (I := I) x).preimage_mem_nhds
      (Metric.ball_mem_nhds _ (half_pos hr))] with y hy hyr
  have hyL : φ y ∈ L :=
    ⟨Metric.ball_subset_closedBall hyr, extChartAt_target_subset_range x (φ.map_source hy)⟩
  exact ⟨hy, hyL, hB y hy hyL⟩

/-- In a preferred chart, a manifold derivative from a normed source gives the ordinary
coordinate derivative by composing with the tangent chart. -/
theorem HasMFDerivAt.hasFDerivAt_extChartAt_comp {Q : F → M} {z : F} {α : M}
    {e : F →L[𝕜] TangentSpace I (Q z)}
    (hQ : HasMFDerivAt 𝓘(𝕜, F) I Q z
      (e.comp (NormedSpace.fromTangentSpace z).toContinuousLinearMap))
    (hx : Q z ∈ (chartAt H α).source) :
    HasFDerivAt (extChartAt I α ∘ Q)
      (((trivializationAt E (TangentSpace I) α).continuousLinearMapAt 𝕜 (Q z)).comp e) z := by
  refine ((hasMFDerivAt_extChartAt (I := I) hx).comp z hQ).hasFDerivAt.congr_fderiv ?_
  have hη : (trivializationAt E (TangentSpace I) α).continuousLinearMapAt 𝕜 (Q z) =
      mfderiv I I (chartAt H α) (Q z) := by
    rw [mfderiv_chartAt_eq_tangentCoordChange hx,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx]
  -- Cancel the canonical source tangent identification `NormedSpace.fromTangentSpace z`.
  ext v
  exact congrArg (· (e v)) hη.symm

/-- Read in a preferred chart, the derivative of a map from a normed space is its manifold
derivative followed by the manifold derivative of the chart. Both sides are `0` when the map is not
differentiable at the point, so continuity at the point suffices. -/
theorem ContinuousAt.fderiv_extChartAt_comp_apply {Q : F → M} {z : F} {α : M}
    (hQc : ContinuousAt Q z) (hz : Q z ∈ (extChartAt I α).source) (v : F) :
    fderiv 𝕜 (extChartAt I α ∘ Q) z v =
      mfderiv I 𝓘(𝕜, E) (extChartAt I α) (Q z) (mfderiv 𝓘(𝕜, F) I Q z v) := by
  have hz' : Q z ∈ (chartAt H α).source := by rwa [← extChartAt_source I]
  by_cases hQ : MDifferentiableAt 𝓘(𝕜, F) I Q z
  · have h := congr($(mfderiv_comp z (mdifferentiableAt_extChartAt hz') hQ) v)
    -- `mfderiv_eq_fderiv` only inserts the identifications of tangent spaces of `F` and `E`.
    rwa [mfderiv_eq_fderiv] at h
  · have hd : ¬ DifferentiableAt 𝕜 (extChartAt I α ∘ Q) z := fun hd ↦ hQ
      ((mdifferentiableAt_iff_target_of_mem_source hz').2 ⟨hQc, hd.mdifferentiableAt⟩)
    rw [mfderiv_zero_of_not_mdifferentiableAt hQ, fderiv_zero_of_not_differentiableAt hd]
    exact (map_zero _).symm

/-- In the tangent coordinates of a preferred chart, the derivative of the coordinate expression of
a map from a normed space is its manifold derivative: the inverse tangent coordinates `symmL`
recover `mfderiv` from the coordinate derivative. -/
theorem ContinuousAt.symmL_fderiv_extChartAt_comp_apply {Q : F → M} {z : F} {α : M}
    (hQc : ContinuousAt Q z) (hz : Q z ∈ (extChartAt I α).source) (v : F) :
    (trivializationAt E (TangentSpace I) α).symmL 𝕜 (Q z)
        (fderiv 𝕜 (extChartAt I α ∘ Q) z v) = mfderiv 𝓘(𝕜, F) I Q z v := by
  have hb : Q z ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  rw [hQc.fderiv_extChartAt_comp_apply hz,
    ← TangentBundle.continuousLinearMapAt_trivializationAt (by rwa [← extChartAt_source I])]
  exact Bundle.Trivialization.symmL_continuousLinearMapAt _ hb _

/-- **Variations of a family of maps in tangent coordinates.** Let `Φ t`, `t ∈ F`, be maps
`M' → M` such that `Φ t₀` is continuous at `x` and, for `y` near `x`, `t ↦ Φ t y` is continuous at
`t₀`. Near `x`, the variation `∂ₜ Φ t y` at `t = t₀` in the direction `v` is the tangent vector at
`Φ t₀ y` whose coordinates in the tangent trivialization at `Φ t₀ x` are the `t`-derivative of the
family read in the chart at `Φ t₀ x`. Both sides are `0` where `t ↦ Φ t y` is not differentiable,
so no differentiability is assumed. -/
theorem ContinuousAt.eventually_trivializationAt_symm_fderiv_extChartAt_comp_eq_mfderiv
    {Φ : F → M' → M} {t₀ : F} {x : M'} (hg : ContinuousAt (Φ t₀) x)
    (hΦ : ∀ᶠ y in 𝓝 x, ContinuousAt (fun t ↦ Φ t y) t₀) (v : F) :
    ∀ᶠ y in 𝓝 x, (trivializationAt E (TangentSpace I) (Φ t₀ x)).symm (Φ t₀ y)
      (fderiv 𝕜 (extChartAt I (Φ t₀ x) ∘ fun t ↦ Φ t y) t₀ v) =
      mfderiv 𝓘(𝕜, F) I (fun t ↦ Φ t y) t₀ v := by
  filter_upwards [hΦ, hg.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (Φ t₀ x))]
    with y hy hys
  rw [← hy.symmL_fderiv_extChartAt_comp_apply hys v, Bundle.Trivialization.symmL_apply]
  rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]

namespace TauCeti

open Filter in
/-- **Convergence of derivatives in the tangent bundle from their coordinate expressions.** Let
maps `Q i` from a normed space, evaluated at points `z i`, converge to `Q₀ z₀`, where `Q₀` is
continuous at `z₀` with `Q₀ z₀` in the source of the chart at `α`, and each `Q i` is eventually
continuous at `z i`. If the derivatives at `z i` of the coordinate expressions
`extChartAt I α ∘ Q i`, applied to `v`, converge to that of `extChartAt I α ∘ Q₀` at `z₀`, then the
tangent vectors `mfderiv (Q i) (z i) v` converge to `mfderiv Q₀ z₀ v` in the tangent bundle. The
evaluation point may be fixed, `z i = z₀`, or move with the index. -/
theorem tendsto_tangentBundle_mfderiv_of_tendsto_fderiv_extChartAt_comp {ι : Type*}
    {l : Filter ι} {Q : ι → F → M} {Q₀ : F → M} {z : ι → F} {z₀ : F} {α : M}
    (hQ₀ : ContinuousAt Q₀ z₀) (hz : Q₀ z₀ ∈ (extChartAt I α).source)
    (hQ : ∀ᶠ i in l, ContinuousAt (Q i) (z i))
    (hpt : Tendsto (fun i ↦ Q i (z i)) l (𝓝 (Q₀ z₀))) (v : F)
    (hd : Tendsto (fun i ↦ fderiv 𝕜 (extChartAt I α ∘ Q i) (z i) v) l
      (𝓝 (fderiv 𝕜 (extChartAt I α ∘ Q₀) z₀ v))) :
    Tendsto (fun i ↦ (⟨Q i (z i), mfderiv 𝓘(𝕜, F) I (Q i) (z i) v⟩ : TangentBundle I M)) l
      (𝓝 ⟨Q₀ z₀, mfderiv 𝓘(𝕜, F) I Q₀ z₀ v⟩) := by
  set T := trivializationAt E (TangentSpace I) α
  have hT {x : M} (hx : x ∈ (extChartAt I α).source) : x ∈ T.baseSet := by
    rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]
  -- In the tangent coordinates of the chart at `α`, `mfderiv` is the coordinate derivative.
  have hcoord {P : F → M} {w : F} (hP : ContinuousAt P w) (hPw : P w ∈ (extChartAt I α).source) :
      T.continuousLinearMapAt 𝕜 (P w) (mfderiv 𝓘(𝕜, F) I P w v) =
        fderiv 𝕜 (extChartAt I α ∘ P) w v := by
    rw [← hP.symmL_fderiv_extChartAt_comp_apply hPw,
      Bundle.Trivialization.continuousLinearMapAt_symmL _ (hT hPw)]
  have hsrc : ∀ᶠ i in l, Q i (z i) ∈ (extChartAt I α).source :=
    hpt (extChartAt_source_mem_nhds' hz)
  refine (T.tendsto_mk_nhds_mk_iff 𝕜 (hT hz)).2 ⟨hpt, ?_⟩
  rw [hcoord hQ₀ hz]
  exact hd.congr' ((hQ.and hsrc).mono fun i hi ↦ (hcoord hi.1 hi.2).symm)

end TauCeti

end NormedSpace

section BetweenManifolds

variable [IsManifold I' 1 M']

/-- Read in the extended charts at `x` and `y`, a map with manifold derivative `f'` at `x'` has
Fréchet derivative within `range I` equal to `f'` pre- and post-composed with the derivatives of
the inverse chart at `x` and of the chart at `y`. The charts need only contain `x'` and `f x'` in
their sources; they need not be centred there. -/
theorem HasMFDerivAt.hasFDerivWithinAt_of_mem_source {f : M → M'} {x x' : M} {y : M'}
    {f' : TangentSpace I x' →L[𝕜] TangentSpace I' (f x')} (hf : HasMFDerivAt I I' f x' f')
    (hx : x' ∈ (chartAt H x).source) (hy : f x' ∈ (chartAt H' y).source) :
    HasFDerivWithinAt (extChartAt I' y ∘ f ∘ (extChartAt I x).symm)
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' y) (f x') ∘L f' ∘L
        mfderivWithin 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (extChartAt I x x') :
          E →L[𝕜] E')
      (range I) (extChartAt I x x') := by
  have hx' : x' ∈ (extChartAt I x).source := by rwa [extChartAt_source]
  have hsymm := (mdifferentiableWithinAt_extChartAt_symm
    ((extChartAt I x).map_source hx')).hasMFDerivWithinAt
  -- Both remaining derivatives are taken at `(extChartAt I x).symm (extChartAt I x x') = x'`.
  have hf' : HasMFDerivAt I I' f ((extChartAt I x).symm (extChartAt I x x')) f' := by
    rwa [(extChartAt I x).left_inv hx']
  have hchart : HasMFDerivAt I' 𝓘(𝕜, E') (extChartAt I' y)
      (f ((extChartAt I x).symm (extChartAt I x x')))
      (mfderiv I' 𝓘(𝕜, E') (extChartAt I' y) (f x')) := by
    rw [(extChartAt I x).left_inv hx']
    exact (mdifferentiableAt_extChartAt hy).hasMFDerivAt
  exact hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    ((hchart.comp _ hf').comp_hasMFDerivWithinAt _ hsymm)

/-- The coordinate expression of a map between manifolds in arbitrary preferred charts at `β`
and `α` has, as its derivative within the model range, the manifold derivative composed with the
tangent coordinate changes of the two charts. Both sides are `0` when the map is not differentiable
at the point, so continuity at the point suffices. -/
theorem ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm {f : M → M'}
    {x : M} (hc : ContinuousAt f x) {β : M} {α : M'}
    (hx : x ∈ (extChartAt I β).source) (hfx : f x ∈ (extChartAt I' α).source) :
    fderivWithin 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) (extChartAt I β x) =
      (tangentCoordChange I' (f x) α (f x) ∘L mfderiv I I' f x ∘L
        tangentCoordChange I β x x : E →L[𝕜] E') := by
  have hfx' : f x ∈ (chartAt H' α).source := by simpa only [extChartAt_source] using hfx
  by_cases hf : MDifferentiableAt I I' f x
  · have hα : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' α) (f x) :=
      mdifferentiableAt_extChartAt hfx'
    have h := TauCeti.fderivWithin_comp_extChartAt_symm (f := extChartAt I' α ∘ f) β hx
    rw [mfderiv_comp x hα hf, (hasMFDerivAt_extChartAt hfx').mfderiv,
      mfderiv_chartAt_eq_tangentCoordChange hfx'] at h
    exact h
  · have hx' : x ∈ (chartAt H β).source := by rwa [← extChartAt_source I]
    have hd : ¬ DifferentiableWithinAt 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I)
        (extChartAt I β x) :=
      fun hd ↦ hf ((mdifferentiableAt_iff_of_mem_source hx' hfx').2 ⟨hc, hd⟩)
    rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      fderivWithin_zero_of_not_differentiableWithinAt hd]
    ext _
    exact (map_zero (tangentCoordChange I' (f x) α (f x))).symm

/-- Read in the extended chart of `M` at `x` and the chart of `M'` at `y`, the derivative within
the chart target at `x` of a map `f` differentiable at `x`, with `f x` in the preferred
trivialization of the tangent bundle at `y`, is the manifold derivative of `f` at `x` followed by
that trivialization. -/
theorem MDifferentiableAt.fderivWithin_extChartAt_target_apply {f : M → M'} {x : M} {y : M'}
    (hf : MDifferentiableAt I I' f x)
    (hy : f x ∈ (trivializationAt E' (TangentSpace I') y).baseSet) (v : E) :
    fderivWithin 𝕜 (extChartAt I' y ∘ f ∘ (extChartAt I x).symm) (extChartAt I x).target
        (extChartAt I x x) v =
      (trivializationAt E' (TangentSpace I') y).continuousLinearEquivAt 𝕜 (f x) hy
        (mfderiv I I' f x v) := by
  have hy' : f x ∈ (chartAt H' y).source := by rwa [TangentBundle.trivializationAt_baseSet] at hy
  -- The derivative within the chart target is the derivative within `range I`, which is the
  -- manifold derivative read through the tangent coordinate changes.
  rw [fderivWithin_of_mem_nhdsWithin
      (nhdsWithin_mono _ (extChartAt_target_subset_range x) self_mem_nhdsWithin)
      ((uniqueDiffOn_extChartAt_target x) _ (mem_extChartAt_target x))
      ((mdifferentiableAt_iff_of_mem_source (mem_chart_source H x) hy').1 hf).2,
    hf.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm
      (mem_extChartAt_source x) (by simpa only [extChartAt_source] using hy'),
    Bundle.Trivialization.coe_continuousLinearEquivAt_eq,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hy']
  -- The coordinate change of the chart at `x` to itself is the identity at `x`, and the tangent
  -- coordinate change at `f x` is the coordinate change of the tangent bundle core.
  have h : tangentCoordChange I x x x v = v := tangentCoordChange_self (mem_extChartAt_source x)
  exact congrArg (tangentCoordChange I' (f x) y (f x)) (congrArg (mfderiv I I' f x) h)

/-- The coordinate expression of a map between manifolds in arbitrary preferred charts at `β` and
`α` has vanishing derivative within the model range at the chart image of `x` exactly when the
map has vanishing manifold derivative at `x`: the tangent coordinate changes are invertible. -/
theorem ContinuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
    {f : M → M'} {x : M} (hc : ContinuousAt f x) {β : M} {α : M'}
    (hx : x ∈ (extChartAt I β).source) (hfx : f x ∈ (extChartAt I' α).source) :
    fderivWithin 𝕜 (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) (range I) (extChartAt I β x) = 0 ↔
      mfderiv I I' f x = 0 := by
  rw [hc.fderivWithin_extChartAt_comp_extChartAt_symm hx hfx]
  refine ⟨fun h0 ↦ ContinuousLinearMap.ext fun (v : E) ↦ ?_,
    fun h0 ↦ ContinuousLinearMap.ext fun w ↦ ?_⟩
  · -- Evaluate at the preimage of `v` under the source coordinate change; the tangent spaces are
    -- the model spaces by definition, so the composite applies pointwise.
    have hv : tangentCoordChange I' (f x) α (f x) (mfderiv I I' f x
        (tangentCoordChange I β x x (tangentCoordChange I x β x v))) = 0 :=
      congr($h0 (tangentCoordChange I x β x v))
    rw [TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source x) hx] at hv
    -- Undo the target coordinate change.
    have hm := TauCeti.tangentCoordChange_tangentCoordChange (mem_extChartAt_source (f x)) hfx
      (mfderiv I I' f x v)
    rw [hv, map_zero] at hm
    exact hm.symm
  · -- With `df = 0` the composite sends `w` to the image of `0` under the target coordinate change.
    rw [h0]
    exact map_zero (tangentCoordChange I' (f x) α (f x))

/-- The chain rule transfers a vanishing manifold differential to the coordinate expression
`extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm`, computed within the model range: at a point `u`
of the chart target whose image `(extChartAt I x).symm u` is a point of differentiability of `f`
with zero differential, mapped into the source of the target chart, the expression is
differentiable within the range with zero derivative. -/
theorem MDifferentiableAt.differentiableWithinAt_and_fderivWithin_extChartAt_comp_eq_zero
    {f : M → M'} {x : M} {u : E} (hu1 : u ∈ (extChartAt I x).target)
    (hfu : MDifferentiableAt I I' f ((extChartAt I x).symm u))
    (hzero : mfderiv I I' f ((extChartAt I x).symm u) = 0)
    (hu3 : f ((extChartAt I x).symm u) ∈ (extChartAt I' (f x)).source) :
    DifferentiableWithinAt 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) u ∧
      fderivWithin 𝕜 (extChartAt I' (f x) ∘ f ∘ (extChartAt I x).symm) (range I) u = 0 := by
  have hd : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' (f x)) (f ((extChartAt I x).symm u)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I'])
  refine ⟨((hd.comp _ hfu).comp_mdifferentiableWithinAt _
    (mdifferentiableWithinAt_extChartAt_symm hu1)).differentiableWithinAt, ?_⟩
  simpa only [(extChartAt I x).right_inv hu1] using
    (hfu.continuousAt.fderivWithin_extChartAt_comp_extChartAt_symm_eq_zero_iff
      ((extChartAt I x).map_target hu1) hu3).2 hzero

end BetweenManifolds

end C1Manifold

/-! ### Higher regularity in arbitrary charts of a `C^n` manifold -/

section CnManifold

variable {n : WithTop ℕ∞} [IsManifold I n M]

/-- A map between manifolds which is `C^n` at the point with coordinate `y` in the preferred chart
at `β`, and sends it into the source of the preferred chart at `α`, is `C^n` at `y` when read in
these charts, provided `y` lies in the interior of the chart target. -/
theorem ContMDiffAt.contDiffAt_extChartAt_comp_extChartAt_symm [IsManifold I' n M']
    {f : M → M'} {β : M} {α : M'} {y : E} (hf : ContMDiffAt I I' n f ((extChartAt I β).symm y))
    (hy : y ∈ interior (extChartAt I β).target)
    (hfy : f ((extChartAt I β).symm y) ∈ (extChartAt I' α).source) :
    ContDiffAt 𝕜 n (extChartAt I' α ∘ f ∘ (extChartAt I β).symm) y := by
  have hfs : f ((extChartAt I β).symm y) ∈ (chartAt H' α).source := by
    rwa [← extChartAt_source (I := I')]
  have hβs : (extChartAt I β).symm y ∈ (chartAt H β).source := by
    rw [← extChartAt_source (I := I)]
    exact (extChartAt I β).map_target (interior_subset hy)
  have h := ((contMDiffAt_iff_of_mem_source hβs hfs).1 hf).2
  rw [(extChartAt I β).right_inv (interior_subset hy)] at h
  exact h.contDiffAt (Filter.mem_of_superset (isOpen_interior.mem_nhds hy)
    (interior_subset.trans (extChartAt_target_subset_range β)))

/-- **The coordinate expression of a map `C^n` on a set is `C^n` there.** If a map `f` from a
normed space is `C^n` on `s` and maps `s` into the source of the chart at `α`, its coordinate
expression in that chart is `C^n` on `s`. -/
theorem ContMDiffOn.contDiffOn_extChartAt_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : F → M} {s : Set F} {α : M} (hf : ContMDiffOn 𝓘(𝕜, F) I n f s)
    (hs : MapsTo f s (extChartAt I α).source) :
    ContDiffOn 𝕜 n (extChartAt I α ∘ f) s :=
  contMDiffOn_iff_contDiffOn.1 <| (contMDiffOn_extChartAt (n := n)).comp hf
    fun y hy ↦ by rw [mem_preimage, ← extChartAt_source I]; exact hs hy

/-- **The coordinate expression of a `C^n` map is `C^n` on the preimage of the chart source.** -/
theorem ContMDiff.contDiffOn_extChartAt_comp {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {f : F → M} (hf : ContMDiff 𝓘(𝕜, F) I n f) (α : M) :
    ContDiffOn 𝕜 n (extChartAt I α ∘ f) (f ⁻¹' (extChartAt I α).source) :=
  hf.contMDiffOn.contDiffOn_extChartAt_comp (mapsTo_preimage _ _)

namespace TauCeti

/-- On a boundaryless manifold, the change of extended charts from `x'` to `x` is `C^n` at every
point of its domain. This is Mathlib's `contDiffWithinAt_ext_coord_change` with the model range
the whole space. -/
theorem contDiffAt_ext_coord_change [I.Boundaryless] (x x' : M) {y : E}
    (hy : y ∈ ((extChartAt I x').symm ≫ extChartAt I x).source) :
    ContDiffAt 𝕜 n (extChartAt I x ∘ (extChartAt I x').symm) y := by
  have h := contDiffWithinAt_ext_coord_change (n := n) x x' hy
  rwa [I.range_eq_univ, contDiffWithinAt_univ] at h

/-- On a boundaryless manifold, the change of extended charts from `x'` to `x` is `C^n` at the
image under the chart at `x'` of every point of both chart domains. -/
theorem contDiffAt_ext_coord_change_extChartAt [I.Boundaryless] {x x' y : M}
    (hx : y ∈ (chartAt H x).source) (hx' : y ∈ (chartAt H x').source) :
    ContDiffAt 𝕜 n (extChartAt I x ∘ (extChartAt I x').symm) (extChartAt I x' y) :=
  contDiffAt_ext_coord_change x x' (PartialEquiv.mem_symm_trans_source _
    (by rwa [extChartAt_source]) (by rwa [extChartAt_source]))

/-- **The coordinate domain of a map read in charts.** For a `C^n` map `ι` out of a boundaryless
manifold and the extended charts `φ` at `x₀` and `χ` at `ι x₀`, the chart points `z` with
`φ⁻¹ z ∈ ι⁻¹ (χ.source)` form an open neighbourhood of `φ x₀` on which `χ ∘ ι ∘ φ⁻¹` is `C^n`
with values in the target of `χ`. -/
theorem isOpen_mem_contDiffOn_mapsTo_writtenInExtChartAt [I.Boundaryless] [IsManifold I' n M']
    {ι : M → M'} (hι : ContMDiff I I' n ι) (x₀ : M) :
    IsOpen ((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source)) ∧
      extChartAt I x₀ x₀ ∈ (extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source) ∧
      ContDiffOn 𝕜 n (writtenInExtChartAt I I' x₀ ι) ((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source)) ∧
      MapsTo (writtenInExtChartAt I I' x₀ ι) ((extChartAt I x₀).target ∩
        (extChartAt I x₀).symm ⁻¹' (ι ⁻¹' (extChartAt I' (ι x₀)).source))
        (extChartAt I' (ι x₀)).target := by
  refine ⟨(continuousOn_extChartAt_symm x₀).isOpen_inter_preimage (isOpen_extChartAt_target x₀)
      ((isOpen_extChartAt_source (ι x₀)).preimage hι.continuous),
    ⟨mem_extChartAt_target x₀, ?_⟩, (contMDiff_iff.1 hι).2 x₀ (ι x₀), writtenInExtChartAt_mapsTo⟩
  rw [mem_preimage, mem_preimage, (extChartAt I x₀).left_inv (mem_extChartAt_source x₀)]
  exact mem_extChartAt_source (ι x₀)

end TauCeti

end CnManifold

/-! ### Manifolds modelled on their own model space -/

section SelfModel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N]

/-- On a manifold modelled on its model space, the preferred-chart coordinate expression of a
`C^n` map into a normed space is `C^n` at the chart image of the point. -/
theorem ContMDiffAt.contDiffAt_comp_chartAt_symm {g : N → F} {z : N} {n : WithTop ℕ∞}
    (hg : ContMDiffAt 𝓘(𝕜, E) 𝓘(𝕜, F) n g z) :
    ContDiffAt 𝕜 n (g ∘ (chartAt E z).symm) (chartAt E z z) := by
  simpa only [TauCeti.extChartAt_model_symm_eq_chartAt_symm,
    TauCeti.extChartAt_model_apply_eq_chartAt_apply] using
    hg.contDiffAt_comp_extChartAt_symm

/-- A map from a normed space into a manifold modelled on a normed space, differentiable at `x`,
read in the preferred chart at its image, is differentiable at `x`. -/
theorem MDifferentiableAt.differentiableAt_chartAt_comp {g : F → N} {x : F}
    (hg : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E) g x) :
    DifferentiableAt 𝕜 (chartAt E (g x) ∘ g) x := by
  have h := hg.hasMFDerivAt.2.differentiableWithinAt
  simpa [writtenInExtChartAt, differentiableWithinAt_univ] using h

/-- For a normed source and a manifold modelled on a normed space, the derivative in the
preferred chart at the image is the manifold derivative, using the canonical tangent-space
identifications. Both sides are `0` when the map is not differentiable at `x`, so continuity at `x`
suffices. -/
theorem ContinuousAt.fderiv_chartAt_comp {g : F → N} {x : F} (hc : ContinuousAt g x) :
    fderiv 𝕜 (chartAt E (g x) ∘ g) x =
      (mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) g x).comp
        (NormedSpace.fromTangentSpace (𝕜 := 𝕜) x).symm.toContinuousLinearMap := by
  by_cases hg : MDifferentiableAt 𝓘(𝕜, F) 𝓘(𝕜, E) g x
  · -- For the self model, the extended chart is the chart itself, and tangent spaces of normed
    -- spaces have the canonical identity equivalence with their underlying spaces.
    rw [hg.mfderiv]
    ext v
    simp [writtenInExtChartAt, fderivWithin_univ]
    rfl
  · have hd : ¬ DifferentiableAt 𝕜 (chartAt E (g x) ∘ g) x := fun hd ↦ hg
      ((mdifferentiableAt_iff g x).2 ⟨hc, by
        simpa [writtenInExtChartAt, differentiableWithinAt_univ] using hd⟩)
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, fderiv_zero_of_not_differentiableAt hd]
    exact (ContinuousLinearMap.zero_comp _).symm

namespace TauCeti

/-- On a manifold modelled on its model space, the inverse of the preferred chart at `z` has the
identity as its manifold derivative at the chart image of `z`. -/
theorem mfderiv_chartAt_symm_self (z : N) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (chartAt E z).symm (chartAt E z z) = ContinuousLinearMap.id 𝕜 E := by
  rw [← extChartAt_model_symm_eq_chartAt_symm (𝕜 := 𝕜),
    ← extChartAt_model_apply_eq_chartAt_apply (𝕜 := 𝕜)]
  exact (hasMFDerivAt_extChartAt_symm_self z).mfderiv

/-- On a manifold modelled on its model space, the derivative of the preferred-chart coordinate
expression is the vector-valued manifold derivative. Both sides are `0` when the map is not
differentiable at the point. -/
theorem fderiv_comp_chartAt_symm {g : N → F} {z : N} :
    fderiv 𝕜 (g ∘ (chartAt E z).symm) (chartAt E z z) = mvfderiv 𝓘(𝕜, E) g z := by
  rw [mvfderiv_eq_fderiv_comp_extChartAt_symm,
    extChartAt_model_symm_eq_chartAt_symm, extChartAt_model_apply_eq_chartAt_apply]

/-- On a manifold modelled on its model space, the kernel of the vector-valued manifold derivative
is the kernel of the derivative of the preferred-chart coordinate expression, a subspace of the
model space. -/
theorem ker_mvfderiv_eq_ker_fderiv_comp_chartAt_symm {g : N → F} {z : N} :
    (mvfderiv 𝓘(𝕜, E) g z).ker = (fderiv 𝕜 (g ∘ (chartAt E z).symm) (chartAt E z z)).ker := by
  rw [fderiv_comp_chartAt_symm]
  -- The two sides are the kernel of the same map, viewed as a subspace of the tangent space
  -- `TangentSpace 𝓘(𝕜, E) z` and of `E`; these are the same space by definition.
  rfl

/-- On a manifold modelled on its model space, a map into a normed space whose coordinate
expression in a chart of the `C¹` maximal atlas is differentiable at a coordinate is manifold
differentiable at the corresponding point. -/
theorem mdifferentiableAt_of_differentiableAt_comp_symm {g : N → F} {e : OpenPartialHomeomorph N E}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N) {w : E} (hw : w ∈ e.target)
    (hg : DifferentiableAt 𝕜 (g ∘ e.symm) w) :
    MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) g (e.symm w) := by
  rw [← e.right_inv hw] at hg
  refine (hg.mdifferentiableAt.comp _
    (mdifferentiableAt_of_mem_maximalAtlas he (e.map_target hw))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (e.map_target hw)] with y hy
  simp only [Function.comp_apply, e.left_inv hy]

section ProductCharts

open Filter

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace 𝕜 K]
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace F N']
  {P : Type*} [TopologicalSpace P] [ChartedSpace K P]

/-- The representative of a map differentiable near a point in maximal-atlas product charts is
Fréchet differentiable near the corresponding model-space point. -/
theorem eventually_differentiableAt_chart_comp_of_eventually_mdifferentiableAt
    {G : N × N' → P} {u : N × N'}
    {e : OpenPartialHomeomorph N E} {d : OpenPartialHomeomorph N' F}
    {c : OpenPartialHomeomorph P K}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(𝕜, F) 1 N')
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, K) 1 P)
    (hu : u.1 ∈ e.source) (hv : u.2 ∈ d.source) (hw : G u ∈ c.source)
    (hG : ∀ᶠ q in 𝓝 u, MDifferentiableAt (𝓘(𝕜, E).prod 𝓘(𝕜, F)) 𝓘(𝕜, K) G q) :
    ∀ᶠ q in 𝓝 (e u.1, d u.2),
      DifferentiableAt 𝕜 (fun q : E × F ↦ c (G (e.symm q.1, d.symm q.2))) q := by
  have hback : Tendsto (fun q : E × F ↦ (e.symm q.1, d.symm q.2))
      (𝓝 (e u.1, d u.2)) (𝓝 u) :=
    (e.tendsto_symm hu).prodMap_nhds (d.tendsto_symm hv)
  have hgc : ContinuousAt G u := hG.self_of_nhds.continuousAt
  filter_upwards [(continuous_fst.tendsto (e u.1, d u.2)).eventually
    (e.open_target.mem_nhds (e.map_source hu)),
    (continuous_snd.tendsto (e u.1, d u.2)).eventually
      (d.open_target.mem_nhds (d.map_source hv)),
    hback.eventually hG,
    (hgc.tendsto.comp hback).eventually (c.open_source.mem_nhds hw)] with q hqe hqd hqG hqc
  have hq := (mdifferentiableAt_of_mem_maximalAtlas hc hqc).comp q
    (hqG.comp q
      (((mdifferentiableAt_symm_of_mem_maximalAtlas he hqe).comp q mdifferentiableAt_fst).prodMk
        ((mdifferentiableAt_symm_of_mem_maximalAtlas hd hqd).comp q mdifferentiableAt_snd)))
  apply mdifferentiableAt_iff_differentiableAt.1
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact hq

/-- Pulling a map differentiable near a model-space point back through maximal-atlas product
charts gives a map differentiable near the original point, provided its value lies in the target
of the output chart. -/
theorem eventually_mdifferentiableAt_chart_symm_comp_of_eventually_differentiableAt
    {φ : E × K → F} {u : N × P}
    {e : OpenPartialHomeomorph N E} {d : OpenPartialHomeomorph N' F}
    {c : OpenPartialHomeomorph P K}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(𝕜, E) 1 N)
    (hd : d ∈ IsManifold.maximalAtlas 𝓘(𝕜, F) 1 N')
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(𝕜, K) 1 P)
    (hu : u.1 ∈ e.source) (hw : u.2 ∈ c.source)
    (hφ : ∀ᶠ q in 𝓝 (e u.1, c u.2), DifferentiableAt 𝕜 φ q)
    (ht : φ (e u.1, c u.2) ∈ d.target) :
    ∀ᶠ p in 𝓝 u, MDifferentiableAt (𝓘(𝕜, E).prod 𝓘(𝕜, K)) 𝓘(𝕜, F)
      (fun p : N × P ↦ d.symm (φ (e p.1, c p.2))) p := by
  have hfront : Tendsto (fun p : N × P ↦ (e p.1, c p.2))
      (𝓝 u) (𝓝 (e u.1, c u.2)) :=
    (e.continuousAt hu).prodMap_nhds (c.continuousAt hw)
  have htarget := (hφ.self_of_nhds.continuousAt.tendsto.comp hfront).eventually
    (d.open_target.mem_nhds ht)
  filter_upwards [hfront.eventually hφ, htarget,
    (continuous_fst.tendsto u).eventually (e.open_source.mem_nhds hu),
    (continuous_snd.tendsto u).eventually (c.open_source.mem_nhds hw)]
    with p hp hpt hpe hpc
  exact (mdifferentiableAt_symm_of_mem_maximalAtlas hd hpt).comp p
    (hp.mdifferentiableAt.comp p
      ((mdifferentiableAt_prod_module_iff _).2
        ⟨(mdifferentiableAt_of_mem_maximalAtlas he hpe).comp p mdifferentiableAt_fst,
          (mdifferentiableAt_of_mem_maximalAtlas hc hpc).comp p mdifferentiableAt_snd⟩))

end ProductCharts

end TauCeti

end SelfModel

/-! ### Preferred charts of a composite charted space -/

section CompositeCharts

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  {N : Type*} [TopologicalSpace N] [ChartedSpace X N]

/-- For the composite charts `ChartedSpace.comp H X N` of a space charted over a charted space `X`,
the preferred `X`-valued chart at `x`, read in the composite chart at `x` and the chart of `X` at
its image, is eventually the identity near `extChartAt I x x` within the model range `range I`. -/
theorem writtenInExtChartAt_chartAt_comp_eventuallyEq (x : N) :
    letI := ChartedSpace.comp H X N
    writtenInExtChartAt I I x (chartAt X x) =ᶠ[𝓝[range I] extChartAt I x x] id := by
  let := ChartedSpace.comp H X N
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with y hy
  exact writtenInExtChartAt_chartAt_comp x hy

/-- For the composite charts `ChartedSpace.comp H X N`, the preferred `X`-valued chart at `x` has
the identity as its manifold derivative at `x`. -/
theorem hasMFDerivAt_chartAt_comp (x : N) :
    letI := ChartedSpace.comp H X N
    HasMFDerivAt I I (chartAt X x) x (ContinuousLinearMap.id 𝕜 (TangentSpace I x)) := by
  let := ChartedSpace.comp H X N
  exact ⟨(chartAt X x).continuousAt (mem_chart_source X x),
    (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq
      (writtenInExtChartAt_chartAt_comp_eventuallyEq x)
      (writtenInExtChartAt_chartAt_comp x (mem_extChartAt_target x))⟩

/-- For the composite charts `ChartedSpace.comp H X N`, the preferred `X`-valued chart at `x` is
`C^n` at `x`, for every `n`. -/
theorem contMDiffAt_chartAt_comp {n : WithTop ℕ∞} (x : N) :
    letI := ChartedSpace.comp H X N
    ContMDiffAt I I n (chartAt X x) x := by
  let := ChartedSpace.comp H X N
  exact contMDiffAt_iff.2 ⟨(chartAt X x).continuousAt (mem_chart_source X x),
    contDiffWithinAt_id.congr_of_eventuallyEq (writtenInExtChartAt_chartAt_comp_eventuallyEq x)
      (writtenInExtChartAt_chartAt_comp x (mem_extChartAt_target x))⟩

end TauCeti

end CompositeCharts

/-! ### The derivative along the scalar factor of `M × 𝕜` -/

section TimeDerivative

open Filter

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M × 𝕜 → F}

namespace TauCeti

/-- **The derivative along `𝕜` in coordinates.** At the chart image of a point `(x, s)` with `x` in
the source of `extChartAt I z.1`, if the preferred-chart coordinate expression of `f : M × 𝕜 → F`
at `z` is Fréchet differentiable at `(extChartAt I z.1 x, s)`, then its Fréchet derivative there
in the direction `(0, 1)` is the derivative of the slice `s' ↦ f (x, s')` at `s`. -/
theorem fderiv_comp_extChartAt_symm_apply_zero_one {z : M × 𝕜} {x : M} {s : 𝕜}
    (hx : x ∈ (extChartAt I z.1).source)
    (hf : DifferentiableAt 𝕜 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z).symm) (extChartAt I z.1 x, s)) :
    fderiv 𝕜 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z).symm) (extChartAt I z.1 x, s) (0, 1) =
      deriv (fun s' ↦ f (x, s')) s := by
  have h : HasDerivAt (fun s' : 𝕜 ↦ (extChartAt I z.1 x, s')) ((0 : E), (1 : 𝕜)) s :=
    HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
  rw [← comp_extChartAt_symm_prodMk_left z hx]
  exact ((hf.hasFDerivAt.comp_hasDerivAt s h).deriv).symm

/-- **The derivative along `𝕜` near a point, in coordinates.** If the preferred-chart coordinate
expression of `f : M × 𝕜 → F` at `z₀` is `C¹` (`ContDiffAt 𝕜 1`) on the ambient model space at
`(extChartAt I z₀.1 z₀.1, z₀.2)`, then near `z₀` the derivative of `f` along `𝕜` at `(x, t)` is
the Fréchet derivative of that coordinate expression in the direction `(0, 1)` at the chart image
`(extChartAt I z₀.1 x, t)`. -/
theorem deriv_prodMk_eventuallyEq_fderiv {z₀ : M × 𝕜}
    (hf : ContDiffAt 𝕜 1 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z₀).symm)
      (extChartAt I z₀.1 z₀.1, z₀.2)) :
    (fun z : M × 𝕜 ↦ deriv (fun s ↦ f (z.1, s)) z.2) =ᶠ[𝓝 z₀]
      fun z ↦ fderiv 𝕜 (f ∘ (extChartAt (I.prod 𝓘(𝕜)) z₀).symm)
        (extChartAt I z₀.1 z.1, z.2) (0, 1) := by
  have hφ : ContinuousAt (fun z : M × 𝕜 ↦ (extChartAt I z₀.1 z.1, z.2)) z₀ :=
    ((continuousAt_extChartAt z₀.1).comp continuousAt_fst).prodMk continuousAt_snd
  filter_upwards [continuousAt_fst.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) z₀.1),
    hφ.eventually (hf.eventually (by simp))] with z hz hzG
  exact (fderiv_comp_extChartAt_symm_apply_zero_one hz (hzG.differentiableAt one_ne_zero)).symm

end TauCeti

variable [I.Boundaryless]

/-- **The derivative along `𝕜` of a `C^(n + 1)` function on `M × 𝕜` is `C^n`.** On a boundaryless
manifold `M`, the map `(x, t) ↦ ∂ₜ f (x, t)` is `C^n`; near each point it is the derivative of the
coordinate expression of `f` in the direction of the last factor, which is unchanged by the charts.
-/
theorem ContMDiff.contMDiff_deriv_prodMk {n : WithTop ℕ∞}
    (hf : ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) (n + 1) f) :
    ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) n fun z : M × 𝕜 ↦ deriv (fun s ↦ f (z.1, s)) z.2 := by
  intro z₀
  set G := f ∘ (extChartAt (I.prod 𝓘(𝕜)) z₀).symm with hG
  have hG₀ : ContDiffAt 𝕜 (n + 1) G (extChartAt I z₀.1 z₀.1, z₀.2) := by
    simpa [hG, TauCeti.extChartAt_prod_modelSpace_apply] using
      TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.1 (hf z₀)
  -- The chart image `(φ x, t)` of `(x, t)` depends smoothly on `(x, t)` near `z₀`.
  have hφ : ContMDiffAt (I.prod 𝓘(𝕜)) 𝓘(𝕜, E × 𝕜) n
      (fun z : M × 𝕜 ↦ (extChartAt I z₀.1 z.1, z.2)) z₀ :=
    (contMDiffAt_extChartAt.comp z₀ contMDiffAt_fst).prodMk_space contMDiffAt_snd
  refine ContMDiffAt.congr_of_eventuallyEq ?_
    (TauCeti.deriv_prodMk_eventuallyEq_fderiv (hG₀.of_le le_add_self))
  exact ((hG₀.fderiv_right le_rfl).clm_apply contDiffAt_const).contMDiffAt.comp z₀ hφ

/-- **The derivative along `𝕜` of a `C¹` function on `M × 𝕜` is continuous.** On a boundaryless
manifold `M`, the map `(x, t) ↦ ∂ₜ f (x, t)` is continuous; near each point it is the derivative of
the coordinate expression of `f` in the direction of the last factor, which is unchanged by the
charts. -/
theorem ContMDiff.continuous_deriv_prodMk (hf : ContMDiff (I.prod 𝓘(𝕜)) 𝓘(𝕜, F) 1 f) :
    Continuous fun z : M × 𝕜 ↦ deriv (fun s ↦ f (z.1, s)) z.2 :=
  (hf.contMDiff_deriv_prodMk (n := 0)).continuous

end TimeDerivative

end NontriviallyNormedField

/-! ### Strict differentiability over `ℝ` or `ℂ` -/

section RCLike

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- A map out of a manifold without boundary that is `C¹` at `y`, read in the extended charts at
`y` and at `f y`, has a strict derivative at the image of `y`. -/
theorem ContMDiffAt.hasStrictFDerivAt_extChartAt_conj {f : M → M'} {y : M}
    (hf : ContMDiffAt I I' 1 f y) :
    HasStrictFDerivAt (extChartAt I' (f y) ∘ f ∘ (extChartAt I y).symm)
      (fderiv 𝕜 (extChartAt I' (f y) ∘ f ∘ (extChartAt I y).symm) (extChartAt I y y))
      (extChartAt I y y) := hf.contDiffAt_writtenInExtChartAt.hasStrictFDerivAt_fderiv one_ne_zero

end RCLike
