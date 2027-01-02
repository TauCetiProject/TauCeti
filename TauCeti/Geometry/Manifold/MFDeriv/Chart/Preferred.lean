/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.Topology.Algebra.Module.Determinant
public import TauCeti.Geometry.Manifold.ExtChartAt
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
import TauCeti.Geometry.Manifold.MFDeriv.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Differentiability in preferred charts and charts of the maximal atlas

For a map into a normed space on a boundaryless manifold, the coordinate expression in the
preferred extended chart at `x` is an honest function on the model space, `C^n` or differentiable
whenever `f` is, and its Fréchet derivative at the chart image of `x` is the vector-valued
manifold derivative `mvfderiv I f x`. This is how critical points defined through the preferred
chart, as in Morse theory, are identified with the zeros of `mvfderiv`.

## Main results

* **Preferred charts without atlas smoothness**:
  - `ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq` and
    `TauCeti.Manifold.hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target`: infer `HasMFDerivAt`
    from local linearity or a Fréchet derivative on the chart target (including corners).
  - `ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eqOn_id`: a map reading as the identity on
    the target of the preferred chart has the identity as derivative.
  - `ContDiffAt.contMDiffAt_extChartAt_symm_comp_extChartAt` and
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint`: transfer `C^n` regularity
    between model spaces and manifolds (into a boundaryless target, or at an interior point).
  - `TauCeti.Manifold.mdifferentiableAt_iff_of_chartAt_eq` and
    `TauCeti.Manifold.mfderiv_eq_of_chartAt_eq`: differentiability and `mfderiv` at a point depend
    only on its preferred chart.
  - `TauCeti.hasMFDerivAt_extChartAt_self`, `TauCeti.mfderiv_extChartAt_eq_id`, and
    `TauCeti.hasMFDerivAt_extChartAt_symm_self`: the preferred extended chart (and, without
    boundary, its inverse) has the identity as its derivative at its centre.
  - `TauCeti.injective_mfderiv_of_eventuallyEq_comp_extChartAt`: a map agreeing near `x` with
    `g ∘ extChartAt I x` has injective differential at `x` when `g` does at the chart image of `x`.
  - `TauCeti.mfderiv_extChartAt_comp_self` and `TauCeti.mvfderiv_extChartAt_comp_apply_self`: hence
    a map read in the preferred chart at the image of `x` has derivative `mfderiv` at `x`.
  - `HasMFDerivAt.hasFDerivAt_extChartAt_comp_of_eq`: a map from a normed space, read in the
    extended chart centred at its value, has its manifold derivative as ordinary derivative.
  - `TauCeti.writtenInExtChartAt_self_eq` and `MDifferentiableAt.mfderiv_eq_fderivWithin_self`: a
    map of model spaces reads in charts as `I' ∘ g ∘ I.symm`, with `mfderiv` its derivative on
    `range I`.
  - `MDifferentiableAt.mfderiv_eq_mfderivWithin_comp_extChartAt_symm`: `mfderiv` at `x` is the
    derivative on `range I` of the map read through the inverse extended chart at `x`.
  - `ContMDiffOn.exists_contDiffOn_writtenInExtChartAt`: a map `C^n` on a neighbourhood of an
    interior point is `C^n` in the preferred extended charts on an open neighbourhood of the chart
    image of the point, with derivative there its manifold derivative.
* **Charts of the maximal atlas**:
  - `TauCeti.mdifferentiable_of_mem_maximalAtlas` and `TauCeti.isInvertible_mvfderiv_extend`:
    differentiability and invertibility of the differential for charts of the `C¹` maximal atlas,
    with `TauCeti.isInvertible_mvfderiv_extChartAt` for the preferred charts.
  - `ModelWithCorners.det_fderiv_extendCoordChange_ne_zero`,
    `OpenPartialHomeomorph.mdifferentiableAt_extend_symm_of_mem_interior`,
    `OpenPartialHomeomorph.mfderivWithin_extend_symm_of_mem_interior`, and
    `OpenPartialHomeomorph.contDiffOn_extend_comp`: nonvanishing Jacobian determinant, interior
    differentiability, and `C^n` coordinate-expression regularity on chart overlaps.
  - `OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add`: composing the inverse chart
    with an affine map of derivative `dψ ∘ P` through the chart of `x` recovers derivative `P`.
* **Boundaryless manifolds**:
  - `ContMDiffAt.contDiffAt_writtenInExtChartAt`,
    `MDifferentiableAt.differentiableAt_writtenInExtChartAt`,
    `MDifferentiableAt.mfderiv_eq_fderiv_extChartAt_conj`,
    `MDifferentiableAt.fderiv_writtenInExtChartAt`, and
    `MDifferentiableAt.tangentSpaceCastModel_mfderiv_apply`: regularity and derivative formulas
    for maps between manifolds in preferred extended charts, with product-chart forms
    `ContMDiffAt.contDiffAt_comp_prod_extChartAt_symm`,
    `ContMDiffAt.contDiffAt_extChartAt_comp_prod_extChartAt_symm` and
    `MDifferentiableAt.differentiableAt_comp_prod_extChartAt_symm`.
  - `ContinuousAt.writtenInExtChartAt_comp`: near the chart coordinate of `x`, the coordinate
    expression of a composite is the composite of the coordinate expressions.
  - `TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm`,
    `TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm`,
    `TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extend_symm`,
    `MDifferentiableAt.differentiableAt_comp_extChartAt_symm_of_mem_source`,
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm`,
    `ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target`,
    `MDifferentiableAt.differentiableAt_comp_extChartAt_symm`,
    `HasMFDerivAt.hasFDerivAt_comp_extChartAt_symm`, and
    `TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm`: `C^n`,
    differentiability and derivative transfers for maps into a normed space in preferred or
    maximal-atlas charts.
  - `TauCeti.mvfderiv_eq_fderiv_comp_extChartAt_symm`,
    `TauCeti.mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm`,
    `TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero`,
    `TauCeti.mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero`,
    `TauCeti.mvfderiv_comp_tangentSpaceCastModel_symm`,
    `TauCeti.mvfderiv_apply_eq_fderiv_comp_extChartAt_symm`,
    `TauCeti.range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm`, and
    `TauCeti.injective_fderiv_comp_extChartAt_symm_iff`: identify `mvfderiv` with the Fréchet
    derivative of the coordinate expression and transfer zeros, range, and injectivity.
  - `MDifferentiableAt.hasFDerivAt_comp_comp_extChartAt_symm` and
    `MDifferentiableAt.mfderiv_comp_eq_fderiv_comp_fderiv_extChartAt`: the chain rule for a map of
    manifolds followed by a map into a normed space, factored through an extended chart of the
    middle manifold, at any point of the charts and for `mfderiv` at their centres.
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

/-! ### Preferred charts without atlas smoothness assumptions -/

/-- A continuous map whose preferred coordinate expression agrees locally with a continuous
linear map has that manifold derivative. The equality is only required within the source model. -/
theorem ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq
    {f : M → M'} {x : M} (hf : ContinuousAt f x) (L : E →L[𝕜] E')
    (hL : writtenInExtChartAt I I' x f =ᶠ[𝓝[range I] (extChartAt I x x)] L) :
    HasMFDerivAt I I' f x L := by
  refine ⟨hf, ?_⟩
  have hd := L.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hL
    (hL.eq_of_nhdsWithin ⟨chartAt H x x, rfl⟩)
  -- `HasMFDerivAt` conjugates by the tangent-to-model casts, which are the identity on model
  -- vectors, so identify the continuous linear maps pointwise once.
  convert hd using 1
  ext v
  rfl

/-- A continuous map between manifolds with the same model whose preferred coordinate expression at
`x` is the identity on the target of the preferred chart at `x` has the identity of the model space
as manifold derivative at `x`. -/
theorem ContinuousAt.hasMFDerivAt_of_writtenInExtChartAt_eqOn_id {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] {f : M → N} {x : M} (hf : ContinuousAt f x)
    (h : EqOn (writtenInExtChartAt I I x f) id (extChartAt I x).target) :
    HasMFDerivAt I I f x (ContinuousLinearMap.id 𝕜 E) :=
  hf.hasMFDerivAt_of_writtenInExtChartAt_eventuallyEq _
    (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin x) h)

/-- A map `g` between model spaces which is `C^n` at the chart image of `x` and sends it to the
chart image of `y` gives, read back through the extended charts at `x` and `y`, a map `M → M'`
which is `C^n` at `x`. The target model must be boundaryless, so that `g` stays in the chart
target near the chart image of `x`. -/
theorem ContDiffAt.contMDiffAt_extChartAt_symm_comp_extChartAt [I'.Boundaryless]
    {n : WithTop ℕ∞} {g : E → E'} {x : M} {y : M'} (hg : ContDiffAt 𝕜 n g (extChartAt I x x))
    (hgx : g (extChartAt I x x) = extChartAt I' y y) :
    ContMDiffAt I I' n (fun z ↦ (extChartAt I' y).symm (g (extChartAt I x z))) x := by
  have hy : (extChartAt I' y).symm (g (extChartAt I x x)) = y := by rw [hgx, extChartAt_to_inv]
  have htarget : ∀ᶠ w in 𝓝 (extChartAt I x x), g w ∈ (extChartAt I' y).target :=
    hg.continuousAt.preimage_mem_nhds (hgx ▸ extChartAt_target_mem_nhds y)
  rw [contMDiffAt_iff, hy]
  refine ⟨ContinuousAt.comp_of_eq (continuousAt_extChartAt_symm y)
    (hg.continuousAt.comp (continuousAt_extChartAt x)) hgx, ?_⟩
  refine hg.contDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ (mem_range_self _)
  filter_upwards [nhdsWithin_le_nhds htarget, extChartAt_target_mem_nhdsWithin x] with w hw hw'
  simp only [Function.comp_apply, (extChartAt I x).right_inv hw', (extChartAt I' y).right_inv hw]

/-- At an interior point `x`, a map into a normed space which is `C^n` at `x` has a `C^n`
coordinate expression in the preferred extended chart at `x`. This is the interior-point
counterpart of `ContMDiffAt.contDiffAt_comp_extChartAt_symm`, which assumes a boundaryless
manifold. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_isInteriorPoint
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M} {n : WithTop ℕ∞}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) (hx : I.IsInteriorPoint x) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  -- At an interior point the range of `I` is a neighbourhood of the chart image of `x`.
  contMDiffAt_iff_contDiffAt.mp
    ((contMDiffAt_iff_source.mp hf).contMDiffAt (mem_interior_iff_mem_nhds.mp hx))

namespace TauCeti.Manifold

omit [ChartedSpace H M] in
/-- The preferred chart at a point determines manifold differentiability there, independently of
the rest of the atlas. -/
theorem mdifferentiableAt_iff_of_chartAt_eq {c c' : ChartedSpace H M} (f : M → M') (x : M)
    (h : c.chartAt x = c'.chartAt x) :
    (letI := c; MDifferentiableAt I I' f x) ↔ (letI := c'; MDifferentiableAt I I' f x) := by
  simp only [mdifferentiableAt_iff, writtenInExtChartAt, extChartAt, chartAt, h]

omit [ChartedSpace H M] in
/-- Changing the source atlas while retaining its preferred chart at a point preserves the manifold
derivative there for maps to any charted target. -/
theorem mfderiv_eq_of_chartAt_eq {c c' : ChartedSpace H M} (f : M → M') (x : M)
    (h : c.chartAt x = c'.chartAt x) :
    (letI := c; mfderiv I I' f x) = (letI := c'; mfderiv I I' f x) := by
  have hd := mdifferentiableAt_iff_of_chartAt_eq (I := I) (I' := I') f x h
  let _ : ChartedSpace H M := c
  by_cases hf : (letI := c; MDifferentiableAt I I' f x)
  · have hleft : (letI := c; mfderiv I I' f x) = _ := hf.mfderiv
    let _ : ChartedSpace H M := c'
    have hright : (letI := c'; mfderiv I I' f x) = _ := (hd.mp hf).mfderiv
    apply hleft.trans
    apply Eq.trans ?_ hright.symm
    simp only [writtenInExtChartAt, extChartAt, chartAt, h]
    -- The tangent-space implementation casts are independent of the chosen atlas.
    rfl
  · have hleft : (letI := c; mfderiv I I' f x) = 0 := mfderiv_zero_of_not_mdifferentiableAt hf
    let _ : ChartedSpace H M := c'
    exact hleft.trans (mfderiv_zero_of_not_mdifferentiableAt (hd.not.mp hf)).symm

/-- **Manifold derivatives from derivatives on the chart target.** If the expression of `f` in the
extended charts at `x` and `f x` agrees on the chart target with a map `φ` between the model
spaces that has derivative `f'` within that target at the chart image `p` of `x`, and `f` is
continuous at `x`, then `f'` is the manifold derivative of `f` at `x`. The chart target is a
neighbourhood of `p` within the range of the model, so no boundaryless hypothesis is needed. -/
theorem hasMFDerivAt_of_hasFDerivWithinAt_extChartAt_target {f : M → M'} {x : M}
    {φ : E → E'} {f' : E →L[𝕜] E'} {p : E} (hp : extChartAt I x x = p) (hf : ContinuousAt f x)
    (hφ : HasFDerivWithinAt φ f' (extChartAt I x).target p)
    (heq : EqOn (writtenInExtChartAt I I' x f) φ (extChartAt I x).target) :
    HasMFDerivAt I I' f x f' := by
  subst hp
  exact ⟨hf, (hasFDerivWithinAt_inter' (extChartAt_target_mem_nhdsWithin x)).1
    ((hφ.mono inter_subset_right).congr (fun _ hw ↦ heq hw.2) (heq (mem_extChartAt_target x)))⟩

end TauCeti.Manifold

namespace TauCeti

/-- The preferred extended chart at `x` has the identity as its manifold derivative at `x`. This
is `mfderiv_extChartAt_self` without any smoothness hypothesis on the atlas, in the form of a
`HasMFDerivAt` statement. -/
theorem hasMFDerivAt_extChartAt_self (x : M) :
    HasMFDerivAt I 𝓘(𝕜, E) (extChartAt I x) x (ContinuousLinearMap.id 𝕜 E) :=
  ⟨continuousAt_extChartAt x,
    (hasFDerivWithinAt_id (extChartAt I x x) (range I)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (extChartAt_target_mem_nhdsWithin x)
        fun _ h ↦ writtenInExtChartAt_extChartAt h)
      (writtenInExtChartAt_extChartAt (mem_extChartAt_target x))⟩

/-- The manifold derivative of the preferred extended chart at its centre is the identity, with no
smoothness hypothesis on the atlas. -/
theorem mfderiv_extChartAt_eq_id (x : M) :
    mfderiv I 𝓘(𝕜, E) (extChartAt I x) x = ContinuousLinearMap.id 𝕜 E :=
  (hasMFDerivAt_extChartAt_self x).mfderiv

/-- A map agreeing near `x` with `g ∘ φ`, for the extended chart `φ` at `x` and a map `g` on the
model space with injective differential at `φ x`, has injective differential at `x`: the
differential of `φ` at its own centre `x` is the identity, also when the charts of `M` are not
smoothly compatible. -/
theorem injective_mfderiv_of_eventuallyEq_comp_extChartAt {x : M} {f : M → M'} {g : E → M'}
    (hg : Function.Injective (mfderiv 𝓘(𝕜, E) I' g (extChartAt I x x)))
    (hev : f =ᶠ[𝓝 x] g ∘ extChartAt I x) : Function.Injective (mfderiv I I' f x) := by
  rw [hev.mfderiv_eq, ContinuousLinearMap.coe_comp]
  refine (tangentSpaceCast _ _ _).injective.comp (injective_mfderiv_comp hg ?_)
  rw [mfderiv_extChartAt_eq_id]
  exact Function.injective_id

/-- Read in the preferred extended chart at `f x`, a map `f` continuous at `x` has at `x` the
derivative `mfderiv I I' f x`, since the chart has the identity as derivative at its centre. Where
`f` is not differentiable, both derivatives are `0` by convention. The two derivatives take values
in the tangent spaces of `E'` and of `M'`; both of these are by definition the model space `E'`, and
the equation is one of maps `E →L[𝕜] E'`. There is no smoothness hypothesis on the atlases. -/
theorem mfderiv_extChartAt_comp_self {f : M → M'} {x : M} (hf : ContinuousAt f x) :
    (mfderiv I 𝓘(𝕜, E') (extChartAt I' (f x) ∘ f) x : E →L[𝕜] E') =
      (mfderiv I I' f x : E →L[𝕜] E') := by
  by_cases hd : MDifferentiableAt I I' f x
  · exact ((hasMFDerivAt_extChartAt_self (f x)).comp x hd.hasMFDerivAt).mfderiv.trans
      (ContinuousLinearMap.id_comp _)
  · -- As `f` is continuous at `x`, its expression in the chart is not differentiable either.
    have hd' : ¬ MDifferentiableAt I 𝓘(𝕜, E') (extChartAt I' (f x) ∘ f) x :=
      fun h ↦ hd (mdifferentiableAt_iff_target.2 ⟨hf, h⟩)
    exact (mfderiv_zero_of_not_mdifferentiableAt hd').trans
      (mfderiv_zero_of_not_mdifferentiableAt hd).symm

/-- At the centre `x`, the coordinate expression `extChartAt I' (f x) ∘ f` of a map `f`
continuous at `x` has derivative `mfderiv I I' f x`: the chart at `f x` has derivative `id`. -/
theorem mvfderiv_extChartAt_comp_apply_self {f : M → M'} {x : M}
    (hf : ContinuousAt f x) (v : TangentSpace I x) :
    mvfderiv I (extChartAt I' (f x) ∘ f) x v = mfderiv I I' f x v := by
  rw [mvfderiv, ContinuousLinearMap.comp_apply]
  -- `NormedSpace.fromTangentSpace` acts as the identity on `E'`.
  exact congrArg (fun T : E →L[𝕜] E' ↦ T v) (mfderiv_extChartAt_comp_self hf)

/-- Read in the extended chart centred at its value `α = Q z`, a manifold derivative `L` at `z` of
a map `Q` from a normed space is its ordinary derivative: that chart has derivative the identity at
its centre. There is no smoothness hypothesis on the atlas. -/
theorem _root_.HasMFDerivAt.hasFDerivAt_extChartAt_comp_of_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {Q : F → M} {z : F} {α : M} {L : F →L[𝕜] TangentSpace I (Q z)}
    (hQ : HasMFDerivAt 𝓘(𝕜, F) I Q z L) (hα : Q z = α) :
    HasFDerivAt (extChartAt I α ∘ Q) (L : F →L[𝕜] E) z := by
  subst hα
  exact (hasMFDerivAt_iff_hasFDerivAt.1
    ((hasMFDerivAt_extChartAt_self (Q z)).comp z hQ)).congr_fderiv (ContinuousLinearMap.id_comp _)

/-- On a boundaryless manifold, the inverse of the preferred extended chart at `x` has the identity
as its manifold derivative at the chart image `extChartAt I x x` of its centre. There is no
smoothness hypothesis on the atlas. -/
theorem hasMFDerivAt_extChartAt_symm_self [I.Boundaryless] (x : M) :
    HasMFDerivAt 𝓘(𝕜, E) I (extChartAt I x).symm (extChartAt I x x)
      (ContinuousLinearMap.id 𝕜 E) := by
  -- Read in the chart at `x`, the inverse chart is the identity on the chart target.
  refine ⟨(continuousOn_extChartAt_symm x).continuousAt (extChartAt_target_mem_nhds x), ?_⟩
  rw [writtenInExtChartAt, extChartAt_to_inv, extChartAt_model_space_eq_id]
  exact (hasFDerivWithinAt_id (extChartAt I x x) _).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (extChartAt_target_mem_nhds x))
      fun _ h ↦ (extChartAt I x).right_inv h)
    ((extChartAt I x).right_inv (mem_extChartAt_target x))

/-- A map between model spaces, read in their preferred extended charts at `z` and at `g z`, is the
map read through the models, `I' ∘ g ∘ I.symm`. -/
theorem writtenInExtChartAt_self_eq (g : H → H') (z : H) :
    writtenInExtChartAt I I' z g = I' ∘ g ∘ I.symm := rfl

/-! ### Charts of the maximal atlas -/

/-- `mdifferentiable_of_mem_atlas` for the maximal atlas: a chart of the `C^1` maximal atlas is
differentiable on its source, and its inverse on its target. -/
theorem mdifferentiable_of_mem_maximalAtlas {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) : e.MDifferentiable I I :=
  ⟨fun _ hy ↦ (mdifferentiableAt_of_mem_maximalAtlas he hy).mdifferentiableWithinAt,
    fun _ hz ↦ (mdifferentiableAt_symm_of_mem_maximalAtlas he hz).mdifferentiableWithinAt⟩

/-- The derivative of an extended chart of the `C¹` maximal atlas, read as a map into the model
space, is invertible at every point of the chart source. -/
theorem isInvertible_mvfderiv_extend {x : M} {e : OpenPartialHomeomorph M H}
    (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    (mvfderiv I (e.extend I) x).IsInvertible := by
  -- `mvfderiv` is `mfderiv` followed by `fromTangentSpace`; both factors are invertible.
  unfold mvfderiv
  exact ContinuousLinearMap.IsInvertible.comp ⟨NormedSpace.fromTangentSpace (e.extend I x), rfl⟩
    (isInvertible_mfderiv_extend he hx)

/-- The derivative of the preferred extended chart at `x₀`, read as a map into the model space, is
invertible at every point of the chart source. -/
theorem isInvertible_mvfderiv_extChartAt [IsManifold I 1 M] {x₀ x : M}
    (hx : x ∈ (extChartAt I x₀).source) : (mvfderiv I (extChartAt I x₀) x).IsInvertible := by
  rw [extChartAt_source] at hx
  rw [extChartAt]
  exact isInvertible_mvfderiv_extend (IsManifold.chart_mem_maximalAtlas x₀) hx

end TauCeti

/-- The manifold derivative at `z` of a map between model spaces, differentiable at `z`, is the
Fréchet derivative at `I z` within `range I` of `I' ∘ g ∘ I.symm`, the map read in the models. -/
theorem MDifferentiableAt.mfderiv_eq_fderivWithin_self {g : H → H'} {z : H}
    (hg : MDifferentiableAt I I' g z) :
    mfderiv I I' g z = fderivWithin 𝕜 (I' ∘ g ∘ I.symm) (range I) (I z) := by
  -- The tangent-space casts `tangentSpaceCastModel` are the identity maps of the model spaces.
  rw [hg.mfderiv, TauCeti.writtenInExtChartAt_self_eq, extChartAt_self_apply]; rfl

/-- The manifold derivative of `g : M → M'` at `x` is the manifold derivative, within `range I`, of
`g` read through the inverse of the extended chart at `x`. At a boundary point of `M` this reads
the derivative on the model half-space. -/
theorem MDifferentiableAt.mfderiv_eq_mfderivWithin_comp_extChartAt_symm [IsManifold I 1 M]
    {g : M → M'} {x : M} (hg : MDifferentiableAt I I' g x) :
    mfderiv I I' g x =
      mfderivWithin 𝓘(𝕜, E) I' (g ∘ (extChartAt I x).symm) (range I) (extChartAt I x x) := by
  have hg' : MDifferentiableWithinAt 𝓘(𝕜, E) I' (g ∘ (extChartAt I x).symm) (range I)
      (extChartAt I x x) :=
    MDifferentiableAt.comp_mdifferentiableWithinAt _ (by rwa [extChartAt_to_inv])
      (mdifferentiableWithinAt_extChartAt_symm (mem_extChartAt_target x))
  rw [hg.mfderiv, hg'.mfderivWithin, writtenInExtChartAt, writtenInExtChartAt,
    extChartAt_model_space_eq_id]
  simp only [PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id_eq, id_eq,
    modelWithCornersSelf_coe, range_id, inter_univ, Function.comp_apply, extChartAt_to_inv,
    CompTriple.comp_eq]
  -- The two sides differ only in the tangent-space casts `tangentSpaceCastModel` at the equal
  -- points `x` and `(extChartAt I x).symm (extChartAt I x x)`, which are identities by definition.
  rfl

/-- A map `g` which is `C^n` on a neighbourhood `s` of an interior point `x` is `C^n` in the
extended charts at `x` and at `g x` on an open neighbourhood `t` of the chart image of `x`, which
the inverse chart maps into `s` and, followed by `g`, into the chart source at `g x`. The
derivative of `g` read in these charts at the chart image of `x` is the manifold derivative of `g`
at `x`; where `g` is not differentiable, both are zero by convention. On a boundaryless manifold
every point is an interior point (`BoundarylessManifold.isInteriorPoint`). -/
theorem ContMDiffOn.exists_contDiffOn_writtenInExtChartAt {n : WithTop ℕ∞} [IsManifold I n M]
    [IsManifold I' n M'] {g : M → M'} {s : Set M} {x : M} (hg : ContMDiffOn I I' n g s)
    (hs : s ∈ 𝓝 x) (hx : I.IsInteriorPoint x) :
    ∃ t : Set E, IsOpen t ∧ extChartAt I x x ∈ t ∧
      t ⊆ (extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹' (s ∩ g ⁻¹' (extChartAt I' (g x)).source) ∧
      ContDiffOn 𝕜 n (writtenInExtChartAt I I' x g) t ∧
      fderiv 𝕜 (writtenInExtChartAt I I' x g) (extChartAt I x x) = mfderiv I I' g x := by
  -- Read `g` on an open `u ⊆ s` around `x`, at chart coordinates interior to the chart target.
  obtain ⟨u, hus, hu, hxu⟩ := mem_nhds_iff.mp hs
  have hgu := hg.mono hus
  refine ⟨interior (extChartAt I x).target ∩
      (extChartAt I x).symm ⁻¹' (u ∩ g ⁻¹' (extChartAt I' (g x)).source),
    ((continuousOn_extChartAt_symm x).mono interior_subset).isOpen_inter_preimage isOpen_interior
      (hgu.continuousOn.isOpen_inter_preimage hu (isOpen_extChartAt_source (g x))),
    ⟨ModelWithCorners.isInteriorPoint_iff.mp hx, by simp [hxu]⟩,
    fun _ hy ↦ ⟨interior_subset hy.1, hus hy.2.1, hy.2.2⟩,
    ((contMDiffOn_iff.mp hgu).2 x (g x)).mono fun _ hy ↦ ⟨interior_subset hy.1, hy.2⟩, ?_⟩
  by_cases hd : MDifferentiableAt I I' g x
  · -- At an interior point, the range of `I` is a neighbourhood of the chart image of `x`.
    rw [hd.mfderiv_abuse, fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hx)]
  · -- `g` is continuous at `x`, so its coordinate expression is not differentiable either.
    rw [mfderiv_zero_of_not_mdifferentiableAt hd]
    exact fderiv_zero_of_not_differentiableAt fun hw ↦ hd ((mdifferentiableAt_iff _ _).2
      ⟨(hg.contMDiffAt hs).continuousAt, hw.differentiableWithinAt⟩)

section MaximalAtlasExtend

open scoped ContDiff

/-- Nonvanishing Jacobian `det` of `φ.extend I ∘ (φ'.extend I).symm` on the overlap interior. -/
theorem ModelWithCorners.det_fderiv_extendCoordChange_ne_zero (I : ModelWithCorners 𝕜 E H)
    {n : ℕ∞ω} (hn : n ≠ 0) {φ' φ : OpenPartialHomeomorph M H}
    (hφ' : φ' ∈ IsManifold.maximalAtlas I n M) (hφ : φ ∈ IsManifold.maximalAtlas I n M)
    {w : E} (hw : w ∈ interior ((φ'.extend I).target ∩ (φ'.extend I).symm ⁻¹' φ.source)) :
    (fderiv 𝕜 (φ.extend I ∘ (φ'.extend I).symm) w).det ≠ 0 := by
  obtain ⟨L, hL⟩ := I.isInvertible_fderiv_extend_comp_extend_symm hn hφ' hφ hw
  rw [← hL]
  exact L.toLinearEquiv.isUnit_det'.ne_zero

/-- Differentiability of `(φ.extend I).symm` on `interior (φ.extend I).target` for `C^n` `φ`
(`n ≠ 0`). -/
theorem OpenPartialHomeomorph.mdifferentiableAt_extend_symm_of_mem_interior {n : ℕ∞ω} (hn : n ≠ 0)
    {φ : OpenPartialHomeomorph M H} (hφ : φ ∈ IsManifold.maximalAtlas I n M) {z : E}
    (hz : z ∈ interior (φ.extend I).target) :
    MDifferentiableAt 𝓘(𝕜, E) I (φ.extend I).symm z :=
  (((φ.extend_target' (I := I) ▸ contMDiffOn_extend_symm hφ) z (interior_subset hz)).contMDiffAt
    (mem_interior_iff_mem_nhds.1 hz)).mdifferentiableAt hn

/-- On `interior (φ.extend I).target`, `mfderivWithin` of `(φ.extend I).symm` equals `mfderiv`. -/
theorem OpenPartialHomeomorph.mfderivWithin_extend_symm_of_mem_interior
    (φ : OpenPartialHomeomorph M H) {z : E} (hz : z ∈ interior (φ.extend I).target) :
    mfderivWithin 𝓘(𝕜, E) I (φ.extend I).symm (range I) z =
      mfderiv 𝓘(𝕜, E) I (φ.extend I).symm z :=
  mfderivWithin_of_mem_nhds
    (Filter.mem_of_superset (mem_interior_iff_mem_nhds.1 hz) φ.extend_target_subset_range)

/-- In a boundaryless model, the inverse of an extended chart cancels its derivative in
an affine parametrization centered at the chart of `x`. -/
theorem OpenPartialHomeomorph.hasMFDerivAt_extend_symm_comp_add
    {𝕜 E H M C : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup C] [NormedSpace 𝕜 C]
    [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] (e : OpenPartialHomeomorph M H)
    (he : e ∈ IsManifold.maximalAtlas I 1 M) {x : M} (hx : x ∈ e.source) (P : C →L[𝕜] E) :
    HasMFDerivAt 𝓘(𝕜, C) I
      ((e.extend I).symm ∘ fun v ↦
        -- Addition is in the model space, not in the tangent-space type alias.
        e.extend I x + (show E from mfderiv I 𝓘(𝕜, E) (e.extend I) x (P v)))
      0 P := by
  let A : E →L[𝕜] E := mfderiv I 𝓘(𝕜, E) (e.extend I) x
  let a := A.comp P
  let g : C → E := fun v ↦ e.extend I x + a v
  have hg0 : g 0 = e.extend I x := by simp [g]
  have hg : HasMFDerivAt 𝓘(𝕜, C) 𝓘(𝕜, E) g 0 a :=
    (a.hasFDerivAt.const_add (e.extend I x) : HasFDerivAt g a 0).hasMFDerivAt
  have ht : e.extend I x ∈ (e.extend I).target := (e.extend I).map_source (by simpa using hx)
  have hd : MDifferentiableAt 𝓘(𝕜, E) I (e.extend I).symm (g 0) := by
    simpa only [hg0, I.range_eq_univ, mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_extend_symm he ht
  -- The tangent spaces in the inverse-chart identity are the model spaces.
  let D (z : E) : E →L[𝕜] E := mfderiv 𝓘(𝕜, E) I (e.extend I).symm z
  have hcomp : (D (e.extend I x)).comp A = ContinuousLinearMap.id 𝕜 E := by
    have h := mfderivWithin_extend_symm_comp_mfderiv_extend' he hx
    rw [I.range_eq_univ, mfderivWithin_univ] at h
    convert h using 1
    rfl
  have hda : (D (g 0)).comp a = P := by
    simp only [hg0, a, ← ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.id_comp]
  have hderiv : HasMFDerivAt 𝓘(𝕜, C) I ((e.extend I).symm ∘ g) 0 ((D (g 0)).comp a) :=
    hd.hasMFDerivAt.comp 0 hg
  have hP : HasMFDerivAt 𝓘(𝕜, C) I ((e.extend I).symm ∘ g) 0 P := hda ▸ hderiv
  exact hP

/-- `C^n` regularity of `ψ'.extend I' ∘ f ∘ (ψ.extend I).symm` on the chart overlap domain. -/
theorem OpenPartialHomeomorph.contDiffOn_extend_comp {n : ℕ∞ω}
    {ψ : OpenPartialHomeomorph M H} (hψ : ψ ∈ IsManifold.maximalAtlas I n M)
    {ψ' : OpenPartialHomeomorph M' H'} (hψ' : ψ' ∈ IsManifold.maximalAtlas I' n M')
    {f : M → M'} {t : Set M} (hf : ContMDiffOn I I' n f t) :
    ContDiffOn 𝕜 n (ψ'.extend I' ∘ f ∘ (ψ.extend I).symm)
      ((ψ.extend I).target ∩ (ψ.extend I).symm ⁻¹' (t ∩ f ⁻¹' ψ'.source)) :=
  contMDiffOn_iff_contDiffOn.1 ((ψ'.contMDiffOn_extend hψ').comp
    (hf.comp ((ψ.extend_target' (I := I) ▸ contMDiffOn_extend_symm hψ).mono inter_subset_left)
      fun _ hw ↦ hw.2.1) fun _ hw ↦ hw.2.2)

end MaximalAtlasExtend

/-! ### Maps on a boundaryless manifold -/

section Boundaryless

variable [I.Boundaryless]

/-- On a boundaryless source, a map between manifolds which is `C^n` at `x` has a `C^n` coordinate
expression in the extended charts at `x` and at `g x`. -/
theorem ContMDiffAt.contDiffAt_writtenInExtChartAt {n : WithTop ℕ∞} {g : M → M'} {x : M}
    (hg : ContMDiffAt I I' n g x) :
    ContDiffAt 𝕜 n (writtenInExtChartAt I I' x g) (extChartAt I x x) := by
  simpa only [writtenInExtChartAt, I.range_eq_univ, contDiffWithinAt_univ] using
    (contMDiffAt_iff.1 hg).2

/-- On a boundaryless source, a map between manifolds which is differentiable at `x` has a
differentiable coordinate expression in the extended charts at `x` and at `g x`. -/
theorem MDifferentiableAt.differentiableAt_writtenInExtChartAt {g : M → M'} {x : M}
    (hg : MDifferentiableAt I I' g x) :
    DifferentiableAt 𝕜 (writtenInExtChartAt I I' x g) (extChartAt I x x) := by
  simpa only [writtenInExtChartAt, I.range_eq_univ, differentiableWithinAt_univ] using
    ((mdifferentiableAt_iff _ _).1 hg).2

/-- On a product of boundaryless manifolds, a map into a manifold which is differentiable at
`(x, x')` has a differentiable coordinate expression in the preferred extended charts at `x` and
`x'` and at the image of `(x, x')`, at the pair of chart images. -/
theorem MDifferentiableAt.differentiableAt_comp_prod_extChartAt_symm [I'.Boundaryless]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace H'' M''] {g : M × M' → M''} {x : M} {x' : M'}
    (hg : MDifferentiableAt (I.prod I') I'' g (x, x')) :
    DifferentiableAt 𝕜
      (fun z : E × E' ↦ extChartAt I'' (g (x, x'))
        (g ((extChartAt I x).symm z.1, (extChartAt I' x').symm z.2)))
      (extChartAt I x x, extChartAt I' x' x') := by
  simpa only [writtenInExtChartAt, extChartAt_prod, PartialEquiv.prod_coe_symm,
    PartialEquiv.prod_coe, Function.comp_def] using hg.differentiableAt_writtenInExtChartAt

/-- On a product of boundaryless manifolds, a map into a manifold which is `C^n` at `(x, x')` has a
`C^n` coordinate expression in the preferred extended charts at `x` and `x'` and at the image of
`(x, x')`, at the pair of chart images. For a family of maps parametrized by the first factor, this
reads the family in fixed charts as a jointly `C^n` family of maps between model spaces. -/
theorem ContMDiffAt.contDiffAt_extChartAt_comp_prod_extChartAt_symm [I'.Boundaryless]
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners 𝕜 E'' H''} {M'' : Type*} [TopologicalSpace M'']
    [ChartedSpace H'' M''] {n : WithTop ℕ∞} {g : M × M' → M''} {x : M} {x' : M'}
    (hg : ContMDiffAt (I.prod I') I'' n g (x, x')) :
    ContDiffAt 𝕜 n
      (fun z : E × E' ↦ extChartAt I'' (g (x, x'))
        (g ((extChartAt I x).symm z.1, (extChartAt I' x').symm z.2)))
      (extChartAt I x x, extChartAt I' x' x') := by
  simpa only [writtenInExtChartAt, extChartAt_prod, PartialEquiv.prod_coe_symm,
    PartialEquiv.prod_coe, Function.comp_def] using hg.contDiffAt_writtenInExtChartAt

/-- On a boundaryless source, the coordinate expression of `g ∘ f` is the composite of the
coordinate expressions of `g` and `f` near the chart coordinate of `x`, when `f` is continuous at
`x`. -/
theorem ContinuousAt.writtenInExtChartAt_comp {E'' : Type*} [NormedAddCommGroup E'']
    [NormedSpace 𝕜 E''] {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {M'' : Type*} [TopologicalSpace M''] [ChartedSpace H'' M''] {f : M → M'} {g : M' → M''}
    {x : M} (hf : ContinuousAt f x) :
    writtenInExtChartAt I I'' x (g ∘ f) =ᶠ[𝓝 (extChartAt I x x)]
      writtenInExtChartAt I' I'' (f x) g ∘ writtenInExtChartAt I I' x f := by
  simpa only [preimage_univ, univ_inter, I.range_eq_univ, nhdsWithin_univ] using
    _root_.writtenInExtChartAt_comp (I := I) (I' := I') (I'' := I'') (s := univ) (g := g)
      hf.continuousWithinAt

/-- On a boundaryless manifold, the manifold derivative of `g : M → M'` at `x` is the Fréchet
derivative of `g` read in the extended charts at `x` and at `y = g x`, with the tangent spaces at
`x` and `g x` identified with the model spaces. Naming the image point `y` allows a self-map
fixing `x` to be read in the single chart at `x`. -/
theorem MDifferentiableAt.mfderiv_eq_fderiv_extChartAt_conj {g : M → M'} {x : M} {y : M'}
    (hg : MDifferentiableAt I I' g x) (hy : g x = y) :
    mfderiv I I' g x =
      fderiv 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  subst hy
  rw [hg.mfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  -- The tangent-space casts `tangentSpaceCastModel` are the identity maps of the model spaces.
  rfl

/-- On a boundaryless manifold, the Fréchet derivative at the chart centre of the coordinate
expression of `g` in the extended charts at `x` and at `g x` is the manifold derivative of `g`
at `x`. -/
theorem MDifferentiableAt.fderiv_writtenInExtChartAt {g : M → M'} {x : M}
    (hg : MDifferentiableAt I I' g x) :
    fderiv 𝕜 (writtenInExtChartAt I I' x g) (extChartAt I x x) = mfderiv I I' g x :=
  (hg.mfderiv_eq_fderiv_extChartAt_conj rfl).symm

/-- On a boundaryless source, the manifold derivative, transported to the model spaces by the
canonical tangent casts, is the Fréchet derivative of the preferred coordinate expression. -/
theorem MDifferentiableAt.tangentSpaceCastModel_mfderiv_apply {g : M → M'} {x : M}
    (hg : MDifferentiableAt I I' g x) (v : TangentSpace I x) :
    tangentSpaceCastModel I' (g x) (mfderiv I I' g x v) =
      fderiv 𝕜 (writtenInExtChartAt I I' x g) (extChartAt I x x)
        (tangentSpaceCastModel I x v) := by
  rw [hg.mfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]

section NormedTarget

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : M → F} {x : M}

namespace TauCeti

/-- On a boundaryless manifold, a map into a normed space is `C^n` at `x` exactly when its
coordinate expression in the preferred extended chart at `x` is `C^n` at the chart image of `x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞} :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔
      ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [contMDiffAt_iff_source, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- On a boundaryless manifold, a map into a normed space is `C^n` at `x` exactly when its
coordinate expression in a chart of the `C^n` maximal atlas containing `x` is `C^n` at the chart
image of `x`. -/
theorem contMDiffAt_iff_contDiffAt_comp_extend_symm {n : WithTop ℕ∞}
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I n M)
    (hx : x ∈ e.source) :
    ContMDiffAt I 𝓘(𝕜, F) n f x ↔ ContDiffAt 𝕜 n (f ∘ (e.extend I).symm) (e.extend I x) := by
  rw [← contMDiffWithinAt_univ, contMDiffWithinAt_iff_source_of_mem_maximalAtlas he hx,
    preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
    contMDiffWithinAt_univ, contMDiffAt_iff_contDiffAt]

/-- On a boundaryless manifold, a map into a normed space is differentiable at `x` exactly when its
coordinate expression in a chart of the `C¹` maximal atlas containing `x` is differentiable at the
chart image of `x`. -/
theorem mdifferentiableAt_iff_differentiableAt_comp_extend_symm
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    MDifferentiableAt I 𝓘(𝕜, F) f x ↔
      DifferentiableAt 𝕜 (f ∘ (e.extend I).symm) (e.extend I x) := by
  rw [← mdifferentiableWithinAt_univ, mdifferentiableWithinAt_iff_source_of_mem_maximalAtlas he hx,
    preimage_univ, univ_inter, ModelWithCorners.Boundaryless.range_eq_univ,
    mdifferentiableWithinAt_univ, mdifferentiableAt_iff_differentiableAt]

/-- On a boundaryless manifold, the differential of a map into a normed space vanishes exactly
when the derivative of its coordinate expression in a chart of the `C¹` maximal atlas containing
`x` vanishes at the chart image of `x`. Both sides are `0` when the map is not differentiable
at `x`. -/
theorem mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero
    {e : OpenPartialHomeomorph M H} (he : e ∈ IsManifold.maximalAtlas I 1 M) (hx : x ∈ e.source) :
    mvfderiv I f x = 0 ↔ fderiv 𝕜 (f ∘ (e.extend I).symm) (e.extend I x) = 0 := by
  have hiff := mdifferentiableAt_iff_differentiableAt_comp_extend_symm (f := f) he hx
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  swap
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf,
      fderiv_zero_of_not_differentiableAt (mt hiff.mpr hf), ContinuousLinearMap.comp_zero]
    exact iff_of_true rfl rfl
  have hg := hiff.mp hf
  have hfg : f =ᶠ[𝓝 x] (f ∘ (e.extend I).symm) ∘ e.extend I := by
    filter_upwards [e.open_source.mem_nhds hx] with y hy
    rw [Function.comp_apply, Function.comp_apply, (e.extend I).left_inv (by rwa [e.extend_source])]
  have hcomp : mvfderiv I f x = mvfderiv I ((f ∘ (e.extend I).symm) ∘ e.extend I) x := by
    simp only [mvfderiv, hfg.mfderiv_eq]
    -- The two sides differ only in the point indexing the tangent space of `F`, which is `F`.
    rfl
  obtain ⟨L, hL⟩ := isInvertible_mfderiv_extend he hx
  rw [hcomp, mvfderiv_comp_of_eq hg.mdifferentiableAt
    ((e.contMDiffAt_extend he hx).mdifferentiableAt one_ne_zero) rfl, mvfderiv_eq_fderiv, ← hL]
  -- `NormedSpace.fromTangentSpace` is definitionally the identity on `E`, and
  -- `TangentSpace 𝓘(𝕜, E) _` unfolds to `E`.
  exact ContinuousLinearMap.comp_continuousLinearEquiv_eq_zero_iff _ L

/-- On a boundaryless `C¹` manifold, the differential of a map into a normed space vanishes at a
point `y` of the source of the preferred extended chart at `x` exactly when the derivative of the
coordinate expression in that chart vanishes at the chart image of `y`. -/
theorem mvfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm_eq_zero [IsManifold I 1 M] {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    mvfderiv I f y = 0 ↔ fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y) = 0 :=
  -- `extChartAt I x` is by definition `(chartAt H x).extend I`.
  mvfderiv_eq_zero_iff_fderiv_comp_extend_symm_eq_zero (IsManifold.chart_mem_maximalAtlas x)
    (by rwa [extChartAt_source] at hy)

end TauCeti

/-- On a boundaryless manifold, a map into a normed space which is `C^n` at `x` has a `C^n`
coordinate expression in the preferred extended chart at `x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm {n : WithTop ℕ∞}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f x) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) (extChartAt I x x) :=
  TauCeti.contMDiffAt_iff_contDiffAt_comp_extChartAt_symm.mp hf

/-- On a boundaryless `C^n` manifold, a map into a normed space which is `C^n` at the preimage
`(extChartAt I x).symm w` of a point `w` of the chart target, read in the extended chart at `x`, is
`C^n` at `w`, not only at the chart image of `x`. -/
theorem ContMDiffAt.contDiffAt_comp_extChartAt_symm_of_mem_target {n : WithTop ℕ∞}
    [IsManifold I n M] {w : E} (hf : ContMDiffAt I 𝓘(𝕜, F) n f ((extChartAt I x).symm w))
    (hw : w ∈ (extChartAt I x).target) :
    ContDiffAt 𝕜 n (f ∘ (extChartAt I x).symm) w := by
  have hsrc := extChartAt_source I x ▸ (extChartAt I x).map_target hw
  have h := (TauCeti.contMDiffAt_iff_contDiffAt_comp_extend_symm
    (IsManifold.chart_mem_maximalAtlas x) hsrc).1 hf
  rwa [← extChartAt, (extChartAt I x).right_inv hw] at h

/-- On a boundaryless `C¹` manifold, a map into a normed space which is differentiable at a point
`y` of the source of the preferred extended chart at `x`, read in that chart, is differentiable at
the chart image of `y`, not only at the chart image of `x`. -/
theorem MDifferentiableAt.differentiableAt_comp_extChartAt_symm_of_mem_source [IsManifold I 1 M]
    {y : M} (hf : MDifferentiableAt I 𝓘(𝕜, F) f y) (hy : y ∈ (extChartAt I x).source) :
    DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y) :=
  -- `extChartAt I x` is by definition `(chartAt H x).extend I`.
  (TauCeti.mdifferentiableAt_iff_differentiableAt_comp_extend_symm
    (IsManifold.chart_mem_maximalAtlas x) (by rwa [extChartAt_source] at hy)).1 hf

/-- On a product of boundaryless manifolds, a map into a normed space which is `C^n` at `(x, x')`
has a `C^n` coordinate expression in the preferred extended charts at `x` and `x'`, at the pair of
chart images. -/
theorem ContMDiffAt.contDiffAt_comp_prod_extChartAt_symm [I'.Boundaryless]
    {n : WithTop ℕ∞} {g : M × M' → F} {x' : M'}
    (hg : ContMDiffAt (I.prod I') 𝓘(𝕜, F) n g (x, x')) :
    ContDiffAt 𝕜 n (fun z : E × E' ↦ g ((extChartAt I x).symm z.1, (extChartAt I' x').symm z.2))
      (extChartAt I x x, extChartAt I' x' x') := by
  simpa only [extChartAt_prod, PartialEquiv.prod_coe_symm, PartialEquiv.prod_coe,
    Function.comp_def] using hg.contDiffAt_comp_extChartAt_symm

/-- On a boundaryless manifold, a map into a normed space which is differentiable at `x` has a
differentiable coordinate expression in the preferred extended chart at `x`. -/
theorem MDifferentiableAt.differentiableAt_comp_extChartAt_symm
    (hf : MDifferentiableAt I 𝓘(𝕜, F) f x) :
    DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  simpa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ] using
    hf.mdifferentiableWithinAt.differentiableWithinAt_comp_extChartAt_symm (s := Set.univ)

/-- On a boundaryless manifold, a map into a normed space with derivative `f'` at `x`, read in the
preferred extended chart at `x`, has derivative `f'` at the chart image of `x`. -/
theorem HasMFDerivAt.hasFDerivAt_comp_extChartAt_symm {f' : E →L[𝕜] F}
    (hf : HasMFDerivAt I 𝓘(𝕜, F) f x f') :
    HasFDerivAt (f ∘ (extChartAt I x).symm) f' (extChartAt I x x) := by
  have h := hf.2
  rw [ModelWithCorners.Boundaryless.range_eq_univ, hasFDerivWithinAt_univ] at h
  -- The model chart of the normed target is the identity.
  exact h.congr_fderiv (by ext v; rfl)

namespace TauCeti

/-- On a boundaryless manifold, a map into a normed space is differentiable at `x` exactly when
its coordinate expression in the preferred extended chart is differentiable at the chart image
of `x`. -/
theorem mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm :
    MDifferentiableAt I 𝓘(𝕜, F) f x ↔
      DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  refine ⟨MDifferentiableAt.differentiableAt_comp_extChartAt_symm, fun h ↦ ?_⟩
  refine (mdifferentiableAt_iff _ _).2 ⟨?_, ?_⟩
  · -- Near `x`, the map is its coordinate expression composed with the chart.
    exact (h.continuousAt.comp (continuousAt_extChartAt x)).congr
      (comp_extChartAt_symm_comp_extChartAt_eventuallyEq f x)
  · rwa [ModelWithCorners.Boundaryless.range_eq_univ, differentiableWithinAt_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]

/-- On a boundaryless manifold, the vector-valued manifold derivative of a map into a normed space
is the Fréchet derivative of its coordinate expression in the preferred extended chart. Both sides
are `0` when the map is not differentiable at the point. -/
theorem mvfderiv_eq_fderiv_comp_extChartAt_symm :
    mvfderiv I f x = fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  by_cases hf : MDifferentiableAt I 𝓘(𝕜, F) f x
  · rw [hf.mvfderiv, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ,
      writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp]
  · rw [mvfderiv, mfderiv_zero_of_not_mdifferentiableAt hf, fderiv_zero_of_not_differentiableAt
      (mt mdifferentiableAt_iff_differentiableAt_comp_extChartAt_symm.mpr hf)]
    rfl

/-- On a boundaryless manifold, the differential of a map into a normed space vanishes at `x` if
and only if the Fréchet derivative of its coordinate expression in the preferred extended chart
vanishes at `extChartAt I x x`. Both sides are `0` when the map is not differentiable at the
point. -/
theorem mfderiv_eq_zero_iff_fderiv_comp_extChartAt_symm :
    mfderiv I 𝓘(𝕜, F) f x = 0 ↔
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) = 0 := by
  rw [← mvfderiv_eq_fderiv_comp_extChartAt_symm, mvfderiv]
  -- The tangent-space identification for the normed target acts by the identity.
  rfl

/-- On a boundaryless manifold, `mvfderiv I f x`, read on the model space `E`, agrees with the
Fréchet derivative of the preferred coordinate expression at `extChartAt I x x`, even without a
differentiability hypothesis (both vanish when `f` is not differentiable at `x`). -/
theorem mvfderiv_comp_tangentSpaceCastModel_symm (f : M → F) (x : M) :
    (mvfderiv I f x).comp ((tangentSpaceCastModel I x).symm : E →L[𝕜] TangentSpace I x) =
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  ext v
  -- `TangentSpace I x` is definitionally `E`, and `(tangentSpaceCastModel I x).symm` acts as
  -- the identity on `E`.
  exact DFunLike.congr_fun (mvfderiv_eq_fderiv_comp_extChartAt_symm (I := I)) v

/-- On a boundaryless manifold, `mvfderiv I f x` evaluated on `v` equals the Fréchet derivative of
the preferred coordinate expression evaluated on `tangentSpaceCastModel I x v`, without any
differentiability assumption. -/
theorem mvfderiv_apply_eq_fderiv_comp_extChartAt_symm (f : M → F) (x : M)
    (v : TangentSpace I x) :
    mvfderiv I f x v =
      fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x) (tangentSpaceCastModel I x v) := by
  rw [← mvfderiv_comp_tangentSpaceCastModel_symm, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]

/-- On a boundaryless manifold, the range of `mvfderiv I f x` equals the range of the Fréchet
derivative of the preferred coordinate expression at `extChartAt I x x`. -/
theorem range_mvfderiv_eq_range_fderiv_comp_extChartAt_symm (f : M → F) (x : M) :
    (mvfderiv I f x).range = (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x)).range := by
  rw [← mvfderiv_comp_tangentSpaceCastModel_symm, ContinuousLinearMap.toLinearMap_comp,
    LinearMap.range_comp_of_range_eq_top]
  exact LinearMap.range_eq_top.mpr (tangentSpaceCastModel I x).symm.surjective

/-- On a boundaryless manifold, injectivity of `mvfderiv I f x` is equivalent to injectivity of the
Fréchet derivative of the preferred coordinate expression at `extChartAt I x x`. -/
theorem injective_fderiv_comp_extChartAt_symm_iff :
    Function.Injective (fderiv 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x x)) ↔
      Function.Injective (mvfderiv I f x) := by
  rw [← mvfderiv_comp_tangentSpaceCastModel_symm, ContinuousLinearMap.coe_comp,
    ContinuousLinearEquiv.coe_coe]
  refine ⟨fun h u w huw ↦ ?_, fun h ↦ h.comp (tangentSpaceCastModel I x).symm.injective⟩
  exact (tangentSpaceCastModel I x).injective (h (by simpa using huw))

end TauCeti

/-- **The chain rule in preferred charts.** Let `g : M → M'` be differentiable at the point
`(extChartAt I x).symm z` of the source of the extended chart at `x`, whose image under `g` lies in
the source of the extended chart at `y`, and let `f` be a map from `M'` to a normed space whose
coordinate expression in the chart at `y` is differentiable at that image. Then `f ∘ g`, read in the
chart at `x`, has at `z` the composite of the derivatives of the coordinate expressions of `f` and
of `g` as derivative. The points need not be the centres of the charts. -/
theorem MDifferentiableAt.hasFDerivAt_comp_comp_extChartAt_symm [IsManifold I 1 M]
    [IsManifold I' 1 M'] {g : M → M'} {f : M' → F} {x : M} {y : M'} {z : E}
    (hg : MDifferentiableAt I I' g ((extChartAt I x).symm z)) (hz : z ∈ (extChartAt I x).target)
    (hy : g ((extChartAt I x).symm z) ∈ (extChartAt I' y).source)
    (hf : DifferentiableAt 𝕜 (f ∘ (extChartAt I' y).symm)
      (extChartAt I' y (g ((extChartAt I x).symm z)))) :
    HasFDerivAt (f ∘ g ∘ (extChartAt I x).symm)
      (fderiv 𝕜 (f ∘ (extChartAt I' y).symm) (extChartAt I' y (g ((extChartAt I x).symm z))) ∘L
        fderiv 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) z) z := by
  have hψ : MDifferentiableAt I' 𝓘(𝕜, E') (extChartAt I' y) (g ((extChartAt I x).symm z)) :=
    mdifferentiableAt_extChartAt (by rwa [← extChartAt_source I'])
  have hψg : DifferentiableAt 𝕜 (extChartAt I' y ∘ g ∘ (extChartAt I x).symm) z := by
    have h := (hψ.comp _ hg).differentiableAt_comp_extChartAt_symm_of_mem_source
      ((extChartAt I x).map_target hz)
    rwa [(extChartAt I x).right_inv hz] at h
  have hcont : ContinuousAt (g ∘ (extChartAt I x).symm) z :=
    hg.continuousAt.comp
      ((continuousOn_extChartAt_symm x).continuousAt ((isOpen_extChartAt_target x).mem_nhds hz))
  refine (hf.hasFDerivAt.comp z hψg.hasFDerivAt).congr_of_eventuallyEq ?_
  filter_upwards [hcont.preimage_mem_nhds ((isOpen_extChartAt_source y).mem_nhds hy)] with w hw
  exact congrArg f ((extChartAt I' y).left_inv hw).symm

/-- On boundaryless manifolds, the derivative at `x` of the composite of `g : M → M'` with a map `f`
into a normed space is the composite of the derivatives of the coordinate expressions of `f` and `g`
in the extended charts at `x` and `g x`. -/
theorem MDifferentiableAt.mfderiv_comp_eq_fderiv_comp_fderiv_extChartAt [I'.Boundaryless]
    {g : M → M'} {f : M' → F} {x : M} (hf : MDifferentiableAt I' 𝓘(𝕜, F) f (g x))
    (hg : MDifferentiableAt I I' g x) :
    mfderiv I 𝓘(𝕜, F) (f ∘ g) x =
      fderiv 𝕜 (f ∘ (extChartAt I' (g x)).symm) (extChartAt I' (g x) (g x)) ∘L
        fderiv 𝕜 (extChartAt I' (g x) ∘ g ∘ (extChartAt I x).symm) (extChartAt I x x) := by
  rw [mfderiv_comp x hf hg, hf.mfderiv_eq_fderiv_extChartAt_conj rfl,
    hg.mfderiv_eq_fderiv_extChartAt_conj rfl, extChartAt_model_space_eq_id]
  -- The chart of the normed space `F` is now the identity, and the tangent spaces are by definition
  -- the model spaces.
  rfl

end NormedTarget

end Boundaryless

end NontriviallyNormedField
