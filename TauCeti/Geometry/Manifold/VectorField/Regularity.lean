/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.VectorField.Pullback
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Regularity of tangent-bundle-valued maps and directional derivatives

This file records reusable regularity facts for maps into a tangent bundle and for applying the
manifold differential of a function to tangent vectors whose base point varies.

## Main results

* `contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const`: a constant model vector gives a
  smooth section of the tangent bundle of a model space.
* `contMDiff_tangentBundle_mk_zero`: smoothness of the zero tangent vector over a varying point.
* `contMDiff_tangentBundle_mk_constBase`: smoothness of a varying model vector over a fixed point.
* `contMDiff_tangentBundle_mk_modelSpace`: smoothness of a varying model vector over a varying
  point of the model space.
* `ContinuousLinearMap.contMDiff_vectorField`: a bounded linear vector field on a normed space is
  smooth.
* `ContMDiff.contDiff_tangentBundle_mk_constBase`: a `C^n` function on the tangent bundle is `C^n`
  along each tangent fibre.
* `TauCeti.mdifferentiableAt_mvfderiv_apply`: a directional derivative of a `C²` function
  along a differentiable vector field is differentiable at the point.
* `ContMDiffAt.contMDiffAt_mvfderiv_apply`: applying the differential of a function that is
  `C^n` at a point is `C^m` at every tangent vector over that point, when `m + 1 ≤ n`.
* `TauCeti.eventually_contMDiffAt_and_mvfderiv_apply_ne_zero`: a directional derivative of a
  `C¹` function stays nonzero along a continuous family of tangent vectors.
* `ContMDiff.contMDiff_mvfderiv_apply`: applying the differential of a `C^n` function on the
  tangent bundle is `C^m` when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_mvfderiv_apply`: the derivative of a `C^n` function along a `C^m`
  vector field is `C^m` on an open set, when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_mvfderiv_snd_apply`: the partial derivative in the second variable of
  a `C^n` function on a product, along a `C^m` family of tangent vectors, is jointly `C^m` on an
  open set, when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_snd_apply`: the lifted partial differential
  `q ↦ (f q, d(f (q.1, ·))_{q.2} (A q))` of a `C^n` map from a product into a manifold, along a
  `C^m` family of tangent vectors, is `C^m` into the tangent bundle on an open set, when
  `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_totalSpaceMk_mfderivWithin_apply`: the lifted directional derivative
  within a set of unique differentiability is `C^m` when `m + 1 ≤ n`.
* `ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply`: the lifted directional derivative
  `z ↦ (f z, df_z ξ)` of a `C^n` map from an open subset of a normed space into a manifold is
  `C^m` into the tangent bundle, when `m + 1 ≤ n`.
* `VectorField.mpullbackWithin_extChartAt_symm_apply`: inverse-chart pullbacks are the
  tangent-bundle coordinate expressions of vector fields.
* `VectorField.continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm`: the
  same statement with the trivialization read as a continuous linear map on the fibre.
* `VectorField.eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem`: near any point of the
  chart domain, a vector field is the chart pullback of its inverse-chart pullback.
* `VectorField.mpullbackWithin_extChartAt_symm_self`: at the chart centre, the inverse-chart
  pullback is the value of the field.
* `VectorField.mpullbackWithin_extChartAt_symm_trivializationAt_symm_eventuallyEq`: a vector
  field with constant coordinates in the tangent-bundle trivialization at `x` pulls back to a
  constant field near the chart centre.
* `VectorField.mpullback_extChartAt_symm_apply_eq_mfderiv`: where the model range is a
  neighbourhood, the inverse-chart pullback is the image of the field under the differential of
  the chart.
* `VectorField.mpullback_extChartAt_symm_apply_eq_zero`: the inverse-chart pullback vanishes at the
  chart image of a zero of the field.
* `ContMDiffOn.contDiffOn_mpullback_extChartAt_symm`: the inverse-chart pullback of a `C^m` vector
  field is `C^m` on the interior of the chart target, when `m + 1 ≤ n`.
* `ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm`: on a boundaryless model, the
  inverse-chart pullbacks of a jointly `C^m` time-dependent vector field are jointly `C^m`, when
  `m + 1 ≤ n`.
* `VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm`: near the
  chart centre, these pullbacks are the coordinates in the tangent-bundle trivialization.
* `TauCeti.snd_writtenInExtChartAt_eventuallyEq_mpullback_extChartAt_symm`: on a boundaryless
  model, the fibre coordinate of a vector field read in the tangent-bundle chart is its
  inverse-chart pullback.
* `MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm`:
  differentiability of these coordinate expressions without a completeness assumption.
* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm`: the same within
  `range I` for a vector field differentiable at the point.
* `MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem`: the same at
  the chart image of any point of the chart domain, on a `C²` manifold.
* `MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm`: on a boundaryless model,
  these coordinate expressions are differentiable at the chart image of the point.
* `TauCeti.mdifferentiableAt_section_iff_differentiableAt_mpullbackWithin_extChartAt_symm`: on a
  boundaryless model, this differentiability characterizes differentiability of the section.
* `ContMDiffWithinAt.contDiffWithinAt_mpullbackWithin_extChartAt_symm`: `C^n` regularity of
  these coordinate expressions, over any model with corners.
* `ContMDiffAt.contDiffAt_uncurry_mpullback_extChartAt_symm`: on a boundaryless model, the
  inverse-chart pullbacks of a jointly `C^n` family of vector fields are jointly `C^n` at the
  chart centre.
* `HasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin`: a curve moving with the velocity of a
  vector field, read in an extended chart containing its value, moves with the coordinate velocity
  of the field.
* `TauCeti.eventually_hasDerivAt_extChartAt_family`: read in the chart at `y`, the points near `y`
  of a family of maps which is the identity at time `t` move with the coordinate velocity of the
  field.
* `TauCeti.fderivWithin_chart_apply_mpullbackWithin`: the chain rule identifies coordinate
  directional derivatives with manifold directional derivatives.
* `TauCeti.fderiv_chart_apply_mpullback`: the same identification with the unrestricted
  derivative and pullback, at a point near which the chart target is a neighbourhood.
* `TauCeti.eventuallyEq_fderivWithin_chart_apply_mpullbackWithin`: this identification holds near
  the chart centre within the model range.
* `TauCeti.fderivWithin_fderivWithin_chart_apply_mpullbackWithin`: the chart derivative of a
  coordinate directional derivative, applied to a pulled-back field, is the manifold
  directional derivative of the directional derivative.
* `TauCeti.mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt` and its `At` and `On`
  forms: a vector field on a normed space is differentiable in the manifold sense exactly when it
  is differentiable as a map of the space.
-/

public section

open Bundle Manifold Set
open scoped ContDiff Manifold

section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {n m : ℕ∞ω}

/-- A constant model vector gives a smooth section of the tangent bundle of a model space. -/
theorem contMDiff_tangentBundleModelSpaceHomeomorph_symm_prodMk_const
    (I : ModelWithCorners 𝕜 E H) (v : E) (n : ℕ∞ω) :
    ContMDiff I I.tangent n
      (fun x : H ↦ (tangentBundleModelSpaceHomeomorph I).symm (x, v)) := by
  have hpair : ContMDiff I I.tangent n (fun x : H ↦ (x, v)) :=
    contMDiff_id.prodMk contMDiff_const
  rw [chartedSpaceSelf_prod] at hpair
  exact contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp hpair

section TangentBundleInputs

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

omit [IsManifold I 1 M] in
/-- A bounded linear vector field `x ↦ A x` on a normed space is `C^n`, for every `n`. -/
theorem _root_.ContinuousLinearMap.contMDiff_vectorField (A : E →L[𝕜] E) (n : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent n
      (fun y ↦ (⟨y, A y⟩ : TangentBundle 𝓘(𝕜, E) E)) :=
  contMDiff_vectorSpace_iff_contDiff.2 A.contDiff

/-- The zero tangent vector over a smoothly varying manifold point varies smoothly. -/
theorem contMDiff_tangentBundle_mk_zero {f : N → M} (hf : ContMDiff J I n f) :
    ContMDiff J I.tangent n
      (fun p => TotalSpace.mk' E (f p) 0 : N → TangentBundle I M) :=
  (contMDiff_zeroSection 𝕜 (TangentSpace I : M → Type _)).comp hf

/-- A model-space vector placed in the tangent fiber over a fixed point varies smoothly. -/
theorem contMDiff_tangentBundle_mk_constBase {v : N → E}
    (hv : ContMDiff J 𝓘(𝕜, E) n v) (x : M) :
    ContMDiff J I.tangent n
      (fun p => TotalSpace.mk' E x (v p) : N → TangentBundle I M) := by
  intro p
  rw [Bundle.contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_const, (hv p).congr_of_eventuallyEq ?_⟩
  filter_upwards with q
  rw [TangentBundle.trivializationAt_apply]
  -- Both fibers are over `x`, so their coordinate change is the identity on the model space.
  change tangentCoordChange I x x x (v q) = v q
  exact tangentCoordChange_self (mem_extChartAt_source x)

/-- A model-space base point and vector that are smooth at a point give a smooth
tangent-bundle map at that point. -/
theorem contMDiffAt_tangentBundle_mk_modelSpace {f v : N → E} {x : N}
    (hf : ContMDiffAt J 𝓘(𝕜, E) n f x) (hv : ContMDiffAt J 𝓘(𝕜, E) n v x) :
    ContMDiffAt J 𝓘(𝕜, E).tangent n
      (fun p ↦ TotalSpace.mk' E (f p) (v p) : N → TangentBundle 𝓘(𝕜, E) E) x := by
  have hpair : ContMDiffAt J 𝓘(𝕜, E).tangent n (fun p : N ↦ (f p, v p)) x := hf.prodMk hv
  rw [chartedSpaceSelf_prod] at hpair
  have h := contMDiff_tangentBundleModelSpaceHomeomorph_symm.contMDiffAt.comp x hpair
  rw [tangentBundleModelSpaceHomeomorph_coe_symm] at h
  exact h

/-- A model-space vector over a model-space point, both varying smoothly, gives a smooth map into
the tangent bundle of the model space. -/
theorem contMDiff_tangentBundle_mk_modelSpace {f v : N → E}
    (hf : ContMDiff J 𝓘(𝕜, E) n f) (hv : ContMDiff J 𝓘(𝕜, E) n v) :
    ContMDiff J 𝓘(𝕜, E).tangent n
      (fun p ↦ TotalSpace.mk' E (f p) (v p) : N → TangentBundle 𝓘(𝕜, E) E) :=
  fun x ↦ contMDiffAt_tangentBundle_mk_modelSpace (hf x) (hv x)

/-- A `C^n` function on the tangent bundle is `C^n` along the tangent fibre over each point. -/
theorem ContMDiff.contDiff_tangentBundle_mk_constBase {g : TangentBundle I M → F}
    (hg : ContMDiff I.tangent 𝓘(𝕜, F) n g) (x : M) :
    ContDiff 𝕜 n fun w : E ↦ g (TotalSpace.mk' E x w) :=
  contMDiff_iff_contDiff.1 (hg.comp (contMDiff_tangentBundle_mk_constBase contMDiff_id x))

end TangentBundleInputs

/-- If `f` is `C^n` at a point, its differential evaluated on tangent vectors is `C^m` at
every vector over that point, provided `m + 1 ≤ n`. -/
theorem ContMDiffAt.contMDiffAt_mvfderiv_apply {f : M → F} {p : TangentBundle I M}
    (hf : ContMDiffAt I 𝓘(𝕜, F) n f p.proj) (hmn : m + 1 ≤ n) :
    ContMDiffAt I.tangent 𝓘(𝕜, F) m
      (fun q : TangentBundle I M ↦ mvfderiv I f q.proj q.snd) p := by
  have h := (contMDiff_snd_tangentBundle_modelSpace F 𝓘(𝕜, F) (n := m)).contMDiffAt.comp p
    (hf.contMDiffAt_tangentMap hmn)
  -- `NormedSpace.fromTangentSpace` is definitionally the identity on `F`, identifying
  -- `TangentSpace 𝓘(𝕜, F) (f q.1)` with `F` in the equality below.
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦
    ((mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply f q.proj q.snd).trans
      (NormedSpace.fromTangentSpace_apply _ _)).trans tangentMap_snd.symm)

open scoped Topology in
/-- A nonzero directional derivative of a `C¹` function stays nonzero along any family
of tangent vectors continuous at the base parameter. -/
theorem TauCeti.eventually_contMDiffAt_and_mvfderiv_apply_ne_zero
    {α : Type*} [TopologicalSpace α] {a : α}
    {w : α → TangentBundle I M} {g : M → F} (hw : ContinuousAt w a)
    (hg : ContMDiffAt I 𝓘(𝕜, F) 1 g (w a).proj) (hgw : mvfderiv I g (w a).proj (w a).snd ≠ 0) :
    ∀ᶠ z in 𝓝 a, ContMDiffAt I 𝓘(𝕜, F) 1 g (w z).proj ∧ mvfderiv I g (w z).proj (w z).snd ≠ 0 :=
  (((FiberBundle.continuous_proj E (TangentSpace I)).continuousAt.comp hw).eventually
    ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg)).and
      (((hg.contMDiffAt_mvfderiv_apply (p := w a) (m := 0) (by simp)).continuousAt.comp hw
        ).eventually_ne hgw)

/-- The map that applies the differential of a `C^n` function to tangent vectors is `C^m` on the
tangent bundle when `m + 1 ≤ n`. -/
theorem ContMDiff.contMDiff_mvfderiv_apply {f : M → F}
    (hf : ContMDiff I 𝓘(𝕜, F) n f)
    (hmn : m + 1 ≤ n) :
    ContMDiff I.tangent 𝓘(𝕜, F) m
      (fun p : TangentBundle I M => mvfderiv I f p.proj p.snd) :=
  fun p ↦ (hf p.proj).contMDiffAt_mvfderiv_apply hmn

/-- The derivative of a `C^n` function along a `C^m` vector field is `C^m` on an open set, when
`m + 1 ≤ n`. This is the set-local form of `ContMDiff.contMDiff_mvfderiv_apply`: only the germ of
`f` on the open set `s` enters, so it applies to functions built from sections that are smooth on
a chart domain only. It is the open-set case of `ContMDiffOn.mvfderivWithin`. -/
theorem ContMDiffOn.contMDiffOn_mvfderiv_apply {f : M → F} {s : Set M}
    {A : Π y : M, TangentSpace I y}
    (hf : ContMDiffOn I 𝓘(𝕜, F) n f s) (hs : IsOpen s)
    (hA : ContMDiffOn I I.tangent m (fun y ↦ (TotalSpace.mk' E y (A y) : TangentBundle I M)) s)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn I 𝓘(𝕜, F) m (fun y ↦ mvfderiv I f y (A y)) s :=
  (hf.mvfderivWithin hA hmn hs.uniqueMDiffOn).congr fun y hy ↦ by
    simp [mvfderivWithin, mvfderiv, mfderivWithin_of_isOpen hs hy]

section Partial

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J 1 N]

/-- The partial derivative in the second variable of a `C^n` function on a product, applied to a
`C^m` family of tangent vectors, is jointly `C^m` on an open set, when `m + 1 ≤ n`. For a
parameter manifold `N`, this is the joint regularity of the derivative along `M` of a family of
functions on `M`, as the parameter varies. -/
theorem ContMDiffOn.contMDiffOn_mvfderiv_snd_apply {f : N × M → F} {W : Set (N × M)}
    {A : Π q : N × M, TangentSpace I q.2}
    (hf : ContMDiffOn (J.prod I) 𝓘(𝕜, F) n f W) (hW : IsOpen W)
    (hA : ContMDiffOn (J.prod I) I.tangent m
      (fun q ↦ (TotalSpace.mk' E q.2 (A q) : TangentBundle I M)) W)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn (J.prod I) 𝓘(𝕜, F) m (fun q ↦ mvfderiv I (fun y ↦ f (q.1, y)) q.2 (A q)) W := by
  -- The tangent vector `(0, A q)` to the product, which has no component along `N`.
  have hlift : ContMDiffOn (J.prod I) (J.prod I).tangent m
      (fun q ↦ (equivTangentBundleProd J N I M).symm (⟨q.1, 0⟩, ⟨q.2, A q⟩)) W :=
    contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
      ((contMDiff_tangentBundle_mk_zero contMDiff_fst).contMDiffOn.prodMk hA)
  refine (hf.contMDiffOn_mvfderiv_apply hW hlift hmn).congr fun q hq ↦ ?_
  have hfq : MDifferentiableAt (J.prod I) 𝓘(𝕜, F) f q :=
    ((hf q hq).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt
      (ne_of_gt (lt_of_lt_of_le (by simp) hmn))
  -- Currying fixes `q.1`; the second-factor inclusion sends `A q` to `(0, A q)`.
  exact congrArg (· (A q)) (TauCeti.mvfderiv_curry_right q.1 q.2 hfq)

/-- The lifted partial differential `q ↦ (f q, d(f (q.1, ·))_{q.2} (A q))` of a `C^n` map on a
product into a manifold, along a `C^m` family of tangent vectors to the second factor, is a `C^m`
map into the tangent bundle on an open set, when `m + 1 ≤ n`. For a parameter manifold `N`, this
is the joint regularity of the differential along `M` of a family of maps `M → M'`. -/
theorem ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_snd_apply
    {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
    {H'' : Type*} [TopologicalSpace H''] {I'' : ModelWithCorners 𝕜 E'' H''}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H'' M'] [IsManifold I'' 1 M']
    {f : N × M → M'} {W : Set (N × M)} {A : Π q : N × M, TangentSpace I q.2}
    (hf : ContMDiffOn (J.prod I) I'' n f W) (hW : IsOpen W)
    (hA : ContMDiffOn (J.prod I) I.tangent m
      (fun q ↦ (TotalSpace.mk' E q.2 (A q) : TangentBundle I M)) W)
    (hmn : m + 1 ≤ n) :
    ContMDiffOn (J.prod I) I''.tangent m
      (fun q ↦ TotalSpace.mk' E'' (f q) (mfderiv I I'' (fun y ↦ f (q.1, y)) q.2 (A q))) W := by
  have hlift : ContMDiffOn (J.prod I) (J.prod I).tangent m
      (fun q ↦ (equivTangentBundleProd J N I M).symm (⟨q.1, 0⟩, ⟨q.2, A q⟩)) W :=
    contMDiff_equivTangentBundleProd_symm.comp_contMDiffOn
      ((contMDiff_tangentBundle_mk_zero contMDiff_fst).contMDiffOn.prodMk hA)
  refine ((hf.contMDiffOn_tangentMapWithin hmn hW.uniqueMDiffOn).comp hlift
    fun q hq ↦ hq).congr fun q hq ↦ ?_
  have hfq : MDifferentiableAt (J.prod I) I'' f q :=
    ((hf q hq).contMDiffAt (hW.mem_nhds hq)).mdifferentiableAt
      (ne_of_gt (lt_of_lt_of_le (by simp) hmn))
  have hcurry : mfderiv I I'' (fun y ↦ f (q.1, y)) q.2 =
      (mfderiv (J.prod I) I'' f q).comp (mfderiv I (J.prod I) (fun y : M ↦ (q.1, y)) q.2) :=
    mfderiv_comp_of_eq hfq (mdifferentiableAt_const.prodMk mdifferentiableAt_id) rfl
  rw [mfderiv_prod_right] at hcurry
  -- `(equivTangentBundleProd J N I M).symm` is defined componentwise: it pairs the base points and
  -- the tangent vectors, so the lifted vector is `(0, A q)` at `q`. The `@[simps]` projections
  -- cannot rewrite the base point alone, since the tangent vector's type depends on it.
  have hpt : (equivTangentBundleProd J N I M).symm (⟨q.1, 0⟩, ⟨q.2, A q⟩) = ⟨q, (0, A q)⟩ := rfl
  -- Evaluating `hcurry` at `A q`: the second-factor inclusion sends `A q` to `(0, A q)`.
  have happly : mfderiv I I'' (fun y ↦ f (q.1, y)) q.2 (A q) =
      mfderiv (J.prod I) I'' f q (0, A q) :=
    congrArg (· (A q)) hcurry
  rw [Function.comp_apply, hpt]
  simp only [tangentMapWithin, mfderivWithin_of_isOpen hW hq, happly]

end Partial

/-- The lift of the within-set differential of a `C^n` map in a fixed direction is `C^m` on a
set of unique differentiability when `m + 1 ≤ n`. -/
theorem ContMDiffOn.contMDiffOn_totalSpaceMk_mfderivWithin_apply {f : F → M} {s : Set F}
    (hf : ContMDiffOn 𝓘(𝕜, F) I n f s) (hmn : m + 1 ≤ n) (hs : UniqueDiffOn 𝕜 s) (ξ : F) :
    ContMDiffOn 𝓘(𝕜, F) I.tangent m
      (fun z ↦ TotalSpace.mk' E (f z) (mfderivWithin 𝓘(𝕜, F) I f s z ξ)) s := by
  have hconst : ContMDiff 𝓘(𝕜, F) 𝓘(𝕜, F).tangent m
      (fun z : F ↦ (TotalSpace.mk' F z ξ : TangentBundle 𝓘(𝕜, F) F)) :=
    contMDiff_tangentBundle_mk_modelSpace contMDiff_id contMDiff_const
  refine ((hf.contMDiffOn_tangentMapWithin hmn hs.uniqueMDiffOn).comp hconst.contMDiffOn
    (fun z hz ↦ hz)).congr fun z _ ↦ ?_
  simp only [Function.comp_apply, tangentMapWithin]

/-- **The lifted directional derivative of a `C^(m+1)` map is `C^m`.** If `f` is `C^n` on an open
set `U` of a normed space and `m + 1 ≤ n`, then for every fixed direction `ξ` the map
`z ↦ (f z, df_z ξ)` into the tangent bundle is `C^m` on `U`.  This is the regularity input for
composing `df_z ξ` with `C^m` maps on the tangent bundle, such as a Riemannian metric. -/
theorem ContMDiffOn.contMDiffOn_totalSpaceMk_mfderiv_apply {f : F → M} {U : Set F}
    (hf : ContMDiffOn 𝓘(𝕜, F) I n f U) (hmn : m + 1 ≤ n) (hU : IsOpen U) (ξ : F) :
    ContMDiffOn 𝓘(𝕜, F) I.tangent m
      (fun z ↦ TotalSpace.mk' E (f z) (mfderiv 𝓘(𝕜, F) I f z ξ)) U := by
  refine (hf.contMDiffOn_totalSpaceMk_mfderivWithin_apply hmn hU.uniqueDiffOn ξ).congr
    fun z hz ↦ ?_
  rw [mfderivWithin_of_isOpen hU hz]

namespace TauCeti

/-- A vector field on a normed space is differentiable in the manifold sense iff it is
differentiable in the vector space sense. This is the differentiable counterpart of Mathlib's
`contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt`. -/
theorem mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt
    {V : Π x : E, TangentSpace 𝓘(𝕜, E) x} {s : Set E} {x : E} :
    MDiffAt[s] (T% V) x ↔ DifferentiableWithinAt 𝕜 V s x := by
  convert! (mdifferentiableWithinAt_section_iff (F := E)
    (𝓘(𝕜, E)) V (u := s) (b₀ := x)).trans
      mdifferentiableWithinAt_iff_differentiableWithinAt using 1
  simp

/-- A vector field on a normed space is differentiable in the manifold sense iff it is
differentiable in the vector space sense. -/
theorem mdifferentiableAt_vectorSpace_iff_differentiableAt
    {V : Π x : E, TangentSpace 𝓘(𝕜, E) x} {x : E} :
    MDiffAt (T% V) x ↔ DifferentiableAt 𝕜 V x :=
  mdifferentiableWithinAt_univ.symm.trans
    (mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt.trans
      differentiableWithinAt_univ)

/-- A vector field on a normed space is differentiable in the manifold sense iff it is
differentiable in the vector space sense. -/
theorem mdifferentiableOn_vectorSpace_iff_differentiableOn
    {V : Π x : E, TangentSpace 𝓘(𝕜, E) x} {s : Set E} :
    MDiff[s] (T% V) ↔ DifferentiableOn 𝕜 V s := by
  simp only [MDifferentiableOn, DifferentiableOn,
    mdifferentiableWithinAt_vectorSpace_iff_differentiableWithinAt]

end TauCeti

namespace VectorField

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

/-- The pullback of a vector field along an inverse extended chart is its tangent-bundle
coordinate expression on the chart source. -/
theorem mpullbackWithin_extChartAt_symm_apply (V : (x : M) → TangentSpace I x) {y : M}
    (hy : y ∈ (extChartAt I x).source) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
      (extChartAt I x y) =
        (trivializationAt E (TangentSpace I) x (V y)).2 := by
  rw [VectorField.mpullbackWithin_apply, (extChartAt I x).left_inv hy]
  apply (isInvertible_mfderivWithin_extChartAt_symm
    ((extChartAt I x).map_source hy)).inverse_apply_eq.mpr
  have hy' : y ∈ (chartAt H x).source := by simpa only [extChartAt_source] using hy
  rw [← TangentBundle.symmL_trivializationAt hy']
  rw [← Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜)
    (trivializationAt E (TangentSpace I) x)
    (by simpa using hy')]
  exact (Trivialization.symmL_continuousLinearMapAt (R := 𝕜)
    (trivializationAt E (TangentSpace I) x) (by simpa using hy') _).symm

/-- On the chart source, the trivialization of the tangent bundle at `x`, as a continuous linear
map on the fibre, sends the value of a vector field to its inverse-chart pullback. -/
theorem continuousLinearMapAt_trivializationAt_eq_mpullbackWithin_extChartAt_symm
    (V : (x : M) → TangentSpace I x) {y : M} (hy : y ∈ (extChartAt I x).source) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y (V y) =
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
        (extChartAt I x y) := by
  rw [mpullbackWithin_extChartAt_symm_apply V hy,
    Trivialization.continuousLinearMapAt_apply_of_mem (R := 𝕜) _ (by simpa using hy)]

open scoped Topology in
/-- Near a point `y` of the domain of the extended chart at `x`, a vector field is the pullback
along that chart of its representative in the chart. At the chart centre this is Mathlib's
`VectorField.eventuallyEq_mpullback_mpullbackWithin_extChartAt`. -/
theorem eventuallyEq_mpullback_mpullbackWithin_extChartAt_of_mem
    (V : (x : M) → TangentSpace I x) {y : M} (hy : y ∈ (extChartAt I x).source) :
    V =ᶠ[𝓝 y] mpullback I 𝓘(𝕜, E) (extChartAt I x)
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)) := by
  filter_upwards [(isOpen_extChartAt_source x).mem_nhds hy] with z hz
  rw [mpullback_apply, mpullbackWithin_apply,
    ← (isInvertible_mfderiv_extChartAt hz).inverse_comp_apply_of_right,
    mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hz, (extChartAt I x).left_inv hz]
  simp only [ContinuousLinearMap.inverse_id, ContinuousLinearMap.coe_id', id_eq]
  -- The tangent spaces at `z` and at its round trip through the chart are the same type, and the
  -- two sides are the same vector.
  rfl

open scoped Topology in
omit [IsManifold I 1 M] in
/-- At the centre of the preferred chart, the inverse-chart pullback of a vector field is the
value of the field. Only the chart at `x` enters, so no compatibility of the atlas is needed. -/
theorem mpullbackWithin_extChartAt_symm_self (V : (x : M) → TangentSpace I x) (x : M) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
      (extChartAt I x x) = V x := by
  -- Read in the chart at `x`, the inverse chart is the identity near the chart point.
  have h : HasMFDerivWithinAt 𝓘(𝕜, E) I (extChartAt I x).symm (range I) (extChartAt I x x)
      (ContinuousLinearMap.id 𝕜 E) := by
    refine ⟨(continuousAt_extChartAt_symm'' (mem_extChartAt_target x)).continuousWithinAt, ?_⟩
    simp only [writtenInExtChartAt, extChartAt_to_inv, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, PartialEquiv.refl_symm, preimage_id, modelWithCornersSelf_coe,
      range_id, inter_univ]
    have hev : (extChartAt I x ∘ (extChartAt I x).symm ∘ id) =ᶠ[𝓝[range I] (extChartAt I x x)]
        id := by
      filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem (mem_extChartAt_target x)] with u hu
      exact (extChartAt I x).right_inv hu
    exact (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq hev
      ((extChartAt I x).right_inv (mem_extChartAt_target x))
  have hu : UniqueMDiffWithinAt 𝓘(𝕜, E) (range I) (extChartAt I x x) :=
    uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2
      (I.uniqueDiffOn _ (extChartAt_target_subset_range x (mem_extChartAt_target x)))
  rw [VectorField.mpullbackWithin_apply, extChartAt_to_inv, h.mfderivWithin hu]
  exact congrArg (fun L : E →L[𝕜] E ↦ L (V x)) ContinuousLinearMap.inverse_id

open scoped Topology in
/-- Along the inverse of the extended chart at `x`, the vector field with constant coordinates
`u` in the trivialization of the tangent bundle at `x` pulls back to the constant field `u` near
the chart point. -/
theorem mpullbackWithin_extChartAt_symm_trivializationAt_symm_eventuallyEq (x : M) (u : E) :
    VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm
        (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u) (range I)
      =ᶠ[𝓝[range I] extChartAt I x x] fun _ ↦ u := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  have hy := (extChartAt I x).map_target hz
  have hy' := TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet hz
  have h := mpullbackWithin_extChartAt_symm_apply
    (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u) hy
  rw [(extChartAt I x).right_inv hz] at h
  rw [h, Trivialization.apply_mk_symm _ hy']

open scoped Topology in
/-- The pullback of a vector field along an inverse extended chart, at the image of a point `y` of
the chart source near whose image the model range is a neighbourhood, is the image of `V y` under
the differential of the extended chart at `y`. On a boundaryless model the range hypothesis holds
at every point. -/
theorem mpullback_extChartAt_symm_apply_eq_mfderiv
    (V : (x : M) → TangentSpace I x) {y : M} (hy : y ∈ (extChartAt I x).source)
    (hr : range I ∈ 𝓝 (extChartAt I x y)) :
    mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V (extChartAt I x y) =
      mfderiv I 𝓘(𝕜, E) (extChartAt I x) y (V y) := by
  have hinv := isInvertible_mfderivWithin_extChartAt_symm ((extChartAt I x).map_source hy)
  rw [mfderivWithin_of_mem_nhds hr] at hinv
  have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := I) hy
  rw [mfderivWithin_of_mem_nhds hr] at hcomp
  rw [mpullback_apply, hinv.inverse_apply_eq, (extChartAt I x).left_inv hy]
  exact (DFunLike.congr_fun hcomp (V y)).symm

omit [IsManifold I 1 M] in
/-- The pullback of a vector field along an inverse extended chart vanishes at the chart image of a
zero of the field. The value is stated as the zero of the model space `E`. -/
theorem mpullback_extChartAt_symm_apply_eq_zero {V : (x : M) → TangentSpace I x} {y : M}
    (hy : y ∈ (extChartAt I x).source) (hV : V y = 0) :
    mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V (extChartAt I x y) = (0 : E) := by
  rw [mpullback_apply, (extChartAt I x).left_inv hy, hV]
  -- The tangent space of `E` at a point is `E` by definition, with the same zero.
  exact map_zero _

end VectorField

open Filter
open scoped Topology

variable {V : (x : M) → TangentSpace I x} {s : Set M} {x : M}

/-- On a `C^n` manifold, the pullback along an inverse extended chart of a vector field which is
`C^m` on a set `U`, with `m + 1 ≤ n`, is `C^m` on the part of the interior of the chart target
which the inverse chart maps into `U`. On a boundaryless model the chart target is open, so this
is the part of the whole chart target mapped into `U`. -/
theorem ContMDiffOn.contDiffOn_mpullback_extChartAt_symm
    [IsManifold I n M] {U : Set M}
    (hV : ContMDiffOn I I.tangent m (fun y ↦ (⟨y, V y⟩ : TangentBundle I M)) U)
    (hmn : m + 1 ≤ n) :
    ContDiffOn 𝕜 m (VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V)
      (interior (extChartAt I x).target ∩ (extChartAt I x).symm ⁻¹' U) := by
  have : IsManifold I (m + 1) M := IsManifold.of_le hmn
  refine ((TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm V x hV).mono
    (inter_subset_inter_left _ interior_subset)).congr fun w hw ↦ ?_
  have hw' := VectorField.mpullbackWithin_extChartAt_symm_apply V
    ((extChartAt I x).map_target (interior_subset hw.1))
  -- On the interior of the chart target, the model range is a neighbourhood, so the pullback
  -- within the range is the pullback.
  rwa [(extChartAt I x).right_inv (interior_subset hw.1), VectorField.mpullbackWithin_apply,
    mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1
      (interior_mono (extChartAt_target_subset_range x) hw.1))] at hw'

/-- **Joint regularity of the chart expression of a time-dependent vector field.** On a `C^n`
manifold with a boundaryless model, let `X` be a time-dependent vector field which is jointly `C^m`
at `(t, y)`, with `m + 1 ≤ n`, and let `q` be the chart image of `y` in an extended chart. Then the
chart expressions `(u, z) ↦ X^e_u(z)` of the fields `X u`, their pullbacks along the inverse chart,
form a jointly `C^m` map at `(t, q)`. -/
theorem ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm [I.Boundaryless]
    [IsManifold I n M] {X : 𝕜 → (x : M) → TangentSpace I x} {t : 𝕜} {q : E}
    (hX : ContMDiffAt (𝓘(𝕜, 𝕜).prod I) I.tangent m
      (fun p : 𝕜 × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (t, (extChartAt I x).symm q))
    (hmn : m + 1 ≤ n) (hq : q ∈ (extChartAt I x).target) :
    ContDiffAt 𝕜 m (fun p : 𝕜 × E ↦
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm (X p.1) (range I) p.2)
      (t, q) := by
  have : IsManifold I (m + 1) M := IsManifold.of_le hmn
  have := TangentBundle.contMDiffVectorBundle (I := I) (M := M) (n := m)
  have htarget : (extChartAt I x).target ∈ 𝓝 q := (isOpen_extChartAt_target x).mem_nhds hq
  have hsymm : ContMDiffAt 𝓘(𝕜, E) I m (extChartAt I x).symm q :=
    ((contMDiffOn_extChartAt_symm (n := n) x).contMDiffAt htarget).of_le (le_self_add.trans hmn)
  -- The values of `X` along the inverse chart, as a jointly `C^m` map into the tangent bundle.
  have hF : ContMDiffAt (𝓘(𝕜, 𝕜).prod 𝓘(𝕜, E)) I.tangent m
      (fun p : 𝕜 × E ↦ (⟨(extChartAt I x).symm p.2, X p.1 ((extChartAt I x).symm p.2)⟩ :
        TangentBundle I M)) (t, q) :=
    hX.comp (t, q) (contMDiffAt_fst.prodMk (hsymm.comp (t, q) contMDiffAt_snd))
  have hmem : (⟨(extChartAt I x).symm q, X t ((extChartAt I x).symm q)⟩ : TangentBundle I M) ∈
      (trivializationAt E (TangentSpace I) x).source := by
    have h := (extChartAt I x).map_target hq
    rw [extChartAt_source] at h
    simpa using h
  -- Its fibre coordinates in the trivialization at `x` are `C^m`, and they are the chart field.
  have hcoord := (((trivializationAt E (TangentSpace I) x).contMDiffAt_iff
    (f := fun p : 𝕜 × E ↦ (⟨(extChartAt I x).symm p.2, X p.1 ((extChartAt I x).symm p.2)⟩ :
      TangentBundle I M)) hmem).1 hF).2
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiffAt_iff_contDiffAt] at hcoord
  refine hcoord.congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_snd.preimage_mem_nhds htarget] with p hp
  have h := VectorField.mpullbackWithin_extChartAt_symm_apply (X p.1)
    ((extChartAt I x).map_target hp)
  rw [(extChartAt I x).right_inv hp] at h
  exact h

/-- Near the chart image of `x`, within the model range, the inverse-chart pullback of a vector
field is its coordinate expression in the tangent-bundle trivialization at `x`. -/
theorem VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm
    (V : (x : M) → TangentSpace I x) (x : M) :
    (fun z ↦ (trivializationAt E (TangentSpace I) x
      (V ((extChartAt I x).symm z))).2) =ᶠ[𝓝[range I] (extChartAt I x x)]
      VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I) := by
  filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) x] with z hz
  have hh := VectorField.mpullbackWithin_extChartAt_symm_apply V ((extChartAt I x).map_target hz)
  rw [(extChartAt I x).right_inv hz] at hh
  exact hh.symm

/-- On a boundaryless model, near the chart image of `x`, the fibre coordinate of the section
`y ↦ (y, V y)`, written in the chart at `x` and the tangent-bundle chart at `(x, V x)`, is the
inverse-chart pullback of `V`. -/
theorem TauCeti.snd_writtenInExtChartAt_eventuallyEq_mpullback_extChartAt_symm [I.Boundaryless]
    (V : (x : M) → TangentSpace I x) (x : M) :
    (fun z ↦ (writtenInExtChartAt I I.tangent x (fun y ↦ (V y : TangentBundle I M)) z).2)
      =ᶠ[𝓝 (extChartAt I x x)] VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm V := by
  have h := VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm V x
  rw [I.range_eq_univ, nhdsWithin_univ, VectorField.mpullbackWithin_univ] at h
  refine EventuallyEq.trans (Eventually.of_forall fun z ↦ ?_) h
  simp only [writtenInExtChartAt, extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe,
    Prod.map_snd, modelWithCornersSelf_coe, id_eq]
  -- The tangent-bundle chart at `(x, V x)` is the trivialization at `x` followed by the chart at
  -- `x` on the base, so its fibre coordinate is that of the trivialization.
  rfl

/-- Differentiability of a vector field as a tangent-bundle section implies differentiability
of its inverse-chart pullback within the corresponding chart set. No completeness of the model
space is needed: the pullback agrees with the vector bundle's preferred fibre coordinates. -/
theorem MDifferentiableWithinAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    (hV : MDifferentiableWithinAt I I.tangent
      (fun y ↦ (V y : TangentBundle I M)) s x) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
  have hc := (mdifferentiableWithinAt_section_iff I V).mp hV
  have hd := hc.differentiableWithinAt_writtenInExtChartAt
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, Function.comp_def, id_eq] at hd
  have heq := VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm V x
  exact hd.congr_of_eventuallyEq
    (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (heq.symm.self_of_nhdsWithin (mem_range_self (chartAt H x x)))

/-- A vector field which is differentiable at `x` as a tangent-bundle section has an
inverse-chart pullback differentiable within `range I` at the chart image of `x`. -/
theorem MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (range I) (extChartAt I x x) := by
  simpa only [preimage_univ, univ_inter] using
    (hV.mdifferentiableWithinAt (s := univ)).differentiableWithinAt_mpullbackWithin_extChartAt_symm

/-- On a boundaryless model, a vector field which is differentiable at `x` as a tangent-bundle
section has an inverse-chart pullback differentiable at the chart image of `x`. -/
theorem MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm [I.Boundaryless]
    (hV : MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x) :
    DifferentiableAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (extChartAt I x x) :=
  hV.differentiableWithinAt_mpullbackWithin_extChartAt_symm.differentiableAt
    (by rw [I.range_eq_univ]; exact univ_mem)

/-- On a boundaryless model, a vector field is differentiable at `x` as a tangent-bundle section
exactly when its inverse-chart pullback is differentiable at the chart image of `x`. -/
theorem TauCeti.mdifferentiableAt_section_iff_differentiableAt_mpullbackWithin_extChartAt_symm
    [I.Boundaryless] :
    MDifferentiableAt I I.tangent (fun y ↦ (V y : TangentBundle I M)) x ↔
      DifferentiableAt 𝕜
        (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
        (extChartAt I x x) := by
  refine ⟨MDifferentiableAt.differentiableAt_mpullbackWithin_extChartAt_symm, fun hU ↦ ?_⟩
  refine (mdifferentiableAt_section_iff I V).2 ?_
  have h := VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm V x
  rw [I.range_eq_univ, nhdsWithin_univ] at h
  rw [I.range_eq_univ] at hU
  -- Near `x`, the fibre coordinate of `V` in the trivialization at `x` is the inverse-chart
  -- pullback composed with the chart.
  have heq : (fun y ↦ (trivializationAt E (TangentSpace I) x (V y : TangentBundle I M)).2)
      =ᶠ[𝓝 x] fun y ↦ VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V univ
        (extChartAt I x y) := by
    filter_upwards [(continuousAt_extChartAt x).eventually h,
      extChartAt_source_mem_nhds (I := I) x] with y hy hys
    rwa [(extChartAt I x).left_inv hys] at hy
  exact (hU.mdifferentiableAt.comp x (mdifferentiableAt_extChartAt (mem_chart_source H x))
    ).congr_of_eventuallyEq heq

/-- A vector field which is `C^n` as a tangent-bundle section within a set has a `C^n`
inverse-chart pullback within the corresponding chart set. Unlike
`ContMDiffOn.contDiffOn_mpullback_extChartAt_symm`, which concerns the unrestricted pullback on the
interior of the chart target, this holds at the chart centre even when `x` is a boundary point,
and it needs no extra regularity of the manifold: the pullback within `range I` agrees with the
vector bundle's preferred fibre coordinates. -/
theorem ContMDiffWithinAt.contDiffWithinAt_mpullbackWithin_extChartAt_symm
    (hV : ContMDiffWithinAt I I.tangent n (fun y ↦ (V y : TangentBundle I M)) s x) :
    ContDiffWithinAt 𝕜 n
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      ((extChartAt I x).symm ⁻¹' s ∩ range I) (extChartAt I x x) := by
  have hc := contMDiffWithinAt_section_iff.mp hV
  rw [contMDiffWithinAt_iff_source, contMDiffWithinAt_iff_contDiffWithinAt,
    Function.comp_def] at hc
  have heq := VectorField.trivializationAt_snd_eventuallyEq_mpullbackWithin_extChartAt_symm V x
  exact hc.congr_of_eventuallyEq
    (heq.symm.filter_mono (nhdsWithin_mono _ inter_subset_right))
    (by
      rw [extChartAt_to_inv]
      exact VectorField.mpullbackWithin_extChartAt_symm_apply V (mem_extChartAt_source x))

/-- **Joint regularity of the chart expressions of a family of vector fields at the chart
centre.** On a manifold with a boundaryless model, let `W c` be vector fields depending on a
parameter `c` in a normed space, jointly `C^n` at `(c₀, x)` as a map into the tangent bundle. Then
their pullbacks `(c, z) ↦ W^e_c(z)` along the inverse of the extended chart at `x` form a jointly
`C^n` map at `(c₀, φ x)`. Unlike `ContMDiffAt.contDiffAt_uncurry_mpullbackWithin_extChartAt_symm`,
which holds at every point of the chart target, this needs no extra regularity of the manifold:
at the chart centre the pullbacks are the fibre coordinates in the trivialization at `x`. -/
theorem ContMDiffAt.contDiffAt_uncurry_mpullback_extChartAt_symm [I.Boundaryless]
    {W : F → (x : M) → TangentSpace I x} {c₀ : F}
    (hW : ContMDiffAt (𝓘(𝕜, F).prod I) I.tangent n
      (fun p : F × M ↦ (W p.1 p.2 : TangentBundle I M)) (c₀, x)) :
    ContDiffAt 𝕜 n
      (fun p : F × E ↦ VectorField.mpullback 𝓘(𝕜, E) I (extChartAt I x).symm (W p.1) p.2)
      (c₀, extChartAt I x x) := by
  -- The fibre coordinates in the trivialization at `x` are `C^n`, read in the product chart.
  have hc := (contMDiffAt_totalSpace_iff.1 hW).2
  rw [contMDiffAt_iff_source, (𝓘(𝕜, F).prod I).range_eq_univ, contMDiffWithinAt_univ,
    contMDiffAt_iff_contDiffAt] at hc
  simp only [extChartAt_prod, PartialEquiv.prod_symm, PartialEquiv.prod_coe,
    extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe, id,
    Function.comp_def] at hc
  refine hc.congr_of_eventuallyEq ?_
  -- Near `φ x` the inverse-chart pullbacks are these fibre coordinates.
  filter_upwards [continuousAt_snd.preimage_mem_nhds
    ((isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x))] with p hp
  have h := VectorField.mpullbackWithin_extChartAt_symm_apply (W p.1)
    ((extChartAt I x).map_target hp)
  rw [(extChartAt I x).right_inv hp, I.range_eq_univ, VectorField.mpullbackWithin_univ] at h
  exact h

namespace TauCeti

section ChartDirectionalDerivatives

open VectorField

/-- In inverse-chart coordinates, applying the differential to the pullback of a vector field
agrees with the manifold directional derivative. -/
theorem fderivWithin_chart_apply_mpullbackWithin
    {p : M → F} {U : ∀ y : M, TangentSpace I y} {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    (fderivWithin 𝕜 (p ∘ (extChartAt I x).symm) (Set.range I) z)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z) =
      mvfderiv I p ((extChartAt I x).symm z) (U ((extChartAt I x).symm z)) := by
  by_cases hpz : MDiffAt p ((extChartAt I x).symm z)
  swap
  · -- off differentiability both sides vanish, by the junk-value conventions
    have hsrc : (extChartAt I x).symm z ∈ (extChartAt I x).source :=
      (extChartAt I x).map_target hz
    have hnd : ¬ DifferentiableWithinAt 𝕜 (p ∘ (extChartAt I x).symm) (Set.range I) z := by
      rwa [mdifferentiableAt_iff_source_of_mem_source (x := x)
        (by simpa only [extChartAt_source] using hsrc), (extChartAt I x).right_inv hz,
        mdifferentiableWithinAt_iff_differentiableWithinAt] at hpz
    have h0 : mfderiv% p ((extChartAt I x).symm z) = 0 :=
      mfderiv_zero_of_not_mdifferentiableAt hpz
    rw [fderivWithin_zero_of_not_differentiableWithinAt hnd, mvfderiv, h0,
      ContinuousLinearMap.comp_zero]
    exact zero_apply _
  -- `TangentSpace I _` is definitionally the model space `E`; no public rewrite lemma exposes the
  -- coordinate composition in the form needed by the chain rule.
  suffices h : (mfderiv[Set.range I] (p ∘ (extChartAt I x).symm) z)
      ((mfderiv[Set.range I] (extChartAt I x).symm z).inverse
        (U ((extChartAt I x).symm z))) =
      (mfderiv% p ((extChartAt I x).symm z)) (U ((extChartAt I x).symm z)) by
    rw [mfderivWithin_eq_fderivWithin] at h
    exact h
  have hunique : UniqueMDiffAt[Set.range I] z := by
    rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
    exact I.uniqueDiffOn.uniqueDiffWithinAt (extChartAt_target_subset_range x hz)
  rw [mfderiv_comp_mfderivWithin
    (I := 𝓘(𝕜, E)) (I' := I) (I'' := 𝓘(𝕜, F))
    (f := (extChartAt I x).symm) (g := p) (s := Set.range I) z hpz
    (mdifferentiableWithinAt_extChartAt_symm hz) hunique]
  rw [ContinuousLinearMap.comp_apply]
  exact congrArg (mfderiv% p ((extChartAt I x).symm z))
    ((isInvertible_mfderivWithin_extChartAt_symm hz).self_apply_inverse _)

/-- At a point of the chart target near which the target is a neighbourhood, for instance on a
boundaryless model, applying the coordinate derivative to the inverse-chart pullback of a vector
field gives the manifold directional derivative. -/
theorem fderiv_chart_apply_mpullback
    {p : M → F} {U : ∀ y : M, TangentSpace I y} {x : M} {z : E}
    (hz : (extChartAt I x).target ∈ 𝓝 z) :
    (fderiv 𝕜 (p ∘ (extChartAt I x).symm) z)
        (mpullback 𝓘(𝕜, E) I (extChartAt I x).symm U z) =
      mvfderiv I p ((extChartAt I x).symm z) (U ((extChartAt I x).symm z)) := by
  have hr : Set.range I ∈ 𝓝 z := Filter.mem_of_superset hz (extChartAt_target_subset_range x)
  -- Where the model range is a neighbourhood, derivatives within it are derivatives.
  have hU : mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z =
      mpullback 𝓘(𝕜, E) I (extChartAt I x).symm U z := by
    rw [mpullbackWithin_apply, mpullback_apply, mfderivWithin_of_mem_nhds hr]
  rw [← fderivWithin_of_mem_nhds hr, ← hU]
  exact fderivWithin_chart_apply_mpullbackWithin (mem_of_mem_nhds hz)

/-- Near the chart centre within the model range, the coordinate directional derivative
agrees with the manifold directional derivative composed with the inverse chart. -/
theorem eventuallyEq_fderivWithin_chart_apply_mpullbackWithin
    {f : M → F} {U : ∀ y : M, TangentSpace I y} {x : M} :
    (fun z ↦ (fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (Set.range I) z)
      (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z)) =ᶠ[
      𝓝[Set.range I] (extChartAt I x x)]
    (fun y ↦ mvfderiv I f y (U y)) ∘ (extChartAt I x).symm := by
  filter_upwards [extChartAt_target_mem_nhdsWithin x] with z hz
  exact fderivWithin_chart_apply_mpullbackWithin hz

end ChartDirectionalDerivatives

end TauCeti

end

section ChartDomain

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  {V : (x : M) → TangentSpace I x} {x y : M}

/-- A vector field which is differentiable at a point `y` of the domain of the extended chart at
`x` has a representative in that chart differentiable within `range I` at the chart image of `y`.
Away from the chart centre the representative is the fibre coordinate in the trivialization at `x`
rather than at `y`, so the change of trivialization must be differentiable, which needs a `C²`
manifold. -/
theorem MDifferentiableAt.differentiableWithinAt_mpullbackWithin_extChartAt_symm_of_mem
    (hV : MDiffAt (T% V) y) (hy : y ∈ (extChartAt I x).source) :
    DifferentiableWithinAt 𝕜
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I))
      (range I) (extChartAt I x y) := by
  have hbase : y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by simpa using hy
  have hc := ((trivializationAt E (TangentSpace I) x).mdifferentiableAt_section_iff I V hbase).1 hV
  -- The fibre coordinate of `V` in the trivialization at `x`, composed with the inverse chart.
  have hcomp : MDifferentiableWithinAt 𝓘(𝕜, E) 𝓘(𝕜, E)
      ((fun y ↦ (trivializationAt E (TangentSpace I) x (V y)).2) ∘ (extChartAt I x).symm)
      (range I) (extChartAt I x y) := by
    refine MDifferentiableAt.comp_mdifferentiableWithinAt (I' := I) _ ?_
      (mdifferentiableWithinAt_extChartAt_symm ((extChartAt I x).map_source hy))
    rwa [(extChartAt I x).left_inv hy]
  rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at hcomp
  refine hcomp.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin' hy] with z hz
    rw [Function.comp_apply,
      ← VectorField.mpullbackWithin_extChartAt_symm_apply V ((extChartAt I x).map_target hz),
      (extChartAt I x).right_inv hz]
  · rw [VectorField.mpullbackWithin_extChartAt_symm_apply V hy, Function.comp_apply,
      (extChartAt I x).left_inv hy]

end ChartDomain

namespace TauCeti

section DirectionalDerivative

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {n : ℕ∞ω}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Let `f` be a vector-valued function that is `C^n` at `x` with `n ≥ 2`, and let `U` be a vector
field differentiable at `x`. Then the directional derivative `y ↦ df_y (U y)` is differentiable
at `x`. -/
theorem mdifferentiableAt_mvfderiv_apply
    {f : M → F} {U : ∀ y : M, TangentSpace I y} {x : M}
    (hf : CMDiffAt n f x) (hn : 2 ≤ n)
    (hU : MDiffAt (fun y ↦ (U y : TangentBundle I M)) x) :
    MDiffAt (fun y ↦ mvfderiv I f y (U y)) x := by
  exact ((ContMDiffAt.contMDiffAt_mvfderiv_apply (p := (U x : TangentBundle I M)) (m := 1) hf
    (by norm_num; exact hn)).mdifferentiableAt one_ne_zero).comp x hU

open VectorField in
/-- The chart derivative of the directional derivative `y ↦ mvfderiv I f y (U y)`, applied to the
pulled-back field `V`, is the manifold counterpart `mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x`
applied to `V x`. -/
theorem fderivWithin_fderivWithin_chart_apply_mpullbackWithin {f : M → F}
    {U V : ∀ x : M, TangentSpace I x} {x : M} :
    fderivWithin 𝕜 (fun z ↦ fderivWithin 𝕜 (f ∘ (extChartAt I x).symm) (Set.range I) z
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm U (Set.range I) z))
      (Set.range I) (extChartAt I x x)
        (mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (Set.range I) (extChartAt I x x)) =
      mvfderiv I (fun y ↦ mvfderiv I f y (U y)) x (V x) := by
  rw [(TauCeti.eventuallyEq_fderivWithin_chart_apply_mpullbackWithin (I := I) (U := U)
    (f := f) (x := x)).fderivWithin_eq (by
      simpa only [Function.comp_apply, extChartAt_to_inv] using
        TauCeti.fderivWithin_chart_apply_mpullbackWithin
          (I := I) (p := f) (U := U) (mem_extChartAt_target x))]
  have h := TauCeti.fderivWithin_chart_apply_mpullbackWithin
    (I := I) (p := fun y ↦ mvfderiv I f y (U y)) (U := V) (mem_extChartAt_target x)
  rw [extChartAt_to_inv] at h
  exact h

end DirectionalDerivative

section ChartVelocity

open Filter
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- A curve with velocity `V (γ t)` at time `t`, read in an extended chart whose source contains
`γ t`, has velocity the coordinate expression of `V` in that chart, the pullback of `V` along the
inverse chart. For an integral curve of `V` this says that, read in the chart, it solves the
coordinate equation of the field. -/
theorem _root_.HasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin {γ : 𝕜 → M}
    {V : (x : M) → TangentSpace I x} {t : 𝕜} {x : M}
    (hγ : HasMFDerivAt 𝓘(𝕜, 𝕜) I γ t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V (γ t))))
    (hsrc : γ t ∈ (extChartAt I x).source) :
    HasDerivAt (extChartAt I x ∘ γ)
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I x).symm V (range I)
        (extChartAt I x (γ t))) t := by
  refine (hγ.hasDerivAt_extChartAt_comp hsrc).congr_deriv ?_
  rw [VectorField.mpullbackWithin_extChartAt_symm_apply V hsrc]
  -- `tangentCoordChange` is by definition this fibre coordinate of the trivialization
  -- (`TangentBundle.trivializationAt_apply`, `tangentCoordChange_def`).
  rfl

/-- Read in the chart at `y`, the points near `y` move at time `t` with the coordinate velocity
of `V`, the pullback of `V` to the chart. -/
theorem eventually_hasDerivAt_extChartAt_family [I.Boundaryless] {ψ : 𝕜 → M → M}
    {V : (x : M) → TangentSpace I x} {t : 𝕜} {y : M} (hid : ∀ᶠ x in 𝓝 y, ψ t x = x)
    (hvel : ∀ᶠ x in 𝓝 y,
      HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun u ↦ ψ u x) t ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V (ψ t x)))) :
    ∀ᶠ z in 𝓝 (extChartAt I y y), HasDerivAt
      (fun u ↦ extChartAt I y (ψ u ((extChartAt I y).symm z)))
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm V (range I) z) t := by
  have h : ∀ᶠ z in 𝓝 (extChartAt I y y),
      HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun u ↦ ψ u ((extChartAt I y).symm z)) t
          ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V (ψ t ((extChartAt I y).symm z)))) ∧
        ψ t ((extChartAt I y).symm z) = (extChartAt I y).symm z :=
    (continuousAt_extChartAt_symm y).tendsto.eventually
      (p := fun x ↦ HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun u ↦ ψ u x) t
        ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V (ψ t x))) ∧ ψ t x = x)
      (by rw [extChartAt_to_inv]; exact hvel.and hid)
  filter_upwards [extChartAt_target_mem_nhds y, h] with z hz ⟨hzv, hzid⟩
  have hsrc : ψ t ((extChartAt I y).symm z) ∈ (extChartAt I y).source :=
    hzid.symm ▸ (extChartAt I y).map_target hz
  refine (HasMFDerivAt.hasDerivAt_extChartAt_comp_mpullbackWithin hzv hsrc).congr_deriv ?_
  rw [hzid, (extChartAt I y).right_inv hz]

/-- Read in the chart at `y`, a family fixing `y` at time `t`, continuous at `(t, y)` and moving
the points near `y` at every time `u` near `t` with the velocity of a field `V u`, which may
depend on the time, moves the points near the chart centre at every time `u` near `t` with the
coordinate velocity of `V u`, the pullback of `V u` to the chart, evaluated at their current
position. -/
theorem eventually_hasDerivAt_extChartAt_family_of_eventually_nhds_prod {ψ : 𝕜 → M → M}
    {V : 𝕜 → (x : M) → TangentSpace I x} {t : 𝕜} {y : M} (hy : ψ t y = y)
    (hψ : ContinuousAt (fun p : 𝕜 × M ↦ ψ p.1 p.2) (t, y))
    (hvel : ∀ᶠ p in 𝓝 (t, y),
      HasMFDerivAt 𝓘(𝕜, 𝕜) I (fun u ↦ ψ u p.2) p.1
        ((1 : 𝕜 →L[𝕜] 𝕜).smulRight (V p.1 (ψ p.1 p.2)))) :
    ∀ᶠ p in 𝓝 (t, extChartAt I y y), HasDerivAt
      (fun u ↦ extChartAt I y (ψ u ((extChartAt I y).symm p.2)))
      (VectorField.mpullbackWithin 𝓘(𝕜, E) I (extChartAt I y).symm (V p.1) (range I)
        (extChartAt I y (ψ p.1 ((extChartAt I y).symm p.2)))) p.1 := by
  -- The inverse chart in the second factor carries `(t, extChartAt I y y)` to `(t, y)`.
  have hc : ContinuousAt (fun p : 𝕜 × E ↦ (p.1, (extChartAt I y).symm p.2))
      (t, extChartAt I y y) :=
    continuousAt_fst.prodMk ((continuousAt_extChartAt_symm y).comp
      (f := Prod.snd) (x := (t, extChartAt I y y)) continuousAt_snd)
  have hpt : ((t, extChartAt I y y).1, (extChartAt I y).symm (t, extChartAt I y y).2) = (t, y) :=
    by rw [extChartAt_to_inv]
  have hsrc : ∀ᶠ p in 𝓝 (t, extChartAt I y y),
      ψ p.1 ((extChartAt I y).symm p.2) ∈ (extChartAt I y).source :=
    (hψ.comp_of_eq hc hpt).eventually_mem (by
      simp only [Function.comp_apply, extChartAt_to_inv, hy]
      exact extChartAt_source_mem_nhds y)
  filter_upwards [hc.eventually (hpt ▸ hvel), hsrc] with p hpv hps
  exact (hpv.hasDerivAt_extChartAt_comp hps).congr_deriv
    (VectorField.mpullbackWithin_extChartAt_symm_apply (V p.1) hps).symm

end ChartVelocity

end TauCeti
