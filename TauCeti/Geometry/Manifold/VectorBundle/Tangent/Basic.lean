/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Atlas
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.ExtChartAt
public import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Submersion

/-!
# Tangent-bundle trivializations, coordinate changes on `T(TM)`, and open submanifolds

The canonical tangent-bundle trivialization at a point `x` is built from the chart at `x`, so on
the fibre over `x` itself it is the identity.  This file records that fact in both directions, and
notes that reading a tangent vector through the preferred trivializations of two charts is the
tangent coordinate change between them, which is `C^n` in the base point. Consequently the
differential of the preferred chart at `x` undoes the extension `FiberBundle.extend` of a tangent
vector at `x`, so differentiating a function along that extension near `x` is differentiating its
coordinate expression.

It then computes the coordinate changes of the tangent bundle of the tangent bundle: a tangent
vector `(u, w)` to `TM` at a point with `x`-coordinates `u`, read in the tangent-bundle chart
centred at the zero vector over `x₀`, has base component the tangent coordinate change of `u`, and
fibre component the product-rule sum of the derivative of that coordinate change in the base point
and the coordinate change applied to `w`.  This is the transformation law obeyed by a second-order
vector field on `TM`, such as a geodesic spray, when it is carried between tangent-bundle charts.
On a boundaryless manifold the change of charts of `TM` itself is `(q, u) ↦ (φ q, Dφ_q u)`, for
the change of base charts `φ`.

It then identifies the tangent spaces of an open submanifold with those of its ambient manifold
and shows that, at every point of the open submanifold, the tangent-bundle trivializations and
their inverses agree under that identification.

It then identifies the tangent space of a product manifold with the product of the tangent
spaces of the factors and shows that differentials of product maps act componentwise.
`TauCeti.Geometry.Manifold.VectorBundle.Tangent.Prod.Basic` treats product tangent coordinate
changes and trivializations. For disjoint unions see
`TauCeti.Geometry.Manifold.VectorBundle.Tangent.Sum`.

## Main results

* `TangentBundle.mem_trivializationAt_baseSet_of_mem_extChartAt_source` and
  `TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet`: the source of the extended chart
  at `x`, and the image of its target under the inverse chart, lie in the base set of the
  canonical trivialization at `x`.
* `TangentBundle.chartFrame`: the canonical tangent trivialization of the intrinsic chart source
  at its centre, which covers the whole source
  (`TangentBundle.trivializationAt_chartSource_baseSet`).
* `TangentBundle.extChartAt_symm_eq_tangentMap`: at interior coordinates the inverse
  tangent chart is the tangent map of the inverse base chart.
* `TangentBundle.trivializationAt_snd_eq_tangentCoordChange`: the fibre coordinate at `x` of a
  vector at `y` is the tangent coordinate change from the chart at `y` to the chart at `x`, applied
  to that vector, and `TangentBundle.coe_chartAt_snd` is the same statement for the chart of the
  tangent bundle at a vector.
* `TangentBundle.continuousOn_mk_singleton_prod_univ`: over a single point `x`, the
  identification `T_xM = E` is continuous.
* `TangentBundle.mdifferentiableAt_trivializationAt_symm_apply` and
  `TangentBundle.trivializationAt_symm_apply_self`: a vector field with constant coordinates in
  the canonical trivialization at `x` is differentiable at `x` and takes the value `u` there.
* `TauCeti.Manifold.mfderiv_atlas_eq_continuousLinearMapAt`: the derivative of an atlas chart
  is the actual continuous linear map of its tangent-core trivialization.
* `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self` and
  `TauCeti.Manifold.symmL_trivializationAt_self`: the canonical trivialization at `x` and its
  inverse act as the identity on the fibre over `x`.
* `Filter.EventuallyEq.eventually_mvfderiv_eq_continuousLinearMapAt`: near `x`, a map into the
  model space with the germ of the extended chart at `x` has the canonical trivialization at `x` as
  derivative.
* `TauCeti.Manifold.extChartAt_tangent_self_snd`: in the tangent-bundle chart at `v`, the fibre
  coordinate of `v` is `v` itself.
* `TangentBundle.extChartAt_modelSpace_apply` and `TangentBundle.extChartAt_modelSpace_symm_apply`:
  the charts of the tangent bundle of a model space `E` identify `w ∈ T_q E` with `(q, w)`.
* `TauCeti.Manifold.extChartAt_tangent_symm_mem_baseSet_and_snd`: a point with coordinates `y` in
  the tangent-bundle chart at `v` lies over the base set of the trivialization at `v.proj`, with
  fibre coordinate `y.2` there.
* `TauCeti.Manifold.extend_eq_trivializationAt_symm`: the extension of a tangent vector `w` at `x`
  is the vector field with constant coordinates `w` in the canonical trivialization at `x`.
* `TauCeti.Manifold.inTangentCoordinates_eq_self_of_eq`: a field of linear maps read in the tangent
  coordinates of a point with the same base points is unchanged, and
  `TauCeti.Manifold.inCoordinates_tangentSpace_self` is the same statement for a single map;
  consequently a family of endomorphisms `L u q` continuous in tangent coordinates is continuous
  in `u` for each fixed `q` (`TauCeti.Manifold.continuous_of_continuousAt_inTangentCoordinates`);
  `TauCeti.Manifold.inCoordinates_tangentSpace_congr` replaces the target base points by equal
  points.
* `TauCeti.Manifold.localFrame_trivializationAt_self`: consequently its local frame at `x` is the
  chosen basis of the model space.
* `TauCeti.Manifold.inverse_mfderiv_extChartAt`: the inverse of the differential of an extended
  chart is the inverse of the canonical tangent-bundle trivialization at its centre.
* `TauCeti.Manifold.mfderiv_extChartAt_extend`: the differential of the preferred chart at `x`
  sends the extension `FiberBundle.extend E w` of a tangent vector at `x` back to `w`.
* `TauCeti.Manifold.mvfderiv_extend_eventuallyEq`: consequently, near `x`, differentiating a
  function along that extension is differentiating its coordinate expression along `w`.
* `TauCeti.Manifold.contDiffOn_tangentCoordChange`: the tangent coordinate change between the
  charts at two points is `C^n` on the overlap of their sources, read in the chart at the first
  point.
* `TauCeti.Manifold.contDiffOn_trivializationAt_extChartAt_symm`: the coordinate expression, in the
  preferred trivialization at `a` and through the inverse extended chart, of a `C^n` tangent
  vector field is `C^n`.
* `TauCeti.Manifold.contMDiffAt_tangentCoordChange`: that coordinate change is `C^n` at the base
  point of its first chart, as a map of manifolds into the linear endomorphisms of the model
  space.
* `TauCeti.Manifold.extChartAt_tangent_eq_fderiv` and
  `TauCeti.Manifold.extChartAt_tangent_symm_eventuallyEq`: on a boundaryless manifold, the change
  of tangent-bundle charts is `(q, u) ↦ (φ q, Dφ_q u)` for the change of base charts `φ`.
* `TauCeti.Manifold.tangentCoordChange_tangent_apply`: the coordinate-change formula on the
  tangent bundle of the tangent bundle.
* `TauCeti.Manifold.continuousLinearMapAt_symmL_coordChange`: reading a tangent vector through the
  preferred trivializations of two charts is the tangent coordinate change between them.
* `TauCeti.Manifold.tangentCoordChange_toMatrix`: in a finite basis, this coordinate change is the
  change-of-basis matrix between the corresponding chart-local frames.
* `TauCeti.Manifold.tangentSpaceOpenEquiv`: the canonical continuous linear equivalence between
  the tangent space of an open submanifold and the ambient tangent space.
* `TauCeti.Manifold.mfderiv_subtype_val`: the differential of the inclusion is the canonical
  tangent-space equivalence, so the inclusion has the identity of the model space as derivative
  (`TauCeti.Manifold.hasMFDerivAt_subtype_val`); it is injective
  (`TauCeti.Manifold.mfderiv_subtype_val_injective`) and invertible
  (`TauCeti.Manifold.isInvertible_mfderiv_subtype_val`), and the inclusion of nested open
  submanifolds has the identity of the model space as its differential
  (`TauCeti.Manifold.mfderiv_inclusion_apply`, and
  `TauCeti.Manifold.tangentSpaceOpenEquiv_mfderiv_inclusion_apply` under `tangentSpaceOpenEquiv`).
* `TauCeti.Manifold.tangentMap_subtype_val`: the tangent map of the inclusion under this
  equivalence.
* `TauCeti.Manifold.mvfderiv_subtype_val_apply` and
  `TauCeti.Manifold.injective_mvfderiv_subtype_val`: for an open subset of a normed space, the
  derivative of the inclusion, read in the normed space, fixes each tangent vector.
* `TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq`: the differential of a map between open
  submanifolds is that of any ambient map it restricts; in particular one is the identity exactly
  when the other is (`TauCeti.Manifold.mfderiv_eq_id_iff_of_comp_subtype_val`).
* `TauCeti.Manifold.instT2SpaceTangentBundleModelSpace`: a model space has a Hausdorff tangent
  bundle. It is an instance in the `TauCeti` scope, for model spaces `H` whose Hausdorffness is
  not already an instance; over a Hausdorff manifold the tangent bundle is Hausdorff by the general
  instance `TauCeti.FiberBundle.t2Space_totalSpace`.
* `TauCeti.Manifold.tangentSpaceOpenEquiv_symmL_trivializationAt`: the inverse tangent-bundle
  trivializations of the open submanifold and of the ambient manifold agree through this
  equivalence.
* `TauCeti.Manifold.trivializationAt_tangentSpace_opens_eq` and
  `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_tangentSpaceOpenEquiv_symm`: the
  forward trivializations of the open submanifold and of the ambient manifold agree at every point.
* `TauCeti.Manifold.restrictOpenTangentSpaceBilinear`: restriction of a field of bilinear maps on
  the tangent spaces to an open submanifold, and
  `TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear`: restriction preserves `C^n`
  regularity.
* `TauCeti.Manifold.tangentSpaceProdEquiv`: the canonical continuous linear equivalence between
  the tangent space of a product and the product of the tangent spaces, and
  `TauCeti.Manifold.mk_tangentSpaceProdEquiv_symm`: a point of the tangent bundle of a product is
  the image of the pair of its components under Mathlib's `equivTangentBundleProd`.
* `TauCeti.Manifold.mfderiv_prodMap_apply`: differentials of product maps act componentwise
  under this equivalence.
* `TauCeti.Manifold.isInvertible_mfderiv_prodMap`: the differential of a product map is invertible
  where the differentials of both factors are, and
  `TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_right` is the case `(x, y) ↦ (f x, y)`.
* `TauCeti.Manifold.contMDiff_prod_right_comm` and
  `TauCeti.Manifold.isInvertible_mfderiv_prod_right_comm`: the map `((x, y), z) ↦ ((x, z), y)`
  exchanging the last two factors of a triple product is smooth with invertible differential;
  `TauCeti.Manifold.hasMFDerivAt_prod_right_comm` and
  `TauCeti.Manifold.mfderiv_prod_right_comm_apply` compute that differential as the same exchange
  of the components of a tangent vector.
* `TauCeti.Manifold.hasMFDerivAt_prodAssoc`, `TauCeti.Manifold.mfderiv_prodAssoc`: the differential
  of `Equiv.prodAssoc` is the reassociation of the model space.
* `TauCeti.Manifold.hasMFDerivAt_prodProdProdComm`, `TauCeti.Manifold.mfderiv_prodProdProdComm`:
  the differential of `Equiv.prodProdProdComm` is the exchange of the middle factors of the model
  space.
* `TauCeti.Manifold.tangentSpaceProdEquiv_mfderiv_prodMap_id` and
  `TauCeti.Manifold.isInvertible_mfderiv_prodMap_id_left`: the differential of `(x, t) ↦ (x, φ t)`
  on `M × 𝕜` multiplies the `𝕜`-component by `φ' t`, so it is invertible where `φ' t ≠ 0`.
* `TauCeti.Manifold.tangentEndomorphismOfModel`: a `Cⁿ` field of continuous linear maps on a
  normed space is a `Cⁿ` section of the tangent endomorphism bundle of the model manifold.
-/

public section

open Bundle Filter Manifold Module Set TopologicalSpace
open scoped Bundle Manifold Topology ContDiff

noncomputable section

namespace TangentBundle

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The fibre coordinate at `x` of a vector `v` at `y`, read in the canonical tangent-bundle
trivialization at `x`, is the tangent coordinate change from the chart at `y` to the chart at `x`,
evaluated at `y` and applied to `v`. -/
theorem trivializationAt_snd_eq_tangentCoordChange [IsManifold I 1 M] {x y : M}
    (v : TangentSpace I y) :
    (trivializationAt E (TangentSpace I) x ⟨y, v⟩).2 =
      tangentCoordChange I y x y v := by
  rw [TangentBundle.trivializationAt_apply, tangentCoordChange_def]
  rfl

/-- A point of the source of the extended chart at `x` lies in the base set of the canonical
tangent-bundle trivialization at `x`. -/
theorem mem_trivializationAt_baseSet_of_mem_extChartAt_source [IsManifold I 1 M] {x y : M}
    (hy : y ∈ (extChartAt I x).source) :
    y ∈ (trivializationAt E (TangentSpace I) x).baseSet := by
  rwa [TangentBundle.trivializationAt_baseSet, ← extChartAt_source I]

/-- The inverse of the extended chart at `x` sends its target into the base set of the canonical
tangent-bundle trivialization at `x`. -/
theorem extChartAt_symm_mem_trivializationAt_baseSet [IsManifold I 1 M] {x : M} {z : E}
    (hz : z ∈ (extChartAt I x).target) :
    (extChartAt I x).symm z ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
  mem_trivializationAt_baseSet_of_mem_extChartAt_source ((extChartAt I x).map_target hz)

/-- At a point of the chart target interior to the model range, the inverse tangent
chart acts by the tangent map of the inverse base chart. -/
theorem extChartAt_symm_eq_tangentMap [IsManifold I 1 M] (p : TangentBundle I M)
    {y : E} (hy : y ∈ (extChartAt I p.proj).target) (hI : range I ∈ 𝓝 y) (u : E) :
    (extChartAt I.tangent p).symm (y, u) =
      tangentMap 𝓘(𝕜, E) I (extChartAt I p.proj).symm ⟨y, u⟩ := by
  have hb := extChartAt_symm_mem_trivializationAt_baseSet (I := I) (x := p.proj) hy
  rw [Bundle.extChartAt_symm_apply_of_mem_baseSet p (IB := I) hb u,
    ← Bundle.Trivialization.symmL_apply _ (R := 𝕜) hb,
    symmL_trivializationAt (I := I) (x₀ := p.proj) (x := (extChartAt I p.proj).symm y) hb,
    (extChartAt I p.proj).right_inv hy, mfderivWithin_of_mem_nhds hI]
  -- Over the model space the tangent vector based at `y` has fibre coordinate `u : E`.
  rw [tangentMap]
  rfl

/-- The canonical tangent trivialization of an intrinsic chart source covers that whole source. -/
theorem trivializationAt_chartSource_baseSet [IsManifold I 1 M] (x : M) :
    (trivializationAt E (TangentSpace I :
      (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M) → Type _)
        (⟨x, mem_chart_source H x⟩ :
          (⟨(chartAt H x).source, (chartAt H x).open_source⟩ : TopologicalSpace.Opens M))).baseSet =
      Set.univ := by
  ext y
  simp only [TangentBundle.trivializationAt_baseSet, TopologicalSpace.Opens.chartAt_eq,
    OpenPartialHomeomorph.subtypeRestr_source, Set.mem_preimage, Set.mem_univ, iff_true]
  exact y.property

/-- The tangent frame of the intrinsic chart source at its centre; it covers the whole source
(`TangentBundle.trivializationAt_chartSource_baseSet`). -/
abbrev chartFrame [IsManifold I 1 M] (x : M) :=
  trivializationAt E (TangentSpace I : TauCeti.chartSource (H := H) x → Type _)
    (⟨x, mem_chart_source H x⟩ : TauCeti.chartSource (H := H) x)

/-- Every point of an intrinsic chart source lies in the base set of its tangent frame. -/
theorem mem_chartFrame_baseSet [IsManifold I 1 M] (x : M) (y : TauCeti.chartSource (H := H) x) :
    y ∈ (chartFrame (I := I) x).baseSet :=
  (trivializationAt_chartSource_baseSet (I := I) x).symm ▸ Set.mem_univ _

/-- The second component of the chart of a tangent bundle at `q`, read at any point `p`: it is the
tangent coordinate change from the chart at the base point of `p` to the chart at the base point
of `q`, applied to the fibre component of `p`.  Together with `TangentBundle.coe_chartAt_fst`
this describes the tangent-bundle charts completely. -/
@[simp, mfld_simps]
theorem coe_chartAt_snd [IsManifold I 1 M] {p q : TangentBundle I M} :
    (chartAt (ModelProd H E) q p).2 =
      tangentCoordChange I p.proj q.proj p.proj p.snd := by
  -- After unfolding the tangent-bundle chart, the fibre-to-model-space conversion is
  -- definitionally the tangent coordinate change; no separate conversion lemma is needed.
  rw [TangentBundle.chartAt]
  rfl

/-- Over a single point `x`, the identification `T_xM = E` is continuous: `(y, v) ↦ v ∈ T_yM` is
continuous on `{x} × E`. -/
theorem continuousOn_mk_singleton_prod_univ [IsManifold I 1 M] (x : M) :
    ContinuousOn (fun q : M × E ↦ (⟨q.1, q.2⟩ : TangentBundle I M)) ({x} ×ˢ univ) :=
  ((FiberBundle.continuous_totalSpaceMk E (TangentSpace I : M → Type _) x).comp
    continuous_snd).continuousOn.congr fun q hq ↦ by rw [mem_singleton_iff.1 hq.1]; rfl

end TangentBundle

namespace TauCeti.Manifold

variable
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

section BasePoint

variable [IsManifold I 1 M]

/-- The derivative of an atlas chart reads tangent vectors in that chart's core trivialization. -/
theorem mfderiv_atlas_eq_continuousLinearMapAt (e : atlas H M) {x : M}
    (hx : x ∈ e.val.source) :
    mfderiv I I e.val x =
      ((tangentBundleCore I M).localTriv e).continuousLinearMapAt 𝕜 x := by
  rw [(tangentBundleCore I M).localTriv_continuousLinearMapAt hx,
    (mdifferentiableAt_atlas e.property hx).mfderiv]
  simp only [writtenInExtChartAt, extChartAt_self_eq]
  rw [tangentBundleCore_coordChange, tangentBundleCore_indexAt, achart_val]
  simp only [extChartAt, OpenPartialHomeomorph.extend_coe, Function.comp_assoc]
  -- At this foundational bridge, both implementation casts identify the tangent fibre with E.
  ext v
  simp only [ContinuousLinearMap.comp_apply, tangentSpaceCastModel]
  rfl

/-- Read in the canonical trivialization at `x`, a tangent vector at `x` itself is its own
coordinate vector: the trivialization is built from the chart at `x`, whose transition function
with itself has derivative the identity. -/
@[simp]
theorem continuousLinearMapAt_trivializationAt_self (x : M) (v : TangentSpace I x) :
    (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x v = v := by
  rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

/-- Near `x`, a map `f` into the model space with the germ of the extended chart at `x` has as
derivative the canonical tangent trivialization at `x`: it reads tangent vectors in the chart at
`x`. At `x` itself this is `TauCeti.mvfderiv_apply_of_eventuallyEq_extChartAt`. -/
theorem _root_.Filter.EventuallyEq.eventually_mvfderiv_eq_continuousLinearMapAt {f : M → E}
    {x : M} (hf : f =ᶠ[𝓝 x] extChartAt I x) :
    ∀ᶠ y in 𝓝 x,
      mvfderiv I f y = (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 y := by
  filter_upwards [hf.eventuallyEq_nhds,
    (chartAt H x).open_source.mem_nhds (mem_chart_source H x)] with y hfy hy
  ext v
  rw [hfy.mvfderiv_eq, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply,
    NormedSpace.fromTangentSpace_apply, ← TangentBundle.continuousLinearMapAt_trivializationAt hy]
  -- The two sides differ only in reading the tangent space of `E` at the chart image of `y` as `E`.
  rfl

/-- In its own preferred chart, a tangent vector `z` has coordinates the chart image of its base
point and its own fibre coordinate. -/
theorem _root_.TangentBundle.extChartAt_self (z : TangentBundle I M) :
    extChartAt I.tangent z z = (extChartAt I z.proj z.proj, (z.snd : E)) := by
  simp only [FiberBundle.extChartAt, PartialEquiv.coe_trans, Function.comp_apply,
    PartialEquiv.prod_coe, PartialEquiv.refl_coe, id_eq,
    OpenPartialHomeomorph.coe_toPartialEquiv, Trivialization.coe_coe,
    TangentBundle.trivializationAt_fst]
  refine Prod.ext rfl ?_
  exact ((trivializationAt E (TangentSpace I) z.proj).continuousLinearMapAt_apply_of_mem (R := 𝕜)
    (FiberBundle.mem_baseSet_trivializationAt' z.proj) z.snd).symm.trans
    (continuousLinearMapAt_trivializationAt_self z.proj z.snd)

/-- The inverse form of `TauCeti.Manifold.continuousLinearMapAt_trivializationAt_self`: over its
own base point, the inverse of the canonical trivialization is the identity. -/
@[simp]
theorem symmL_trivializationAt_self (x : M) (v : E) :
    (trivializationAt E (TangentSpace I) x).symmL 𝕜 x v = v := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H x)]
  exact (tangentBundleCore I M).coordChange_self (achart H x) x (mem_chart_source H x) v

/-- In the tangent-bundle chart at `v`, the fibre coordinate of `v` itself is `v`: the chart reads
fibres through the tangent coordinate change from the chart at `v.proj` to itself, which is the
identity at `v.proj`. -/
theorem extChartAt_tangent_self_snd (v : TangentBundle I M) :
    (extChartAt I.tangent v v).2 = v.snd := by
  simp only [extChartAt_coe, Function.comp_apply, modelWithCorners_prod_coe, Prod.map_snd,
    modelWithCornersSelf_coe, id_eq, TangentBundle.coe_chartAt_snd]
  exact tangentCoordChange_self (mem_extChartAt_source v.proj)

/-- Every chart of the tangent bundle of the model space `E` reads a tangent vector `w ∈ T_q E` as
the pair `(q, w)`. -/
theorem _root_.TangentBundle.extChartAt_modelSpace_apply (v w : TangentBundle 𝓘(𝕜, E) E) :
    extChartAt 𝓘(𝕜, E).tangent v w = ((w.proj, w.snd) : E × E) := by
  rw [extChartAt_coe, tangentBundle_model_space_coe_chartAt, modelWithCorners_prod_coe,
    modelWithCornersSelf_coe, Prod.map_id]
  -- The left side is `(id ∘ TotalSpace.toProd E E) w`, definitionally `TotalSpace.toProd E E w`.
  exact TotalSpace.toProd_apply E E w

/-- The inverse of every chart of the tangent bundle of the model space `E` sends the pair
`(q, w)` to the tangent vector `w ∈ T_q E`. -/
theorem _root_.TangentBundle.extChartAt_modelSpace_symm_apply (v : TangentBundle 𝓘(𝕜, E) E)
    (y : E × E) :
    (extChartAt 𝓘(𝕜, E).tangent v).symm y = (⟨y.1, y.2⟩ : TangentBundle 𝓘(𝕜, E) E) := by
  rw [extChartAt_coe_symm, tangentBundle_model_space_coe_chartAt_symm,
    modelWithCorners_prod_coe_symm, modelWithCornersSelf_coe_symm, Prod.map_id]
  exact TotalSpace.ext (TotalSpace.toProd_symm_apply_proj E E y)
    (heq_of_eq (TotalSpace.toProd_symm_apply_snd E E y))

/-- A point with coordinates `y` in the tangent-bundle chart at `v` lies over the base set of the
trivialization at `v.proj`, and its fibre coordinate there is `y.2`. -/
theorem extChartAt_tangent_symm_mem_baseSet_and_snd (v : TangentBundle I M) {y : E × E}
    (hy : y ∈ (extChartAt I.tangent v).target) :
    ((extChartAt I.tangent v).symm y).proj ∈ (trivializationAt E (TangentSpace I) v.proj).baseSet ∧
      (trivializationAt E (TangentSpace I) v.proj ((extChartAt I.tangent v).symm y)).2 = y.2 := by
  set w := (extChartAt I.tangent v).symm y
  have hb : w.proj ∈ (trivializationAt E (TangentSpace I) v.proj).baseSet :=
    Bundle.proj_extChartAt_symm v hy ▸ TangentBundle.extChartAt_symm_mem_trivializationAt_baseSet
      (Bundle.fst_mem_extChartAt_target v hy)
  refine ⟨hb, ?_⟩
  rw [← (extChartAt I.tangent v).right_inv hy, Bundle.extChartAt_apply_of_mem_baseSet v hb]

/-- The vector field with constant coordinates `u` in the trivialization of the tangent bundle at
`x` takes the value `u` at `x`. -/
@[simp]
theorem _root_.TangentBundle.trivializationAt_symm_apply_self (x : M) (u : E) :
    (trivializationAt E (TangentSpace I) x).symm x u = u := by
  rw [← (trivializationAt E (TangentSpace I) x).symmL_apply (R := 𝕜)
    (FiberBundle.mem_baseSet_trivializationAt' x) u]
  exact symmL_trivializationAt_self x u

/-- The extension `FiberBundle.extend E w` of a tangent vector `w` at `x` is the vector field with
constant coordinates `w` in the canonical trivialization of the tangent bundle at `x`. -/
theorem extend_eq_trivializationAt_symm {x : M} (w : TangentSpace I x) :
    FiberBundle.extend E w = fun y ↦ (trivializationAt E (TangentSpace I) x).symm y w := by
  have hw : (trivializationAt E (TangentSpace I) x ⟨x, w⟩).2 = w := by
    rw [← (trivializationAt E (TangentSpace I) x).continuousLinearMapAt_apply_of_mem (R := 𝕜)
      (FiberBundle.mem_baseSet_trivializationAt' x)]
    exact continuousLinearMapAt_trivializationAt_self x w
  funext y
  simp only [FiberBundle.extend, hw]

/-- The vector field with constant coordinates `u` in the trivialization of the tangent bundle at
`x` is differentiable at `x`. -/
theorem _root_.TangentBundle.mdifferentiableAt_trivializationAt_symm_apply (x : M) (u : E) :
    MDiffAt (T% (fun y ↦ (trivializationAt E (TangentSpace I) x).symm y u :
      Π y : M, TangentSpace I y)) x := by
  have h := FiberBundle.mdifferentiableAt_extend (I := I) (V := TangentSpace I) (x := x) E u
  rwa [extend_eq_trivializationAt_symm (I := I) (x := x) u] at h

/-- A linear map between tangent spaces, read in the canonical trivializations at its own base
points, is unchanged. -/
@[simp]
theorem inCoordinates_tangentSpace_self {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] (x : M) (y : M')
    (ϕ : TangentSpace I x →L[𝕜] TangentSpace I' y) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace I') x x y y ϕ = ϕ := by
  ext v
  simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
    symmL_trivializationAt_self]
  exact continuousLinearMapAt_trivializationAt_self y (ϕ v)

/-- Reading a linear map between tangent spaces in the canonical trivializations is unchanged when
the target base points are replaced by equal points. Every tangent space is the model space, so the
same map can be read with either choice. -/
theorem inCoordinates_tangentSpace_congr {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M'] {x₀ x : M}
    {y₀ y y₀' y' : M'} (hy : y = y') (hy₀ : y₀ = y₀')
    (ϕ : TangentSpace I x →L[𝕜] TangentSpace I' y) :
    ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace I') x₀ x y₀ y ϕ =
      ContinuousLinearMap.inCoordinates E (TangentSpace I) E' (TangentSpace I') x₀ x y₀' y' ϕ := by
  subst hy hy₀
  rfl

/-- At a point `x` whose base points `f x` and `g x` agree with those of `x₀`, reading `ϕ x` in the
tangent coordinates of `x₀` changes nothing: both coordinate changes are from a chart to itself. -/
theorem inTangentCoordinates_eq_self_of_eq {E' H' M' N : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [IsManifold I' 1 M'] (f : N → M) (g : N → M')
    (ϕ : Π x : N, TangentSpace I (f x) →L[𝕜] TangentSpace I' (g x)) {x₀ x : N}
    (hf : f x = f x₀) (hg : g x = g x₀) :
    inTangentCoordinates I I' f g ϕ x₀ x = ϕ x := by
  rw [inTangentCoordinates, ← hf, ← hg, inCoordinates_tangentSpace_self]

/-- **A family of endomorphisms continuous in tangent coordinates is continuous in time.** If the
endomorphisms `L u q` of `T_{i q} M` are jointly continuous in `(u, q)` in tangent coordinates,
then `u ↦ L u q` is continuous for each `q`: at points with the same `q`, reading in the tangent
coordinates of `(u₀, q)` changes nothing. -/
theorem continuous_of_continuousAt_inTangentCoordinates {T Q : Type*} [TopologicalSpace T]
    [TopologicalSpace Q] {i : Q → M}
    {L : T → (q : Q) → TangentSpace I (i q) →L[𝕜] TangentSpace I (i q)}
    (hL : ∀ p₀ : T × Q, ContinuousAt
      (inTangentCoordinates I I (fun p : T × Q ↦ i p.2) (fun p ↦ i p.2)
        (fun p ↦ L p.1 p.2) p₀) p₀) (q : Q) :
    Continuous fun u ↦ (L u q : E →L[𝕜] E) := continuous_iff_continuousAt.2 fun u₀ ↦
  ((hL (u₀, q)).comp (f := fun u : T ↦ (u, q))
    (continuous_id.prodMk continuous_const).continuousAt).congr
    (Eventually.of_forall fun _ ↦ inTangentCoordinates_eq_self_of_eq _ _ _ rfl rfl)

/-- The differential of the extended chart at `x₀`, at a point `x` of its source, is inverted by
the inverse of the canonical tangent-bundle trivialization at `x₀`.  This is the inverse form of
`TangentBundle.symmL_trivializationAt`. -/
theorem inverse_mfderiv_extChartAt (x₀ : M) {x : M} (hx : x ∈ (extChartAt I x₀).source) :
    (mfderiv% (extChartAt I x₀) x).inverse =
      (trivializationAt E (TangentSpace I) x₀).symmL 𝕜 x := by
  rw [ContinuousLinearMap.inverse_eq
    (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hx)
    (mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' hx),
    ← TangentBundle.symmL_trivializationAt (by simpa using hx)]

end BasePoint

section Extend

variable [IsManifold I 1 M] {x : M}

/-- On the source of the preferred chart at `x`, the derivative of `extChartAt I x` sends the
extension `FiberBundle.extend E w` of a tangent vector `w` at `x` back to `w`. -/
theorem mfderiv_extChartAt_extend {y : M} (w : TangentSpace I x)
    (hy : y ∈ (chartAt H x).source) :
    mfderiv I 𝓘(𝕜, E) (extChartAt I x) y (FiberBundle.extend E w y) = w := by
  set t := trivializationAt E (TangentSpace I) x
  have hyt : y ∈ t.baseSet := by simpa [t] using hy
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt hy, extend_eq_trivializationAt_symm]
  exact (congrArg _ (t.symmL_apply (R := 𝕜) hyt w).symm).trans (t.continuousLinearMapAt_symmL hyt w)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Near an interior point `x`, the derivative of a function `f` along the extension of a tangent
vector `w` at `x` is the derivative of the coordinate expression of `f` along `w`, read through the
preferred chart. Where `f` is not differentiable both sides are `0`, so no regularity of `f` is
needed. -/
theorem mvfderiv_extend_eventuallyEq (f : M → F) (hx : I.IsInteriorPoint x)
    (w : TangentSpace I x) :
    (fun y ↦ mvfderiv I f y (FiberBundle.extend E w y)) =ᶠ[𝓝 x]
      (fun z ↦ fderiv 𝕜 (f ∘ (extChartAt I x).symm) z w) ∘ extChartAt I x := by
  have hint : ∀ᶠ y in 𝓝 x, extChartAt I x y ∈ interior (range I) :=
    (continuousAt_extChartAt x).preimage_mem_nhds (isOpen_interior.mem_nhds hx)
  filter_upwards [chart_source_mem_nhds H x, hint] with y hy hyi
  have hy' : y ∈ (extChartAt I x).source := by simpa using hy
  rw [Function.comp_apply, mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply]
  by_cases hdy : DifferentiableAt 𝕜 (f ∘ (extChartAt I x).symm) (extChartAt I x y)
  · rw [TauCeti.mfderiv_eq_fderiv_comp_mfderiv_extChartAt hy' hdy]
    exact (NormedSpace.fromTangentSpace_apply _ _).trans
      (congrArg _ (mfderiv_extChartAt_extend w hy))
  · have hmd : ¬ MDifferentiableAt I 𝓘(𝕜, F) f y := fun hm ↦ hdy <| by
      have h := (mdifferentiableAt_iff_source_of_mem_source hy).1 hm
      rw [mdifferentiableWithinAt_iff_differentiableWithinAt] at h
      exact h.differentiableAt (mem_interior_iff_mem_nhds.mp hyi)
    rw [mfderiv_zero_of_not_mdifferentiableAt hmd, fderiv_zero_of_not_differentiableAt hdy]
    -- Both sides are zero, read through the tangent-space identification, which is the identity.
    rfl

end Extend

section TrivializationCoordinates

/-- If a tangent vector field is `C^n` on `V`, then its coordinate expression in the preferred
trivialization of the tangent bundle at `a`, read through the inverse extended chart, is `C^n` on
the points of the chart target which lie over `V`. -/
theorem contDiffOn_trivializationAt_extChartAt_symm {n : ℕ∞ω} [IsManifold I (n + 1) M]
    (v : (x : M) → TangentSpace I x) (a : M) {V : Set M} :
    haveI : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
    ContMDiffOn I I.tangent n (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) V →
    ContDiffOn 𝕜 n (fun z ↦ (trivializationAt E (TangentSpace I) a
      (⟨(extChartAt I a).symm z, v ((extChartAt I a).symm z)⟩ : TangentBundle I M)).2)
      ((extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' V) := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  have _ : IsManifold I n M := IsManifold.of_le (n := n + 1) le_self_add
  have _ : ContMDiffVectorBundle n E (TangentSpace I : M → Type _) I :=
    TangentBundle.contMDiffVectorBundle
  intro hv
  let e := trivializationAt E (TangentSpace I) a
  let W := (extChartAt I a).target ∩ (extChartAt I a).symm ⁻¹' V
  have hsection : ContMDiffOn (modelWithCornersSelf 𝕜 E) I.tangent n
      ((fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∘ (extChartAt I a).symm)
      W := hv.comp
    ((contMDiffOn_extChartAt_symm a).mono inter_subset_left)
    (fun _ hz ↦ hz.2)
  have hmap : MapsTo
      ((fun x ↦ (⟨x, v x⟩ : TangentBundle I M)) ∘ (extChartAt I a).symm)
      W e.source := by
    intro z hz
    rw [TangentBundle.trivializationAt_source]
    -- Membership in this preimage reduces definitionally by projecting the displayed
    -- tangent-bundle point to its base point; there is no separate projection lemma to apply.
    change (extChartAt I a).symm z ∈ (chartAt H a).source
    simpa only [extChartAt_source] using (extChartAt I a).map_target hz.1
  have hcoord := ((e.contMDiffOn_iff hmap).mp hsection).2
  simpa only [Function.comp_apply] using hcoord.contDiffOn

end TrivializationCoordinates

section TangentChart

/-- The tangent coordinate change between the charts at `x` and `y` is `C^n` on the overlap of
the two chart sources, read in the chart at `x`.  This is Mathlib's
`contDiffOn_fderiv_coord_change` for the preferred charts at two points. -/
theorem contDiffOn_tangentCoordChange {n : ℕ∞ω} [IsManifold I (n + 1) M] (x y : M) :
    haveI : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
    ContDiffOn 𝕜 n (fun a : E => tangentCoordChange I x y ((extChartAt I x).symm a))
      (((extChartAt I x).symm ≫ extChartAt I y).source) := by
  have _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
  refine (contDiffOn_fderiv_coord_change (𝕜 := 𝕜) (n := n) (I := I) (M := M)
    (achart H x) (achart H y)).congr (fun a ha => ?_)
  have ha2 : a ∈ (extChartAt I x).target := by
    rw [PartialEquiv.trans_source] at ha
    exact ha.1
  rw [tangentCoordChange_def, (extChartAt I x).right_inv ha2]
  rfl

/-- The tangent coordinate change between the charts at `x` and `y` is `C^n` at `x`, as a map of
manifolds into the continuous linear endomorphisms of the model space. -/
theorem contMDiffAt_tangentCoordChange {n : ℕ∞ω} [IsManifold I (n + 1) M] {x y : M}
    (hy : x ∈ (extChartAt I y).source) :
    haveI : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
    ContMDiffAt I 𝓘(𝕜, E →L[𝕜] E) n (tangentCoordChange I x y) x :=
  ((tangentBundleCore.isContMDiff (I := I) (M := M) (n := n)).contMDiffOn_coordChange
    (achart H x) (achart H y)).contMDiffAt (by
      simp only [tangentBundleCore_baseSet, coe_achart, ← extChartAt_source I]
      exact Filter.inter_mem (extChartAt_source_mem_nhds x) (extChartAt_source_mem_nhds' hy))

/-! ### Coordinate changes on the tangent of the tangent bundle -/

/-- A point of `TM` in the common domain of the tangent charts at `z` and `q` is sent by the
change from the chart at `z` to the chart at `q` to the pair consisting of the base coordinate
change and the fibre coordinate change. -/
private theorem extChartAt_tangent_symm_trans_eq [IsManifold I 1 M] (z q : TangentBundle I M)
    {a : E × E}
    (ha : a ∈ ((extChartAt I.tangent z).symm ≫ extChartAt I.tangent q).source) :
    extChartAt I.tangent q ((extChartAt I.tangent z).symm a) =
      (extChartAt I q.proj ((extChartAt I z.proj).symm a.1),
        tangentCoordChange I z.proj q.proj ((extChartAt I z.proj).symm a.1) a.2) := by
  change a ∈ ((extChartAt I.tangent z).symm ≫ extChartAt I.tangent q).source at ha
  let b := (extChartAt I.tangent z).symm a
  have ha_target : a ∈ (extChartAt I.tangent z).target := ha.1
  have hbzT : b ∈ (extChartAt I.tangent z).source :=
    (extChartAt I.tangent z).map_target ha_target
  have hbqT : b ∈ (extChartAt I.tangent q).source := ha.2
  have hbz : b.proj ∈ (extChartAt I z.proj).source := by
    rw [extChartAt_source] at hbzT ⊢
    exact (TangentBundle.mem_chart_source_iff b z).1 hbzT
  have hbq : b.proj ∈ (extChartAt I q.proj).source := by
    rw [extChartAt_source] at hbqT ⊢
    exact (TangentBundle.mem_chart_source_iff b q).1 hbqT
  have hright : extChartAt I.tangent z b = a :=
    (extChartAt I.tangent z).right_inv ha_target
  -- A tangent-bundle chart is a product of the base chart and the fibre coordinate change.
  -- Projecting `hright` exposes those two definitional components.
  have hbase : extChartAt I z.proj b.proj = a.1 := by
    have h := congrArg Prod.fst hright
    change extChartAt I z.proj b.proj = a.1 at h
    exact h
  have hfiber : tangentCoordChange I b.proj z.proj b.proj b.snd = a.2 := by
    have h := congrArg Prod.snd hright
    change tangentCoordChange I b.proj z.proj b.proj b.snd = a.2 at h
    exact h
  have hy : (extChartAt I z.proj).symm a.1 = b.proj := by
    rw [← hbase]
    exact (extChartAt I z.proj).left_inv hbz
  have hsecond : (extChartAt I.tangent q b).2 =
      tangentCoordChange I z.proj q.proj b.proj a.2 := by
    rw [← hfiber]
    have hcomp := tangentCoordChange_comp (I := I) (w := b.proj) (x := z.proj)
      (y := q.proj) (z := b.proj) (v := b.snd)
      ⟨⟨mem_extChartAt_source b.proj, hbz⟩, hbq⟩
    -- The domain and codomain tangent spaces are modelled by `E`; expose that representation to
    -- apply the coordinate-change composition theorem.
    change tangentCoordChange I b.proj q.proj b.proj b.snd = _
    exact hcomp.symm
  -- Compare the two product coordinates separately.
  apply Prod.ext
  · change extChartAt I q.proj b.proj = extChartAt I q.proj ((extChartAt I z.proj).symm a.1)
    rw [hy]
  · change (extChartAt I.tangent q b).2 =
      tangentCoordChange I z.proj q.proj ((extChartAt I z.proj).symm a.1) a.2
    simpa only [hy] using hsecond

/-- **Transition maps of the tangent bundle.** For a boundaryless model, a tangent vector `w` in
the sources of the tangent charts at `w₀` and `w₁` has coordinates `(φ q, Dφ_q u)` in the chart at
`w₁`, where `(q, u)` are its coordinates in the chart at `w₀` and `φ` is the change of base charts
from `w₀.proj` to `w₁.proj`. -/
theorem extChartAt_tangent_eq_fderiv [IsManifold I 1 M] [I.Boundaryless]
    {w₀ w₁ w : TangentBundle I M} (h₀ : w ∈ (extChartAt I.tangent w₀).source)
    (h₁ : w ∈ (extChartAt I.tangent w₁).source) :
    extChartAt I.tangent w₁ w =
      ((extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm) (extChartAt I.tangent w₀ w).1,
        fderiv 𝕜 (extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm)
          (extChartAt I.tangent w₀ w).1 (extChartAt I.tangent w₀ w).2) := by
  set a := extChartAt I.tangent w₀ w
  have haT : a ∈ (extChartAt I.tangent w₀).target := (extChartAt I.tangent w₀).map_source h₀
  have ha : a ∈ ((extChartAt I.tangent w₀).symm ≫ extChartAt I.tangent w₁).source := by
    rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
    refine ⟨haT, ?_⟩
    rw [mem_preimage, (extChartAt I.tangent w₀).left_inv h₀]
    exact h₁
  have h := extChartAt_tangent_symm_trans_eq w₀ w₁ ha
  rw [(extChartAt I.tangent w₀).left_inv h₀] at h
  have ha₁ : a.1 ∈ (extChartAt I w₀.proj).target := by
    rw [FiberBundle.extChartAt_target] at haT
    exact haT.1.1
  rw [h, tangentCoordChange_def, (extChartAt I w₀.proj).right_inv ha₁, I.range_eq_univ,
    fderivWithin_univ]
  -- The fibre coordinate change is the derivative applied to `a.2`, read in `E`.
  rfl

/-- **Changes of tangent-bundle charts, near a point.** For a boundaryless model, near the
coordinates in the chart at `w₀` of a tangent vector `w` in the sources of the tangent charts at
`w₀` and `w₁`, the inverse of the chart at `w₀` is the inverse of the chart at `w₁` precomposed with
`(q, u) ↦ (φ q, Dφ_q u)`, where `φ` is the change of base charts from `w₀.proj` to `w₁.proj`. -/
theorem extChartAt_tangent_symm_eventuallyEq [IsManifold I 1 M] [I.Boundaryless]
    {w₀ w₁ w : TangentBundle I M} (h₀ : w ∈ (extChartAt I.tangent w₀).source)
    (h₁ : w ∈ (extChartAt I.tangent w₁).source) :
    (extChartAt I.tangent w₀).symm =ᶠ[𝓝 (extChartAt I.tangent w₀ w)] fun y ↦
      (extChartAt I.tangent w₁).symm
        ((extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm) y.1,
          fderiv 𝕜 (extChartAt I w₁.proj ∘ (extChartAt I w₀.proj).symm) y.1 y.2) := by
  filter_upwards [extChartAt_target_mem_nhds' ((extChartAt I.tangent w₀).map_source h₀),
    extChartAt_preimage_mem_nhds' h₀ (extChartAt_source_mem_nhds' h₁)] with y hy hy'
  have hw := extChartAt_tangent_eq_fderiv ((extChartAt I.tangent w₀).map_target hy) hy'
  rw [(extChartAt I.tangent w₀).right_inv hy] at hw
  rw [← hw, (extChartAt I.tangent w₁).left_inv hy']

private theorem tangentCoordChange_tangent_eventuallyEq [IsManifold I 1 M] {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : E) :
    ((extChartAt I.tangent (TotalSpace.mk' E x₀ 0) : TangentBundle I M → E × E) ∘
        (extChartAt I.tangent (TotalSpace.mk' E x
          ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u))).symm) =ᶠ[nhdsWithin
          (extChartAt I.tangent
            (TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u))
            (TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u)))
            (range I.tangent)]
      fun a ↦
        let y := (extChartAt I x).symm a.1
        (extChartAt I x₀ y, tangentCoordChange I x x₀ y a.2) := by
  let z : TangentBundle I M :=
    TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u)
  let q : TangentBundle I M := TotalSpace.mk' E x₀ 0
  let p := extChartAt I.tangent z z
  let G := (extChartAt I.tangent q : TangentBundle I M → E × E) ∘
    (extChartAt I.tangent z).symm
  let T : E × E → E × E := fun a ↦
    let y := (extChartAt I x).symm a.1
    (extChartAt I x₀ y, tangentCoordChange I x x₀ y a.2)
  -- There is no rewriting lemma that folds the four local abbreviations in this `EventuallyEq`;
  -- expose their definitional expansion so the chart-source argument can use the shorter names.
  change G =ᶠ[nhdsWithin p (range I.tangent)] T
  have hz : z ∈ (chartAt (ModelProd H E) z).source := mem_chart_source _ _
  have hzq : z ∈ (chartAt (ModelProd H E) q).source := by
    rw [TangentBundle.mem_chart_source_iff (I := I) (M := M)]
    rw [← extChartAt_source I x₀]
    exact hx₀
  have hN := (I.tangent.extendCoordChange_source_mem_nhdsWithin'
    (e := chartAt (ModelProd H E) z) (e' := chartAt (ModelProd H E) q) hz hzq)
  filter_upwards [hN] with a ha
  exact extChartAt_tangent_symm_trans_eq z q ha

private theorem fderivWithin_tangentCoordChange_tangent_model [IsManifold I 2 M] {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u w : E) :
    (fderivWithin 𝕜 (fun a : E × E ↦
        (extChartAt I x₀ ((extChartAt I x).symm a.1),
          tangentCoordChange I x x₀ ((extChartAt I x).symm a.1) a.2))
      (range I ×ˢ univ) (extChartAt I x x, u)) (u, w) =
      (tangentCoordChange I x x₀ x u,
        mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y u) x
            ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u) +
          tangentCoordChange I x x₀ x w) := by
  let a₀ := extChartAt I x x
  let F : E → E := fun a ↦ extChartAt I x₀ ((extChartAt I x).symm a)
  let C : E → E →L[𝕜] E := fun a ↦ tangentCoordChange I x x₀ ((extChartAt I x).symm a)
  have ha₀ : a₀ ∈ ((extChartAt I x).symm ≫ extChartAt I x₀).source := by
    rw [PartialEquiv.trans_source]
    exact ⟨(extChartAt I x).map_source (mem_extChartAt_source x), by
      -- `PartialEquiv.trans_source` leaves this as preimage membership; there is no chart lemma
      -- rewriting that wrapper, so expose its defining application before using
      -- `extChartAt_to_inv`.
      change (extChartAt I x).symm a₀ ∈ (extChartAt I x₀).source
      simpa only [a₀, extChartAt_to_inv] using hx₀⟩
  have hF : DifferentiableWithinAt 𝕜 F (range I) a₀ :=
    (contDiffWithinAt_ext_coord_change x₀ x ha₀).differentiableWithinAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  -- Normalize `2` to the `1 + 1` instance expected by `contMDiffAt_tangentCoordChange` below.
  let hI₂ : IsManifold I (1 + 1) M := inferInstanceAs (IsManifold I 2 M)
  have hCMD : MDifferentiableAt I 𝓘(𝕜, E →L[𝕜] E)
      (tangentCoordChange I x x₀) x :=
    (@contMDiffAt_tangentCoordChange 𝕜 _ E _ _ H _ I M _ _ 1 hI₂ x x₀ hx₀).mdifferentiableAt
      one_ne_zero
  have hC : DifferentiableWithinAt 𝕜 C (range I) a₀ := by
    have h := (mdifferentiableAt_iff (tangentCoordChange I x x₀) x).1 hCMD |>.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe] at h
    -- With a model-space target, `writtenInExtChartAt` reduces to `C`; expose that reduction so
    -- the ordinary differentiability statement can be reused below.
    change DifferentiableWithinAt 𝕜 C (range I) a₀ at h
    exact h
  have huniqBase : UniqueDiffWithinAt 𝕜 (range I) a₀ := I.uniqueDiffWithinAt_image
  change (fderivWithin 𝕜 (fun a : E × E ↦ (F a.1, C a.1 a.2))
    (range I ×ˢ univ) (a₀, u)) (u, w) = _
  rw [TauCeti.fderivWithin_prodMk_fst_clm_apply_snd hF hC huniqBase]
  simp only [C, a₀, extChartAt_to_inv]
  have hFderiv : fderivWithin 𝕜 F (range I) a₀ = tangentCoordChange I x x₀ x := by
    rw [tangentCoordChange_def]
    rfl
  rw [hFderiv]
  have hMDu : MDifferentiableAt I 𝓘(𝕜, E)
      (fun y ↦ tangentCoordChange I x x₀ y u) x :=
    hCMD.clm_apply mdifferentiableAt_const
  have hCuDeriv := fderivWithin_clm_apply huniqBase hC
    (differentiableWithinAt_const (c := u))
  have hCuDerivApp := congrArg (fun L : E →L[𝕜] E ↦ L u) hCuDeriv
  have hMv : mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y u) x
      ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x u) =
      fderivWithin 𝕜 C (range I) a₀ u u := by
    rw [hMDu.mvfderiv, symmL_trivializationAt_self]
    -- The manifold derivative is now the derivative of the model-space function `a ↦ C a u`.
    change fderivWithin 𝕜 (fun a ↦ C a u) (range I) a₀ u = _
    simpa [fderivWithin_const_apply] using hCuDerivApp
  rw [hMv]

/-- The tangent coordinate change on `TM` sends the tangent vector `(v, w)` at `u ∈ TₓM` to the
derivative of the base coordinate change together with the product-rule expression for the fibre
coordinate, where `v` is the coordinate of `u` in the preferred trivialization at `x`. The target
chart is centred at the zero vector over `x₀`. -/
theorem tangentCoordChange_tangent_apply [IsManifold I 2 M] {x x₀ : M}
    (hx₀ : x ∈ (extChartAt I x₀).source) (u : TangentSpace I x) (w : E) :
    let v := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x u
    tangentCoordChange I.tangent
        (TotalSpace.mk' E x u)
        (TotalSpace.mk' E x₀ 0)
        (TotalSpace.mk' E x u) (v, w) =
      (tangentCoordChange I x x₀ x v,
        mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y v) x u +
          tangentCoordChange I x x₀ x w) := by
  dsimp only
  let v : E := (trivializationAt E (TangentSpace I) x).continuousLinearMapAt 𝕜 x u
  -- Fold the repeated preferred-chart reading of `u` into the local model coordinate `v`.
  change tangentCoordChange I.tangent (TotalSpace.mk' E x u) (TotalSpace.mk' E x₀ 0)
      (TotalSpace.mk' E x u) (v, w) =
    (tangentCoordChange I x x₀ x v,
      mvfderiv I (fun y ↦ tangentCoordChange I x x₀ y v) x u +
        tangentCoordChange I x x₀ x w)
  have hx : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt E (TangentSpace I) x
  have huv : (trivializationAt E (TangentSpace I) x).symmL 𝕜 x v = u :=
    (trivializationAt E (TangentSpace I) x).symmL_continuousLinearMapAt hx u
  rw [← huv]
  let z : TangentBundle I M :=
    TotalSpace.mk' E x ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x v)
  let q : TangentBundle I M := TotalSpace.mk' E x₀ 0
  let p := extChartAt I.tangent z z
  let G := (extChartAt I.tangent q : TangentBundle I M → E × E) ∘
    (extChartAt I.tangent z).symm
  let T : E × E → E × E := fun a ↦
    let y := (extChartAt I x).symm a.1
    (extChartAt I x₀ y, tangentCoordChange I x x₀ y a.2)
  have hGT : G =ᶠ[nhdsWithin p (range I.tangent)] T := by
    simpa only [z, q, p, G, T] using
      tangentCoordChange_tangent_eventuallyEq (I := I) (M := M) hx₀ v
  rw [tangentCoordChange_def]
  -- By definition, a tangent coordinate change is the derivative of the extended chart change.
  change fderivWithin 𝕜 G (range I.tangent) p (v, w) = _
  have hp_mem : p ∈ range I.tangent :=
    (extChartAt_target_subset_range z) ((extChartAt I.tangent z).map_source
      (mem_extChartAt_source z))
  rw [hGT.fderivWithin_eq (hGT.self_of_nhdsWithin hp_mem)]
  have hpcoord : p = (extChartAt I x x, v) := by
    apply Prod.ext
    · rfl
    · change tangentCoordChange I x x x
          ((trivializationAt E (TangentSpace I) x).symmL 𝕜 x v) = v
      rw [symmL_trivializationAt_self]
      exact tangentCoordChange_self (I := I) (M := M) (mem_extChartAt_source x)
  rw [hpcoord, ModelWithCorners.range_prod, ModelWithCorners.range_eq_univ 𝓘(𝕜, E)]
  exact fderivWithin_tangentCoordChange_tangent_model hx₀ v w

section TangentReading

variable [IsManifold I 1 M]

/-- The reading map of the preferred trivialization centred at `x₀` sends the tangent vector at
`y` whose `x`-coordinates are `u` to its `x₀`-coordinates. -/
theorem continuousLinearMapAt_symmL_coordChange {x x₀ y : M}
    (hyx : y ∈ (chartAt H x).source) (hyx₀ : y ∈ (chartAt H x₀).source) (u : E) :
    (trivializationAt E (TangentSpace I) x₀).continuousLinearMapAt 𝕜 y
        ((trivializationAt E (TangentSpace I) x).symmL 𝕜 y u)
      = tangentCoordChange I x x₀ y u := by
  rw [TangentBundle.symmL_trivializationAt_eq_core (I := I) (b₀ := x) (b := y) hyx,
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (I := I) (b₀ := x₀) (b := y)
      hyx₀]
  simp only [tangentBundleCore_coordChange_achart]
  have hy1 : y ∈ (extChartAt I x).source := by rw [extChartAt_source]; exact hyx
  have hy2 : y ∈ (extChartAt I y).source := by
    rw [extChartAt_source]
    exact mem_chart_source H y
  have hy3 : y ∈ (extChartAt I x₀).source := by rw [extChartAt_source]; exact hyx₀
  exact tangentCoordChange_comp (I := I) (w := x) (x := y) (y := x₀) (z := y) (v := u)
    ⟨⟨hy1, hy2⟩, hy3⟩

/-- The matrix of a tangent coordinate change in a finite basis of the model space is the
change-of-basis matrix between the corresponding chart-local frames. -/
theorem tangentCoordChange_toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (α β : M)
    (b : Basis ι 𝕜 E) {x : M}
    (hα : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    (hβ : x ∈ (trivializationAt E (TangentSpace I) β).baseSet) :
    LinearMap.toMatrix b b (tangentCoordChange I α β x).toLinearMap =
      ((trivializationAt E (TangentSpace I) β).basisAt b hβ).toMatrix
        ((trivializationAt E (TangentSpace I) α).basisAt b hα) := by
  rw [← coordChangeL_toMatrix b hα hβ]
  congr 1
  ext v
  exact (VectorBundleCore.trivializationAt_coordChange_eq
    (Z := tangentBundleCore I M) ⟨hα, hβ⟩ v).symm

end TangentReading

end TangentChart

section BasePoint

variable [IsManifold I 1 M]

/-- Over its own base point, the local frame attached to the canonical trivialization at `x` is
the given basis of the model space. -/
@[simp]
theorem localFrame_trivializationAt_self {ι : Type*} (b : Basis ι 𝕜 E) (x : M) (i : ι) :
    (trivializationAt E (TangentSpace I) x).localFrame b i x = b i := by
  rw [← TauCeti.Manifold.symmL_basis_eq_localFrame b (i := i)]
  exact symmL_trivializationAt_self (I := I) x (b i)

end BasePoint

/-- The canonical identification between the tangent space of an open submanifold and the ambient
tangent space. Both are Mathlib's type synonym for the common model vector space.

This is deliberately a named equivalence rather than `ContinuousLinearEquiv.refl 𝕜 E`: because
`TangentSpace` is not reducible, a statement phrased with `refl` is type-correct only after
unfolding it, so `rw` and `simp` fail on such statements. Mathlib introduces
`NormedSpace.fromTangentSpace` for the analogous identification for the same reason. -/
def tangentSpaceOpenEquiv {U : Opens M} (x : U) :
    TangentSpace I x ≃L[𝕜] TangentSpace I (x : M) where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- The canonical equivalence between the tangent spaces of an open submanifold and its ambient
manifold is the identity on vectors. -/
@[simp]
theorem tangentSpaceOpenEquiv_apply {U : Opens M} (x : U) (v : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) x v = v := by
  exact (rfl)

/-- The inverse of the canonical equivalence between the tangent spaces of an open submanifold and
its ambient manifold is the identity on vectors. -/
@[simp]
theorem tangentSpaceOpenEquiv_symm_apply {U : Opens M} (x : U)
    (v : TangentSpace I (x : M)) :
    (tangentSpaceOpenEquiv (I := I) x).symm v = v := by
  exact (rfl)

/-- A continuous linear map on the tangent space of an open submanifold factors through the
canonical identification `tangentSpaceOpenEquiv` with the ambient tangent space. -/
theorem comp_tangentSpaceOpenEquiv_symm_comp {U : Opens M} (x : U) {G : Type*} [AddCommMonoid G]
    [Module 𝕜 G] [TopologicalSpace G] (ξ : TangentSpace I x →L[𝕜] G) :
    (ξ.comp ((tangentSpaceOpenEquiv (I := I) x).symm : TangentSpace I (x : M) →L[𝕜] _)).comp
      (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap = ξ := by
  rw [ContinuousLinearMap.comp_assoc, ContinuousLinearEquiv.coe_symm_comp_coe,
    ContinuousLinearMap.comp_id]

/-- In inherited charts, the tangent-bundle coordinate changes of an open submanifold and its
ambient manifold agree at every point of the source of the first chart. -/
private theorem tangentBundleCore_coordChange_open_eq
    [IsManifold I 1 M] {U : Opens M} {x x' y : U} (hy : (y : M) ∈ (chartAt H (x : M)).source) :
    (tangentBundleCore I U).coordChange (achart H x) (achart H x') y =
      (tangentBundleCore I M).coordChange
        (achart H (x : M)) (achart H (x' : M)) (y : M) := by
  -- The restricted chart has open target, on which its inverse is the ambient inverse chart.
  have hinv : (chartAt H (x : M)).symm =ᶠ[𝓝 (chartAt H (x : M) (y : M))]
      Subtype.val ∘ (chartAt H x).symm :=
    Filter.eventuallyEq_of_mem
      (((chartAt H (x : M)).subtypeRestr ⟨x⟩).open_target.mem_nhds
        ((chartAt H (x : M)).map_subtype_source ⟨x⟩ hy))
      ((chartAt H (x : M)).subtypeRestr_symm_eqOn ⟨x⟩)
  have hIsymm : Tendsto I.symm (𝓝 (I (chartAt H (x : M) (y : M))))
      (𝓝 (chartAt H (x : M) (y : M))) := by
    simpa only [I.left_inv] using
      (I.continuous_symm.continuousAt (x := I (chartAt H (x : M) (y : M)))).tendsto
  have hd : fderivWithin 𝕜
      (((↑I ∘ chartAt H (x' : M)) ∘ (chartAt H (x : M)).symm) ∘ I.symm)
        (Set.range I) (I (chartAt H (x : M) (y : M))) =
      fderivWithin 𝕜
        (((↑I ∘ chartAt H (x' : M)) ∘ Subtype.val ∘ (chartAt H x).symm) ∘ I.symm)
          (Set.range I) (I (chartAt H (x : M) (y : M))) :=
    ((hinv.fun_comp (↑I ∘ chartAt H (x' : M))).comp_tendsto hIsymm).fderivWithin_eq_of_nhds
  ext z
  simpa [tangentBundleCore_coordChange_achart, Function.comp_def, Opens.chartAt_eq,
    tangentSpaceOpenEquiv_apply] using DFunLike.congr_fun hd.symm z

/-- The differential of the inclusion of an open submanifold is the canonical tangent-space
identification. -/
@[simp]
theorem mfderiv_subtype_val {U : Opens M} (x : U) :
    mfderiv I I (Subtype.val : U → M) x =
      (tangentSpaceOpenEquiv (I := I) x).toContinuousLinearMap := by
  ext v
  rw [ContinuousLinearEquiv.coe_coe, tangentSpaceOpenEquiv_apply, mfderiv]
  simp only [contMDiff_subtypeVal.mdifferentiableAt one_ne_zero, ↓reduceIte]
  have h : writtenInExtChartAt I I x (Subtype.val : U → M) =ᶠ[
      nhdsWithin (extChartAt I x x) (Set.range I)] id := by
    have hmem : I.symm ⁻¹' (chartAt H x).target ∩ Set.range I ∈
        nhdsWithin (extChartAt I x x) (Set.range I) := by
      rw [← I.image_eq (chartAt H x).target]
      exact (chartAt H x).extend_image_target_mem_nhds (mem_chart_source H x)
    filter_upwards [hmem] with y hy
    rcases hy with ⟨hyT, ⟨z, rfl⟩⟩
    have hzT : z ∈ (chartAt H x).target := by
      simpa only [Set.mem_preimage, I.left_inv] using hyT
    simp only [writtenInExtChartAt, Function.comp_apply, extChartAt,
      OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm, I.left_inv, id_eq]
    -- The chart of `U` at `x` is by definition the subtype restriction of the ambient chart, so
    -- its inverse followed by the inclusion is the ambient inverse chart on the restricted target.
    have hsymm : ((chartAt H x).symm z : M) = (chartAt H (x : M)).symm z := by
      rw [Opens.chartAt_eq]
      exact (chartAt H (x : M)).subtypeRestr_symm_apply ⟨x⟩ hzT
    rw [hsymm]
    simp only [(chartAt H (x : M)).right_inv
        ((chartAt H (x : M)).subtypeRestr_target_subset ⟨x⟩ hzT)]
  have hxRange : extChartAt I x x ∈ Set.range I :=
    ⟨chartAt H x x, rfl⟩
  rw [h.fderivWithin_eq_of_mem hxRange,
    fderivWithin_id
      (I.uniqueDiffOn.uniqueDiffWithinAt hxRange)]
  rfl

/-- The differential of the inclusion of an open submanifold fixes every tangent vector, the
tangent spaces of the open submanifold and of the ambient manifold being the same. -/
theorem mfderiv_subtype_val_apply {U : Opens M} (x : U) (v : TangentSpace I x) :
    mfderiv I I (Subtype.val : U → M) x v = v := by
  rw [mfderiv_subtype_val]
  exact tangentSpaceOpenEquiv_apply x v

/-- The inclusion of an open submanifold has the identity of the model space as its derivative,
the tangent spaces of the open submanifold and of the ambient manifold being the same. -/
theorem hasMFDerivAt_subtype_val {U : Opens M} (x : U) :
    HasMFDerivAt I I (Subtype.val : U → M) x (ContinuousLinearMap.id 𝕜 E) :=
  (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).hasMFDerivAt.congr_mfderiv
    (ContinuousLinearMap.ext fun v ↦ mfderiv_subtype_val_apply x v)

/-- The differential of an open-submanifold inclusion is injective. -/
theorem mfderiv_subtype_val_injective {U : Opens M} (x : U) :
    Function.Injective (mfderiv I I (Subtype.val : U → M) x) := by
  rw [mfderiv_subtype_val]
  exact (tangentSpaceOpenEquiv (I := I) x).injective

/-- The differential of an open-submanifold inclusion is invertible. -/
theorem isInvertible_mfderiv_subtype_val {U : Opens M} (x : U) :
    (mfderiv I I (Subtype.val : U → M) x).IsInvertible :=
  ⟨tangentSpaceOpenEquiv (I := I) x, (mfderiv_subtype_val x).symm⟩

/-- The tangent map of an open submanifold's inclusion identifies its tangent vectors with
ambient tangent vectors through `tangentSpaceOpenEquiv`. -/
@[simp]
theorem tangentMap_subtype_val {U : Opens M}
    (p : TangentBundle I U) :
    tangentMap I I (Subtype.val : U → M) p =
      ⟨(p.proj : M), tangentSpaceOpenEquiv (I := I) p.proj p.snd⟩ := by
  simp only [tangentMap, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe]

section RestrictOpen

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners 𝕜 E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map is differentiable at a point of an open subset exactly when its restriction to that
subset is. -/
@[simp]
theorem mdifferentiableAt_comp_subtype_val_iff {U : Opens N} {f : N → M} {x : U} :
    MDifferentiableAt J I (f ∘ (Subtype.val : U → N)) x ↔ MDifferentiableAt J I f (x : N) :=
  (differentiableWithinAt_localInvariantProp.liftPropAt_iff_comp_subtypeVal f x).symm

/-- A map into an open subset is differentiable at a point exactly when its composition with the
inclusion is. -/
@[simp]
theorem mdifferentiableAt_subtype_val_comp_iff {U : Opens M} {f : N → U} {x : N} :
    MDifferentiableAt J I ((Subtype.val : U → M) ∘ f) x ↔ MDifferentiableAt J I f x :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff f Set.univ x

/-- Restricting a map to an open source does not change its differential. -/
theorem mfderiv_comp_subtype_val_apply {U : Opens N} {f : N → M} {x : U}
    (v : TangentSpace J x) :
    mfderiv J I (f ∘ (Subtype.val : U → N)) x v = mfderiv J I f (x : N) v := by
  by_cases hf : MDifferentiableAt J I f (x : N)
  · rw [mfderiv_comp x hf (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero),
      ContinuousLinearMap.comp_apply, mfderiv_subtype_val, ContinuousLinearEquiv.coe_coe,
      tangentSpaceOpenEquiv_apply]
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_comp_subtype_val_iff.not.mpr hf)]
    rfl

/-- Following a map into an open target by the inclusion does not change its differential. -/
theorem mfderiv_subtype_val_comp_apply {U : Opens M} {f : N → U} {x : N}
    (v : TangentSpace J x) :
    mfderiv J I ((Subtype.val : U → M) ∘ f) x v = mfderiv J I f x v := by
  by_cases hf : MDifferentiableAt J I f x
  · rw [mfderiv_comp x (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero) hf,
      ContinuousLinearMap.comp_apply]
    exact mfderiv_subtype_val_apply _ _
  · rw [mfderiv_zero_of_not_mdifferentiableAt hf,
      mfderiv_zero_of_not_mdifferentiableAt (mdifferentiableAt_subtype_val_comp_iff.not.mpr hf)]
    rfl

end RestrictOpen

/-- If a map `f` between open submanifolds is the restriction of a map `A` of the ambient
manifolds, then the differential of `f` at `x` is the differential of `A` at `x`, on the common
model space of the tangent spaces (both are `0` when `f` is not differentiable at `x`). -/
theorem mfderiv_apply_of_subtype_val_comp_eq
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {U : Opens M} {V : Opens M'} {f : U → V} {A : M → M'} {x : U}
    (hcomp : Subtype.val ∘ f = A ∘ Subtype.val) (v : TangentSpace I x) :
    mfderiv I I' f x v = mfderiv I I' A x v := by
  rw [← mfderiv_subtype_val_comp_apply, hcomp, mfderiv_comp_subtype_val_apply]

/-- If a map `f` between open submanifolds is the restriction of a self-map `A` of the ambient
manifold, then `f` has identity differential at `x` exactly when `A` does. -/
theorem mfderiv_eq_id_iff_of_comp_subtype_val {U V : Opens M} {f : U → V} {A : M → M} {x : U}
    (hcomp : Subtype.val ∘ f = A ∘ Subtype.val) :
    mfderiv I I f x = ContinuousLinearMap.id 𝕜 (TangentSpace I x) ↔
      mfderiv I I A x = ContinuousLinearMap.id 𝕜 (TangentSpace I (x : M)) := by
  have h (v : TangentSpace I x) : mfderiv I I f x v = mfderiv I I A x v :=
    mfderiv_apply_of_subtype_val_comp_eq (I := I) (I' := I) hcomp v
  constructor <;> intro hd <;> ext v
  · -- Both identities act on the model space `E`.
    exact (h v).symm.trans (congrArg (· v) hd)
  · exact (h v).trans (congrArg (· v) hd)

/-- The differential of the inclusion of nested open submanifolds is the identity of the common
model vector space. -/
@[simp]
theorem mfderiv_inclusion_apply {U V : Opens M} (h : U ≤ V) (x : U)
    (v : TangentSpace I x) : mfderiv I I (Opens.inclusion h) x v = v := by
  have h' := mfderiv_apply_of_subtype_val_comp_eq (I' := I) (f := Opens.inclusion h) (A := id) rfl v
  rw [mfderiv_id] at h'
  exact h'

/-- Under the canonical tangent-space identifications of open submanifolds, the differential of the
inclusion of nested open submanifolds preserves every tangent vector. -/
theorem tangentSpaceOpenEquiv_mfderiv_inclusion_apply {U V : Opens M} (h : U ≤ V) (x : U)
    (v : TangentSpace I x) :
    tangentSpaceOpenEquiv (I := I) (Opens.inclusion h x)
        (mfderiv I I (Opens.inclusion h) x v) =
      tangentSpaceOpenEquiv (I := I) x v := by
  rw [tangentSpaceOpenEquiv_apply, tangentSpaceOpenEquiv_apply, mfderiv_inclusion_apply]

/-- The derivative of the inclusion of an open subset of a normed space, read in the normed space,
maps each tangent vector to itself. -/
theorem mvfderiv_subtype_val_apply {U : Opens E} (x : U) (v : TangentSpace 𝓘(𝕜, E) x) :
    mvfderiv 𝓘(𝕜, E) (Subtype.val : U → E) x v = v := by
  rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
    mfderiv_subtype_val]
  exact tangentSpaceOpenEquiv_apply x v

/-- The derivative of the inclusion of an open subset of a normed space, read in the normed space,
is injective. -/
theorem injective_mvfderiv_subtype_val {U : Opens E} (x : U) :
    Function.Injective (mvfderiv 𝓘(𝕜, E) (Subtype.val : U → E) x) :=
  TauCeti.injective_mvfderiv_iff.2 (mfderiv_subtype_val_injective x)

/-- The tangent bundle of a model space is Hausdorff. -/
theorem instT2SpaceTangentBundleModelSpace :
    T2Space (TangentBundle I H) := by
  let _ : T2Space H := I.isClosedEmbedding.toIsEmbedding.t2Space
  let _ : T2Space (ModelProd H E) := Prod.t2Space
  exact (tangentBundleModelSpaceHomeomorph I).symm.t2Space

scoped[TauCeti] attribute [instance] Manifold.instT2SpaceTangentBundleModelSpace

/-- The inverse tangent-bundle trivialization of an open submanifold at `x` agrees, at every point,
with the ambient inverse trivialization under the canonical tangent-space identification. Off the
base set both are `0`. -/
theorem tangentSpaceOpenEquiv_symmL_trivializationAt
    [IsManifold I 1 M] {U : Opens M} (x y : U) (z : E) :
    tangentSpaceOpenEquiv (I := I) y
        ((trivializationAt E (TangentSpace I : U → Type _) x).symmL 𝕜 y z) =
      (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL 𝕜 (y : M) z := by
  by_cases hyM : (y : M) ∈ (chartAt H (x : M)).source
  · have hyU : y ∈ (chartAt H x).source := by simpa [Opens.chartAt_eq] using hyM
    rw [TangentBundle.symmL_trivializationAt_eq_core hyU,
      TangentBundle.symmL_trivializationAt_eq_core hyM, tangentSpaceOpenEquiv_apply]
    -- Both sides are now core coordinate changes, applied to `z` through the definitional
    -- identification of each tangent space `TangentSpace I b` with the model space `E`.
    exact DFunLike.congr_fun (tangentBundleCore_coordChange_open_eq hyM) z
  · have hyM' : (y : M) ∉ (trivializationAt E (TangentSpace I : M → Type _) (x : M)).baseSet := by
      simpa using hyM
    have hyU' : y ∉ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet := by
      simpa [Opens.chartAt_eq] using hyM
    rw [Trivialization.symmL_apply_of_notMem _ hyU', Trivialization.symmL_apply_of_notMem _ hyM',
      map_zero]

/-- The tangent-bundle trivialization of an open submanifold at `x` reads every tangent vector, at
every point, as the ambient trivialization at `x` does. -/
theorem trivializationAt_tangentSpace_opens_eq
    [IsManifold I 1 M] {U : Opens M} (x y : U) (v : E) :
    (trivializationAt E (TangentSpace I : U → Type _) x ⟨y, v⟩).2 =
      (trivializationAt E (TangentSpace I : M → Type _) (x : M) ⟨(y : M), v⟩).2 :=
  -- By definition of the two trivializations, the second components are the core coordinate
  -- changes from the chart at `y` to the chart at `x`, applied to `v`.
  DFunLike.congr_fun (tangentBundleCore_coordChange_open_eq (x := y) (x' := x)
    (mem_chart_source H (y : M))) v

/-- The tangent-bundle trivialization of an open submanifold at `x` reads, at every point, a
tangent vector identified from the ambient manifold as the ambient trivialization does. Off the
base sets both coordinate maps are `0`. -/
theorem continuousLinearMapAt_trivializationAt_tangentSpaceOpenEquiv_symm
    [IsManifold I 1 M] {U : Opens M} (x y : U) (w : TangentSpace I (y : M)) :
    (trivializationAt E (TangentSpace I : U → Type _) x).continuousLinearMapAt 𝕜 y
      ((tangentSpaceOpenEquiv (I := I) y).symm w) =
    (trivializationAt E (TangentSpace I : M → Type _) (x : M)).continuousLinearMapAt 𝕜
      (y : M) w := by
  have hmem : y ∈ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet ↔
      (y : M) ∈ (trivializationAt E (TangentSpace I : M → Type _) (x : M)).baseSet := by
    simp [Opens.chartAt_eq]
  by_cases hyU : y ∈ (trivializationAt E (TangentSpace I : U → Type _) x).baseSet
  · rw [Trivialization.continuousLinearMapAt_apply_of_mem _ _ hyU,
      Trivialization.continuousLinearMapAt_apply_of_mem _ _ (hmem.mp hyU),
      tangentSpaceOpenEquiv_symm_apply]
    -- `w` is read in the model space `E`, which each tangent space is by definition.
    exact trivializationAt_tangentSpace_opens_eq (E := E) x y w
  · rw [Trivialization.continuousLinearMapAt_apply, Trivialization.continuousLinearMapAt_apply,
      Trivialization.linearMapAt_def_of_notMem _ hyU,
      Trivialization.linearMapAt_def_of_notMem _ (mt hmem.mpr hyU), LinearMap.zero_apply,
      LinearMap.zero_apply]

section RestrictOpenBilin

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Restrict a field of continuous bilinear maps on the tangent spaces of `M` to an open
submanifold `U`, through the canonical tangent-space identification. -/
def restrictOpenTangentSpaceBilinear
    (b : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F) (U : Opens M) (x : U) :
    TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F :=
  let e := tangentSpaceOpenEquiv (I := I) x
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl 𝕜 F)) (b x)

/-- The restriction of a bilinear field to an open submanifold evaluates the ambient field through
the canonical tangent-space identification. -/
@[simp]
theorem restrictOpenTangentSpaceBilinear_apply
    (b : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F) (U : Opens M) (x : U)
    (v w : TangentSpace I x) :
    restrictOpenTangentSpaceBilinear b U x v w =
      b x (tangentSpaceOpenEquiv (I := I) x v) (tangentSpaceOpenEquiv (I := I) x w) :=
  (rfl)

/-- Restricting a bilinear field on the tangent bundle to an open submanifold preserves `C^n`
regularity at a point. -/
theorem contMDiffAt_restrictOpenTangentSpaceBilinear [IsManifold I 1 M] {n : ℕ∞ω}
    {b : Π x : M, TangentSpace I x →L[𝕜] TangentSpace I x →L[𝕜] F} {U : Opens M} {x : U}
    (hb : ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun y ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F) y (b y)) x) :
    ContMDiffAt I (I.prod 𝓘(𝕜, E →L[𝕜] E →L[𝕜] F)) n
      (fun y : U ↦ TotalSpace.mk' (E →L[𝕜] E →L[𝕜] F) y (restrictOpenTangentSpaceBilinear b U y))
      x := by
  -- Pull ambient `C^n` regularity back along the inclusion and compare the inherited and ambient
  -- tangent-bundle coordinates on a common neighbourhood of `x`.
  rw [contMDiffAt_section_iff]
  have h := hb.comp x (contMDiff_subtypeVal (I := I) (U := U)).contMDiffAt
  rw [contMDiffAt_totalSpace_iff] at h
  apply h.2.congr_of_eventuallyEq
  filter_upwards [
    (trivializationAt E (TangentSpace I : U → Type _) x).open_baseSet.mem_nhds
      (mem_baseSet_trivializationAt E (TangentSpace I : U → Type _) x),
    continuousAt_subtypeVal.eventually
      ((trivializationAt E (TangentSpace I : M → Type _) x.val).open_baseSet.mem_nhds
        (mem_baseSet_trivializationAt E (TangentSpace I : M → Type _) x.val))] with y hyU hyM
  have hyU' : y ∈ (chartAt H x).source := by simpa using hyU
  have hyM' : (y : M) ∈ (chartAt H (x : M)).source := hyM
  have hyUhom : y ∈ (trivializationAt (E →L[𝕜] F)
      (fun z : U ↦ TangentSpace I z →L[𝕜] F) x).baseSet := by
    simpa using hyU'
  have hyMhom : (y : M) ∈ (trivializationAt (E →L[𝕜] F)
      (fun z : M ↦ TangentSpace I z →L[𝕜] F) (x : M)).baseSet := by
    simpa using hyM'
  ext v w
  simp only [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.continuousLinearMapAt_apply, Trivialization.symmL_apply,
    Trivialization.linearMapAt_apply,
    hyU, hyUhom, hyMhom, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ite_true]
  rw [restrictOpenTangentSpaceBilinear_apply]
  simp only [Trivial.fiberBundle_trivializationAt', Trivial.trivialization_baseSet,
    Set.mem_univ, ite_true, Trivial.trivialization_apply]
  have hsymm' (z : E) :
      tangentSpaceOpenEquiv (I := I) y
          ((trivializationAt E (TangentSpace I : U → Type _) x).symm y z) =
        (trivializationAt E (TangentSpace I : M → Type _) (x : M)).symmL 𝕜 (y : M) z := by
    simpa only [Trivialization.symmL_apply _ hyU] using
      tangentSpaceOpenEquiv_symmL_trivializationAt (I := I) x y z
  rw [hsymm' v, hsymm' w, Trivialization.symmL_apply _ hyM, Trivialization.symmL_apply _ hyM]

end RestrictOpenBilin

section Prod

variable
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners 𝕜 F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- The canonical identification of the tangent space of a product manifold with the product of
the tangent spaces of the factors. Both are Mathlib's type synonym for the product of the model
vector spaces; as for `tangentSpaceOpenEquiv`, the identification is named so that statements
using it are type-correct without unfolding `TangentSpace`. -/
def tangentSpaceProdEquiv (p : M × N) :
    TangentSpace (I.prod J) p ≃L[𝕜] TangentSpace I p.1 × TangentSpace J p.2 where
  toFun v := v
  invFun v := v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- The canonical equivalence between the tangent space of a product and the product of the
tangent spaces is the identity on vectors. -/
@[simp]
theorem tangentSpaceProdEquiv_apply (p : M × N) (v : TangentSpace (I.prod J) p) :
    tangentSpaceProdEquiv (I := I) (J := J) p v = v := by
  exact (rfl)

/-- The inverse of the canonical equivalence between the tangent space of a product and the product
of the tangent spaces is the identity on vectors. -/
@[simp]
theorem tangentSpaceProdEquiv_symm_apply (p : M × N)
    (v : TangentSpace I p.1 × TangentSpace J p.2) :
    (tangentSpaceProdEquiv (I := I) (J := J) p).symm v = v := by
  exact (rfl)

/-- The point of the tangent bundle of a product with base point `p` and vector `(a, b)` is the
image under Mathlib's `equivTangentBundleProd` of the pair `(⟨p.1, a⟩, ⟨p.2, b⟩)` of points of
the tangent bundles of the factors. -/
theorem mk_tangentSpaceProdEquiv_symm (p : M × N) (a : TangentSpace I p.1)
    (b : TangentSpace J p.2) :
    (⟨p, (tangentSpaceProdEquiv p).symm (a, b)⟩ : TangentBundle (I.prod J) (M × N)) =
      (equivTangentBundleProd I M J N).symm (⟨p.1, a⟩, ⟨p.2, b⟩) := by
  -- Both sides are `⟨(p.1, p.2), (a, b)⟩` once `equivTangentBundleProd` is unfolded; its `simps`
  -- lemmas only describe the two fields separately.
  exact (rfl)

/-- The differential of a product map acts componentwise under the canonical
identifications of the product tangent spaces. -/
theorem mfderiv_prodMap_apply
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
    {f : M → M'} {g : N → N'} {p : M × N}
    (hf : MDifferentiableAt I I' f p.1) (hg : MDifferentiableAt J J' g p.2)
    (v : TangentSpace I p.1 × TangentSpace J p.2) :
    mfderiv (I.prod J) (I'.prod J') (Prod.map f g) p
        ((tangentSpaceProdEquiv p).symm v) =
      (tangentSpaceProdEquiv (f p.1, g p.2)).symm
        (mfderiv I I' f p.1 v.1, mfderiv J J' g p.2 v.2) := by
  rw [mfderiv_prodMap hf hg]
  rfl

/-- The differential of a product map is invertible at a point where the differentials of both
factors are invertible. -/
theorem isInvertible_mfderiv_prodMap
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
    {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']
    {f : M → M'} {g : N → N'} {p : M × N}
    (hf' : (mfderiv I I' f p.1).IsInvertible) (hg' : (mfderiv J J' g p.2).IsInvertible) :
    (mfderiv (I.prod J) (I'.prod J') (Prod.map f g) p).IsInvertible := by
  have hf := mdifferentiableAt_of_isInvertible_mfderiv hf'
  have hg := mdifferentiableAt_of_isInvertible_mfderiv hg'
  obtain ⟨e₁, he₁⟩ := hf'
  obtain ⟨e₂, he₂⟩ := hg'
  rw [mfderiv_prodMap hf hg, ← he₁, ← he₂]
  exact ⟨e₁.prodCongr e₂, rfl⟩

/-- The differential of `(x, y) ↦ (f x, y)` is invertible at a point where the differential of `f`
is invertible. -/
theorem isInvertible_mfderiv_prodMap_id_right
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
    {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
    {f : M → M'} {p : M × N} (hf' : (mfderiv I I' f p.1).IsInvertible) :
    (mfderiv (I.prod J) (I'.prod J) (Prod.map f (id : N → N)) p).IsInvertible :=
  isInvertible_mfderiv_prodMap hf'
    ⟨.refl 𝕜 _, by rw [mfderiv_id, ContinuousLinearEquiv.coe_refl]⟩

section RightComm

variable
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners 𝕜 E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']

/-- The map `((x, y), z) ↦ ((x, z), y)`, which exchanges the last two factors of a triple product,
is smooth. -/
theorem contMDiff_prod_right_comm {n : WithTop ℕ∞} :
    ContMDiff ((I.prod J).prod I') ((I.prod I').prod J) n
      fun q : (M × N) × M' ↦ ((q.1.1, q.2), q.1.2) :=
  (contMDiff_fst.fst.prodMk contMDiff_snd).prodMk contMDiff_fst.snd

/-- The differential of `((x, y), z) ↦ ((x, z), y)` is the same exchange of the last two factors
of the model space, assembled from Mathlib's product equivalences. -/
theorem hasMFDerivAt_prod_right_comm (q : (M × N) × M') :
    HasMFDerivAt ((I.prod J).prod I') ((I.prod I').prod J)
      (fun q : (M × N) × M' ↦ ((q.1.1, q.2), q.1.2)) q
      ((ContinuousLinearEquiv.prodAssoc 𝕜 E F E').trans
        (((ContinuousLinearEquiv.refl 𝕜 E).prodCongr
          (ContinuousLinearEquiv.prodComm 𝕜 F E')).trans
          (ContinuousLinearEquiv.prodAssoc 𝕜 E E' F).symm) : (E × F) × E' →L[𝕜] (E × E') × F) :=
  (((hasMFDerivAt_fst q.1).comp q (hasMFDerivAt_fst q)).prodMk (hasMFDerivAt_snd q)).prodMk
    ((hasMFDerivAt_snd q.1).comp q (hasMFDerivAt_fst q))

/-- The differential of `((x, y), z) ↦ ((x, z), y)` is invertible. -/
theorem isInvertible_mfderiv_prod_right_comm (q : (M × N) × M') :
    (mfderiv ((I.prod J).prod I') ((I.prod I').prod J)
      (fun q : (M × N) × M' ↦ ((q.1.1, q.2), q.1.2)) q).IsInvertible := by
  rw [(hasMFDerivAt_prod_right_comm q).mfderiv]
  exact ⟨_, rfl⟩

/-- The differential of `((x, y), z) ↦ ((x, z), y)` moves the components of a tangent vector as
the map moves the coordinates. -/
theorem mfderiv_prod_right_comm_apply (q : (M × N) × M')
    (v : TangentSpace ((I.prod J).prod I') q) :
    mfderiv ((I.prod J).prod I') ((I.prod I').prod J)
        (fun q : (M × N) × M' ↦ ((q.1.1, q.2), q.1.2)) q v =
      (((v.1.1, v.2), v.1.2) : (E × E') × F) := by
  rw [(hasMFDerivAt_prod_right_comm q).mfderiv]
  -- Both sides live in the model space `(E × E') × F`, where the product equivalences of
  -- `hasMFDerivAt_prod_right_comm` act by definition as `((a, b), c) ↦ ((a, c), b)`.
  rfl

/-- The differential of the reassociation `Equiv.prodAssoc : (M × N) × M' → M × (N × M')` is the
reassociation `ContinuousLinearEquiv.prodAssoc` of the model space. -/
theorem hasMFDerivAt_prodAssoc (q : (M × N) × M') :
    HasMFDerivAt ((I.prod J).prod I') (I.prod (J.prod I')) (Equiv.prodAssoc M N M') q
      (ContinuousLinearEquiv.prodAssoc 𝕜 E F E' : (E × F) × E' →L[𝕜] E × (F × E')) :=
  ((hasMFDerivAt_fst q.1).comp q (hasMFDerivAt_fst q)).prodMk
    (((hasMFDerivAt_snd q.1).comp q (hasMFDerivAt_fst q)).prodMk (hasMFDerivAt_snd q))

/-- The differential of `Equiv.prodAssoc` is `ContinuousLinearEquiv.prodAssoc`. -/
theorem mfderiv_prodAssoc (q : (M × N) × M') :
    mfderiv ((I.prod J).prod I') (I.prod (J.prod I')) (Equiv.prodAssoc M N M') q =
      (ContinuousLinearEquiv.prodAssoc 𝕜 E F E' : (E × F) × E' →L[𝕜] E × (F × E')) :=
  (hasMFDerivAt_prodAssoc q).mfderiv

section ProdProdProdComm

variable
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  {G' : Type*} [TopologicalSpace G'] {J' : ModelWithCorners 𝕜 F' G'}
  {N' : Type*} [TopologicalSpace N'] [ChartedSpace G' N']

/-- The differential of the exchange of the middle factors
`Equiv.prodProdProdComm : (M × N) × (M' × N') → (M × M') × (N × N')` is the same exchange
`ContinuousLinearEquiv.prodProdProdComm` of the model space. -/
theorem hasMFDerivAt_prodProdProdComm (q : (M × N) × (M' × N')) :
    HasMFDerivAt ((I.prod J).prod (I'.prod J')) ((I.prod I').prod (J.prod J'))
      (Equiv.prodProdProdComm M N M' N') q
      (ContinuousLinearEquiv.prodProdProdComm 𝕜 E F E' F' :
        (E × F) × (E' × F') →L[𝕜] (E × E') × (F × F')) :=
  (((hasMFDerivAt_fst q.1).comp q (hasMFDerivAt_fst q)).prodMk
      ((hasMFDerivAt_fst q.2).comp q (hasMFDerivAt_snd q))).prodMk
    (((hasMFDerivAt_snd q.1).comp q (hasMFDerivAt_fst q)).prodMk
      ((hasMFDerivAt_snd q.2).comp q (hasMFDerivAt_snd q)))

/-- The differential of `Equiv.prodProdProdComm` is `ContinuousLinearEquiv.prodProdProdComm`. -/
theorem mfderiv_prodProdProdComm (q : (M × N) × (M' × N')) :
    mfderiv ((I.prod J).prod (I'.prod J')) ((I.prod I').prod (J.prod J'))
        (Equiv.prodProdProdComm M N M' N') q =
      (ContinuousLinearEquiv.prodProdProdComm 𝕜 E F E' F' :
        (E × F) × (E' × F') →L[𝕜] (E × E') × (F × F')) :=
  (hasMFDerivAt_prodProdProdComm q).mfderiv

end ProdProdProdComm

end RightComm

/-- The differential of `(x, t) ↦ (x, φ t)` on `M × 𝕜` fixes the `M`-component and multiplies the
`𝕜`-component by `φ' t`. -/
theorem tangentSpaceProdEquiv_mfderiv_prodMap_id {φ : 𝕜 → 𝕜} {p : M × 𝕜}
    (hφ : DifferentiableAt 𝕜 φ p.2) (v : TangentSpace (I.prod 𝓘(𝕜)) p) :
    tangentSpaceProdEquiv (p.1, φ p.2)
        (mfderiv (I.prod 𝓘(𝕜)) (I.prod 𝓘(𝕜)) (Prod.map id φ) p v) =
      ((tangentSpaceProdEquiv p v).1, (NormedSpace.fromTangentSpace (φ p.2)).symm
        (deriv φ p.2 * NormedSpace.fromTangentSpace p.2 (tangentSpaceProdEquiv p v).2)) := by
  rw [mfderiv_prodMap mdifferentiableAt_id hφ.mdifferentiableAt, mfderiv_id, mfderiv_eq_fderiv,
    tangentSpaceProdEquiv_apply p v]
  -- Both sides now live in the product of the model spaces; the remaining identifications
  -- `tangentSpaceProdEquiv` and `NormedSpace.fromTangentSpace` are the identity on elements.
  exact (tangentSpaceProdEquiv_apply _ _).trans (Prod.ext rfl
    (congrArg (NormedSpace.fromTangentSpace (φ p.2)).symm
      ((fderiv_eq_smul_deriv _).trans (mul_comm _ _))))

/-- If `φ' t ≠ 0`, the differential of `(x, t) ↦ (x, φ t)` on `M × 𝕜` at `(x, t)` is
invertible. -/
theorem isInvertible_mfderiv_prodMap_id_left {φ : 𝕜 → 𝕜} {p : M × 𝕜}
    (hφ' : deriv φ p.2 ≠ 0) :
    (mfderiv (I.prod 𝓘(𝕜)) (I.prod 𝓘(𝕜)) (Prod.map id φ) p).IsInvertible :=
  have hφ := differentiableAt_of_deriv_ne_zero hφ'
  isInvertible_mfderiv_prodMap
    ⟨.refl 𝕜 _, by rw [mfderiv_id, ContinuousLinearEquiv.coe_refl]⟩
    (by simp [mfderiv_eq_fderiv, (hφ.hasDerivAt.hasFDerivAt_equiv hφ').fderiv])

end Prod

section ModelSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] {n : WithTop ℕ∞}

/-- A `Cⁿ` field of continuous linear maps on a normed space, as a `Cⁿ` section of the tangent
endomorphism bundle of the model manifold. -/
def tangentEndomorphismOfModel (A : V → V →L[𝕜] V) (hA : ContDiff 𝕜 n A) :
    ContMDiffSection 𝓘(𝕜, V) (V →L[𝕜] V) n
      (fun x : V ↦ TangentSpace 𝓘(𝕜, V) x →L[𝕜] TangentSpace 𝓘(𝕜, V) x) :=
  ⟨A, by
    intro x
    rw [contMDiffAt_hom_bundle]
    refine ⟨contMDiffAt_id, ?_⟩
    simpa only [inCoordinates_tangent_bundle_core_model_space] using hA.contMDiff x⟩

@[simp]
theorem tangentEndomorphismOfModel_apply (A : V → V →L[𝕜] V) (hA : ContDiff 𝕜 n A) (x : V) :
    tangentEndomorphismOfModel A hA x = A x := (rfl)

end ModelSpace

end TauCeti.Manifold
