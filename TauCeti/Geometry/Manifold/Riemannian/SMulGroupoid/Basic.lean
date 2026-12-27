/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Action
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Restriction.Basic
public import TauCeti.Geometry.Manifold.SMulGroupoid.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# The Riemannian metric of an `(Isom X, X)`-manifold

Let `X` be a Riemannian manifold and `M` an `(Isom X, X)`-manifold: a space with an `X`-valued
atlas whose transition maps are locally Riemannian isometries of `X`
(`[ChartedSpace X M] [HasGroupoid M (smulGroupoid (Isom I X) X)]`). For a model geometry `X`,
this is a geometric structure on `M` modelled on `X`. Such an `M` inherits a Riemannian metric
from `X`: read the metric of `X` through any chart. The transition maps preserve the metric of
`X`, so the result does not depend on the chart, and it is the unique metric on `M` for which every
chart is a local isometry. This is the metric with respect to which completeness of the geometric
structure is measured (Thurston, Proposition 3.4.15).

Throughout, `M` carries the composite charts `ChartedSpace.comp H X M`, obtained by following
its `X`-valued charts with the charts of `X`; this is the smooth structure of
`isManifold_of_hasGroupoid_smulGroupoid`, and it is not an instance, so the statements install it
with `letI`. A `(G, X)`-manifold for a group `G` acting on `X` through Riemannian isometries is an
`(Isom X, X)`-manifold by `smulGroupoid_le`, so everything here applies to it.

## Main definitions

* `TauCeti.chartRiemannianMetric`: the metric of `X` read on `M` through the preferred charts.
* `TauCeti.contMDiffChartRiemannianMetric`: the same metric, bundled with its smoothness: it is
  `C^n` whenever the metric of `X` is.
* `TauCeti.chartRiemannianIsometryOfMemAtlas`: an atlas chart as a Riemannian isometry between
  its open source and target.

## Main results

* `TauCeti.chartRiemannianMetric_inner`: at `x`, the metric is the metric of `X` pulled back along
  the derivative of the preferred chart at `x`.
* `TauCeti.inner_mfderiv_of_mem_atlas`: every chart of `M` is a local isometry to `X`.
* `TauCeti.eq_chartRiemannianMetric_iff`: the metric read through the charts is the only Riemannian
  metric on `M` for which every chart is a local isometry.
* `TauCeti.isContMDiffRiemannianBundle_chartRiemannianMetric`: installed as the Riemannian bundle
  structure of `M`, the metric is `C^n` whenever the metric of `X` is.
* `TauCeti.isLocalRiemannianIsometry_restrict_of_mem_atlas`: a chart of `M`, restricted to its
  source, is a local Riemannian isometry to `X`.
* `TauCeti.coe_chartRiemannianIsometryOfMemAtlas`: the bundled chart isometry acts by the chart.
* `TauCeti.coe_symm_chartRiemannianIsometryOfMemAtlas`: the inverse acts by the inverse chart.

## References

* W. P. Thurston, *Three-Dimensional Geometry and Topology, Vol. 1*, Princeton University Press,
  1997, Section 3.3 ((G, X)-manifolds) and Section 3.4 (the metric a (G, X)-manifold inherits from
  a `G`-invariant metric on `X`, Proposition 3.4.15).
-/

public section

open Bundle Manifold Filter TopologicalSpace
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
  [RiemannianBundle (fun x : X ↦ TangentSpace I x)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace X M]

/-! ### The metric read through the charts -/

variable (I X M) in
/-- The Riemannian metric of `X` read on `M` through its preferred `X`-valued charts: at `x`, it is
the inner product of `X` at `chartAt X x x`. The tangent spaces of `M` are those of the composite
charts `ChartedSpace.comp H X M`. -/
def chartRiemannianMetric :
    letI := ChartedSpace.comp H X M
    RiemannianMetric (fun x : M ↦ TangentSpace I x) :=
  letI := ChartedSpace.comp H X M
  { inner x := (RiemannianBundle.g (E := fun p : X ↦ TangentSpace I p)).inner (chartAt X x x)
    symm x := RiemannianBundle.g.symm (E := fun p : X ↦ TangentSpace I p) (chartAt X x x)
    pos x := RiemannianBundle.g.pos (E := fun p : X ↦ TangentSpace I p) (chartAt X x x)
    continuousAt x :=
      RiemannianBundle.g.continuousAt (E := fun p : X ↦ TangentSpace I p) (chartAt X x x)
    isVonNBounded x :=
      RiemannianBundle.g.isVonNBounded (E := fun p : X ↦ TangentSpace I p) (chartAt X x x) }

/-- At `x`, the metric read through the charts is the metric of `X` pulled back along the
derivative of the preferred chart at `x`. -/
@[simp]
theorem chartRiemannianMetric_inner (x : M) :
    letI := ChartedSpace.comp H X M
    ∀ v w : TangentSpace I x, (chartRiemannianMetric I X M).inner x v w =
      inner ℝ (mfderiv I I (chartAt X x) x v) (mfderiv I I (chartAt X x) x w) := by
  let := ChartedSpace.comp H X M
  intro v w
  -- The derivative of the preferred chart at `x` is the identity, and the inner product of `X` at
  -- `chartAt X x x` is the metric of `M` at `x` by definition.
  rw [(hasMFDerivAt_chartAt_comp x).mfderiv]
  exact rfl

variable [HasGroupoid M (smulGroupoid (Isom I X) X)]

/-- Every chart of an `(Isom X, X)`-manifold is a local isometry from the metric read through the
charts to the metric of `X`. -/
theorem inner_mfderiv_of_mem_atlas {e : OpenPartialHomeomorph M X} (he : e ∈ atlas X M) {y : M}
    (hy : y ∈ e.source) :
    letI := ChartedSpace.comp H X M
    ∀ v w : TangentSpace I y, inner ℝ (mfderiv I I e y v) (mfderiv I I e y w) =
      (chartRiemannianMetric I X M).inner y v w := by
  let := ChartedSpace.comp H X M
  intro v w
  -- Near `y`, the chart `e` is an isometry `γ` of `X` after the preferred chart at `y`, whose
  -- derivative at `y` is the identity.
  obtain ⟨γ, hγ⟩ := exists_smul_eventuallyEq_chartAt (G := Isom I X) he hy
  have hd := (((γ.mdifferentiableAt _).hasMFDerivAt.comp y
    (hasMFDerivAt_chartAt_comp y)).congr_of_eventuallyEq hγ).mfderiv
  rw [hd, hγ.eq_of_nhds]
  exact γ.inner_mfderiv (chartAt X y y) v w

/-- The metric read through the charts is the only Riemannian metric on an `(Isom X, X)`-manifold
for which every chart is a local isometry to `X`. -/
theorem eq_chartRiemannianMetric_iff
    (g : letI := ChartedSpace.comp H X M; RiemannianMetric (fun x : M ↦ TangentSpace I x)) :
    letI := ChartedSpace.comp H X M
    g = chartRiemannianMetric I X M ↔ ∀ e ∈ atlas X M, ∀ y ∈ e.source, ∀ v w : TangentSpace I y,
      inner ℝ (mfderiv I I e y v) (mfderiv I I e y w) = g.inner y v w := by
  let := ChartedSpace.comp H X M
  refine ⟨fun hg e he y hy v w ↦ hg ▸ inner_mfderiv_of_mem_atlas he hy v w, fun h ↦ ?_⟩
  obtain ⟨inner, symm, pos, continuousAt, isVonNBounded⟩ := g
  obtain rfl : inner = (chartRiemannianMetric I X M).inner := by
    funext y
    ext v w
    rw [← h _ (chart_mem_atlas X y) y (mem_chart_source X y), chartRiemannianMetric_inner]
  rfl

/-! ### Smoothness -/

section Smoothness

variable [IsManifold I 1 X] {n : ℕ∞ω}
  [IsContMDiffRiemannianBundle I n E (fun x : X ↦ TangentSpace I x)]

variable (I X M n) in
/-- The metric of an `(Isom X, X)`-manifold read through its charts, bundled as a `C^n` Riemannian
metric for the smooth structure of the composite charts, when the metric of `X` is `C^n`. -/
def contMDiffChartRiemannianMetric :
    letI := ChartedSpace.comp H X M
    haveI := isManifold_of_hasGroupoid_smulGroupoid I 1 (Isom I X) (X := X) M
    ContMDiffRiemannianMetric I n E (fun x : M ↦ TangentSpace I x) :=
  letI := ChartedSpace.comp H X M
  haveI := isManifold_of_hasGroupoid_smulGroupoid I 1 (Isom I X) (X := X) M
  { chartRiemannianMetric I X M with
    contMDiff x₀ := by
      -- Near `x₀` the metric is the metric of `X` pulled back along the preferred chart at `x₀`,
      -- which is `C^(n+1)` at `x₀`.
      apply ((ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle (IB := I) (n := n) (F := E)
        (V := fun p : X ↦ TangentSpace I p)).contMDiffAt_pullback
        (contMDiffAt_chartAt_comp x₀)).congr_of_eventuallyEq
      filter_upwards [(chartAt X x₀).open_source.mem_nhds (mem_chart_source X x₀)] with y hy
      congr 1
      ext v w
      simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
        ContinuousLinearMap.precomp_apply,
        ContMDiffRiemannianMetric.ofIsContMDiffRiemannianBundle_inner]
      exact (inner_mfderiv_of_mem_atlas (chart_mem_atlas X x₀) hy v w).symm }

/-- The inner product of `contMDiffChartRiemannianMetric` is that of the metric read through the
charts. -/
@[simp]
theorem contMDiffChartRiemannianMetric_inner :
    letI := ChartedSpace.comp H X M
    haveI := isManifold_of_hasGroupoid_smulGroupoid I 1 (Isom I X) (X := X) M
    (contMDiffChartRiemannianMetric I X M n).inner = (chartRiemannianMetric I X M).inner :=
  (rfl)

/-- Forgetting smoothness of `contMDiffChartRiemannianMetric` gives the metric read through the
charts. -/
@[simp]
theorem contMDiffChartRiemannianMetric_toRiemannianMetric :
    letI := ChartedSpace.comp H X M
    haveI := isManifold_of_hasGroupoid_smulGroupoid I 1 (Isom I X) (X := X) M
    (contMDiffChartRiemannianMetric I X M n).toRiemannianMetric = chartRiemannianMetric I X M :=
  (rfl)

/-- Installed as the Riemannian bundle structure of an `(Isom X, X)`-manifold, the metric read
through the charts is `C^n` whenever the metric of `X` is. -/
theorem isContMDiffRiemannianBundle_chartRiemannianMetric :
    letI := ChartedSpace.comp H X M
    haveI := isManifold_of_hasGroupoid_smulGroupoid I 1 (Isom I X) (X := X) M
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
    IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x) :=
  letI := ChartedSpace.comp H X M
  haveI := isManifold_of_hasGroupoid_smulGroupoid I 1 (Isom I X) (X := X) M
  letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
  ⟨(contMDiffChartRiemannianMetric I X M n).inner,
    (contMDiffChartRiemannianMetric I X M n).contMDiff, fun _ _ _ ↦ rfl⟩

end Smoothness

/-! ### Charts as local isometries -/

section LocalIsometry

/-- The derivative of a chart `e` restricted to its source is the derivative of `e` after that of
the inclusion of the source. -/
private theorem mfderiv_restrict_of_mem_atlas {e : OpenPartialHomeomorph M X}
    (he : e ∈ atlas X M) (y : (⟨e.source, e.open_source⟩ : Opens M)) :
    letI := ChartedSpace.comp H X M
    mfderiv I I (fun z : (⟨e.source, e.open_source⟩ : Opens M) ↦ e z) y =
      (mfderiv I I e y).comp
        (mfderiv I I (Subtype.val : (⟨e.source, e.open_source⟩ : Opens M) → M) y) :=
  letI := ChartedSpace.comp H X M
  mfderiv_comp (f := Subtype.val) y
    (((contMDiffOn_of_mem_atlas_of_hasGroupoid_smulGroupoid (I := I) (n := 1) (Isom I X)
      he).contMDiffAt (e.open_source.mem_nhds y.property)).mdifferentiableAt one_ne_zero)
    (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)

variable [IsManifold I ∞ X]

variable (I) in
/-- A chart `e` of an `(Isom X, X)`-manifold, restricted to its source, is a local Riemannian
isometry from the chart metric restricted to the source to the metric of `X`. -/
theorem isLocalRiemannianIsometry_restrict_of_mem_atlas {e : OpenPartialHomeomorph M X}
    (he : e ∈ atlas X M) :
    letI := ChartedSpace.comp H X M
    haveI := isManifold_of_hasGroupoid_smulGroupoid I ∞ (Isom I X) (X := X) M
    letI : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨chartRiemannianMetric I X M⟩
    IsLocalRiemannianIsometry I I fun y : (⟨e.source, e.open_source⟩ : Opens M) ↦ e y := by
  let := ChartedSpace.comp H X M
  have := isManifold_of_hasGroupoid_smulGroupoid I ∞ (Isom I X) (X := X) M
  let : RiemannianBundle (fun y : M ↦ TangentSpace I y) := ⟨chartRiemannianMetric I X M⟩
  have hsmooth := contMDiffOn_of_mem_atlas_of_hasGroupoid_smulGroupoid (I := I) (n := ∞)
    (Isom I X) he
  have hderiv := mfderiv_restrict_of_mem_atlas (I := I) he
  refine ⟨fun y ↦ (hsmooth.contMDiffAt (e.open_source.mem_nhds y.property)).comp y
    contMDiff_subtypeVal.contMDiffAt, fun y ↦ ?_, fun y v w ↦ ?_⟩
  · -- Near `y`, the chart `e` is the preferred chart at `y`, whose derivative at `y` is the
    -- identity, followed by an isometry `γ` of `X`, whose derivative is invertible.
    obtain ⟨γ, hγ⟩ := exists_smul_eventuallyEq_chartAt (G := Isom I X) he y.property
    have hd := ((γ.mdifferentiableAt _).hasMFDerivAt.comp (y : M)
      (hasMFDerivAt_chartAt_comp (y : M))).congr_of_eventuallyEq hγ
    rw [hderiv, hd.mfderiv, TauCeti.Manifold.mfderiv_subtype_val]
    exact ((γ.toDiffeomorph.isInvertible_mfderiv (by simp)).comp
      ⟨ContinuousLinearEquiv.refl ℝ _, rfl⟩).comp ContinuousLinearMap.isInvertible_equiv
  · rw [hderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      inner_mfderiv_of_mem_atlas he y.property, Manifold.inner_tangentSpace_open,
      TauCeti.Manifold.mfderiv_subtype_val,
      ContinuousLinearEquiv.coe_coe]
    -- The installed bundle metric is `chartRiemannianMetric I X M`.
    rfl

variable (I) in
/-- The restricted chart equivalence is a local Riemannian isometry. -/
private theorem isLocalRiemannianIsometry_toHomeomorphSourceTarget_of_mem_atlas
    {C : OpenPartialHomeomorph M X} (hC : C ∈ atlas X M) :
    letI := ChartedSpace.comp H X M
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
    -- The bundled opens have the same carrier types as the set subtypes definitionally;
    -- specifying the opens makes their restricted manifold instances available.
    IsLocalRiemannianIsometry I I (show (⟨C.source, C.open_source⟩ : Opens M) →
      (⟨C.target, C.open_target⟩ : Opens X) from C.toHomeomorphSourceTarget) := by
  let := ChartedSpace.comp H X M
  have := isManifold_of_hasGroupoid_smulGroupoid I ∞ (Isom I X) (X := X) M
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
  let U : Opens M := ⟨C.source, C.open_source⟩
  let V : Opens X := ⟨C.target, C.open_target⟩
  let f : U → V := C.toHomeomorphSourceTarget
  have hmap : (Subtype.val : V → X) ∘ f = fun x : U ↦ C x :=
    funext C.toHomeomorphSourceTarget_apply_coe
  have hf₀ := isLocalRiemannianIsometry_restrict_of_mem_atlas I hC
  rw [← hmap] at hf₀
  exact IsLocalRiemannianIsometry.of_comp_left hf₀ (IsLocalRiemannianIsometry.subtype_val V)
    ((ContMDiff.subtypeVal_comp_iff V f).mp hf₀.contMDiff)

variable (I) in
/-- The inverse of the restricted chart equivalence is smooth. -/
private theorem contMDiff_symm_toHomeomorphSourceTarget_of_mem_atlas
    {C : OpenPartialHomeomorph M X} (hC : C ∈ atlas X M) :
    letI := ChartedSpace.comp H X M
    -- As for the forward chart, the set subtypes are definitionally the carriers of the
    -- bundled opens, which supply the restricted manifold instances for the inverse.
    ContMDiff I I ∞ (show (⟨C.target, C.open_target⟩ : Opens X) →
      (⟨C.source, C.open_source⟩ : Opens M) from C.toHomeomorphSourceTarget.symm) := by
  let := ChartedSpace.comp H X M
  have := isManifold_of_hasGroupoid_smulGroupoid I ∞ (Isom I X) (X := X) M
  let U : Opens M := ⟨C.source, C.open_source⟩
  let V : Opens X := ⟨C.target, C.open_target⟩
  let g : V → U := C.toHomeomorphSourceTarget.symm
  have hmap : (Subtype.val : U → M) ∘ g = fun w : V ↦ C.symm w :=
    funext C.toHomeomorphSourceTarget_symm_apply_coe
  apply (ContMDiff.subtypeVal_comp_iff U g).mp
  rw [hmap]
  have hback := contMDiffOn_symm_of_mem_atlas_of_hasGroupoid_contMDiffGroupoid
    (smulGroupoid_le_contMDiffGroupoid I ∞ (Isom I X) X) hC
  exact fun w ↦ (hback.contMDiffAt (C.open_target.mem_nhds w.property)).comp w
    (contMDiff_subtypeVal (U := V)).contMDiffAt

variable (I) in
/-- An atlas chart of an `(Isom X, X)`-manifold is a Riemannian isometry between its source
and target, with the source carrying the restricted chart metric. -/
def chartRiemannianIsometryOfMemAtlas
    {C : OpenPartialHomeomorph M X} (hC : C ∈ atlas X M) :
    letI := ChartedSpace.comp H X M
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
    RiemannianIsometry I I (⟨C.source, C.open_source⟩ : Opens M)
      (⟨C.target, C.open_target⟩ : Opens X) := by
  let := ChartedSpace.comp H X M
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
  let U : Opens M := ⟨C.source, C.open_source⟩
  let V : Opens X := ⟨C.target, C.open_target⟩
  -- The restricted homeomorphism acts on the same carrier types as these bundled opens.
  let e : U ≃ₜ V := C.toHomeomorphSourceTarget
  have hf : ⇑e.toEquiv = ⇑e := Homeomorph.coe_toEquiv e
  have hg : ⇑e.toEquiv.symm = ⇑e.symm := Homeomorph.coe_symm_toEquiv e
  have hlocal := isLocalRiemannianIsometry_toHomeomorphSourceTarget_of_mem_atlas I hC
  have hback := contMDiff_symm_toHomeomorphSourceTarget_of_mem_atlas I hC
  refine
    { toEquiv := e.toEquiv
      contMDiff_toFun := ?_
      contMDiff_invFun := ?_
      inner_mfderiv' := ?_ }
  · rw [hf]
    exact hlocal.contMDiff
  · rw [hg]
    exact hback
  · -- The tangent metric on each open subset is the restriction of the ambient metric.
    change ∀ (x : U) (v w : TangentSpace I x),
      inner ℝ (mfderiv I I (⇑e.toEquiv) x v) (mfderiv I I (⇑e.toEquiv) x w) = inner ℝ v w
    rw [hf]
    exact hlocal.inner_mfderiv

variable (I) in
/-- The bundled chart isometry evaluates to the original chart on its open source. -/
@[simp]
theorem coe_chartRiemannianIsometryOfMemAtlas
    {C : OpenPartialHomeomorph M X} (hC : C ∈ atlas X M) :
    letI := ChartedSpace.comp H X M
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
    ⇑(chartRiemannianIsometryOfMemAtlas I hC) =
      fun x ↦ ⟨C x, C.map_source x.property⟩ := by
  let := ChartedSpace.comp H X M
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
  rw [← RiemannianIsometry.coe_toDiffeomorph, ← Diffeomorph.coe_toEquiv]
  -- The underlying equivalence is the restricted chart by construction.
  change ⇑C.toHomeomorphSourceTarget.toEquiv = _
  rw [Homeomorph.coe_toEquiv]
  funext x
  apply Subtype.ext
  exact C.toHomeomorphSourceTarget_apply_coe x

variable (I) in
/-- The inverse of the bundled chart isometry evaluates to the inverse chart on its target. -/
@[simp]
theorem coe_symm_chartRiemannianIsometryOfMemAtlas
    {C : OpenPartialHomeomorph M X} (hC : C ∈ atlas X M) :
    letI := ChartedSpace.comp H X M
    letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
    ⇑(chartRiemannianIsometryOfMemAtlas I hC).symm =
      fun w ↦ ⟨C.symm w, C.map_target w.property⟩ := by
  let := ChartedSpace.comp H X M
  let : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨chartRiemannianMetric I X M⟩
  rw [RiemannianIsometry.coe_symm, ← Diffeomorph.coe_toEquiv, Diffeomorph.symm_toEquiv]
  -- The inverse equivalence is the inverse of the restricted chart by construction.
  change ⇑C.toHomeomorphSourceTarget.toEquiv.symm = _
  rw [Homeomorph.coe_symm_toEquiv]
  funext w
  apply Subtype.ext
  exact C.toHomeomorphSourceTarget_symm_apply_coe w

end LocalIsometry

end TauCeti
