/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import TauCeti.Geometry.Manifold.ExtChartAt
import TauCeti.Geometry.Manifold.Measure.Differentiable
import TauCeti.Geometry.Manifold.MFDeriv.Chart.TangentHom
import TauCeti.Geometry.Manifold.Sobolev.Map.Atlas
import TauCeti.Geometry.Manifold.Sobolev.Map.PreferredChart
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Bases
import TauCeti.Topology.Sets.OpenCover

/-!
# Restriction and locality of Sobolev maps between manifolds

Open subsets of manifolds carry the inherited charts. For the class `W^{1,p}_loc(M, N)`
(`TauCeti.IsSobolevMap`) and the weak differential (`TauCeti.HasWeakMFDerivMap`):

* **Restriction.** A member `f` restricts to a member on every open `U ⊆ M`
  (`TauCeti.IsSobolevMap.comp_subtypeVal`), and a weak differential `Df` restricts to
  `x ↦ Df x ∘ dι_x`, with `ι : U → M` the inclusion, whose differential is the identity of the model
  space (`TauCeti.HasWeakMFDerivMap.comp_subtypeVal`).
* **Open targets.** For an open `V ⊆ N`, a map into `V` is a member exactly when it is a member as a
  map into `N` (`TauCeti.isSobolevMap_subtypeVal_comp_iff`, `TauCeti.isSobolevMap_mk_iff`), and the
  weak differentials correspond (`TauCeti.hasWeakMFDerivMap_subtypeVal_comp_iff`).
* **Locality.** On boundaryless `C¹` manifolds, `f` is a member when every point has an open
  neighbourhood on which its restriction is one (`TauCeti.isSobolevMap_of_forall_exists_opens`);
  continuity need not be assumed. For a continuous map, being a weak differential is local in the
  same sense (`TauCeti.hasWeakMFDerivMap_of_forall_exists_opens`).
* **Gluing.** Weak differentials of the restrictions of a continuous map to the members of an
  arbitrary open cover glue to a weak differential of the map
  (`TauCeti.exists_hasWeakMFDerivMap_of_iSup_eq_top`), which restricts to each of them almost
  everywhere. The cover may be uncountable and `M` need not be second countable: the glued family
  takes at each point the value of the member that comes first in a well-order of the index type,
  and in each preferred chart only countably many members occur.

Locality of the weak differential fails for discontinuous maps, whose representatives may be tested
on domains that are too small.
-/

public section

open MeasureTheory Set TopologicalSpace Topology
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M E' H' N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
  {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x)} {p : ℝ≥0∞}

/-! ### Restriction to open subsets of the source -/

/-- The restriction of a member of `W^{1,p}_loc(M, N)` to an open subset `U` of `M` is a member of
`W^{1,p}_loc(U, N)`, for the charts that `U` inherits from `M`. -/
theorem IsSobolevMap.comp_subtypeVal [OpensMeasurableSpace E] (hf : IsSobolevMap I J p f)
    (U : Opens M) : IsSobolevMap I J p (f ∘ ((↑) : U → M)) :=
  hf.comp_of_extChartAt_symm_eq continuous_subtypeVal U.extChartAt_target_subset
    fun x _ hy ↦ U.coe_extChartAt_symm_apply x hy

/-- A weak differential `Df` of `f` restricts to an open subset `U` of `M`: at `x : U` it is `Df x`
composed with the differential of the inclusion, which is the identity of the model space. -/
theorem HasWeakMFDerivMap.comp_subtypeVal [OpensMeasurableSpace E] [IsManifold I 1 M]
    (h : HasWeakMFDerivMap I J f Df) (U : Opens M) :
    HasWeakMFDerivMap I J (f ∘ ((↑) : U → M))
      fun x : U ↦ (Df x).comp (mfderiv I I ((↑) : U → M) x) :=
  h.comp_of_extChartAt_symm_eq continuous_subtypeVal U.extChartAt_target_subset
    fun x _ hy ↦ U.coe_extChartAt_symm_apply x hy

/-! ### Open subsets of the target -/

section Target

variable {V : Opens N}

/-- **Open targets.** A map into an open subset `V` of `N` is in `W^{1,p}_loc(M, V)` exactly when
it is in `W^{1,p}_loc(M, N)` as a map into `N`. -/
@[simp]
theorem isSobolevMap_subtypeVal_comp_iff {g : M → V} :
    IsSobolevMap I J p (((↑) : V → N) ∘ g) ↔ IsSobolevMap I J p g :=
  isSobolevMap_comp_iff_of_extChartAt_eq IsInducing.subtypeVal
    (fun y ↦ ext fun z ↦ (V.mem_extChartAt_source_iff y z).symm)
    fun y z ↦ (V.extChartAt_apply y z).symm

/-- **Open targets.** A map `f : M → N` with values in an open subset `V` of `N` is in
`W^{1,p}_loc(M, V)` exactly when it is in `W^{1,p}_loc(M, N)`. -/
@[simp]
theorem isSobolevMap_mk_iff (hV : ∀ x, f x ∈ V) :
    IsSobolevMap I J p (fun x ↦ (⟨f x, hV x⟩ : V)) ↔ IsSobolevMap I J p f :=
  isSobolevMap_subtypeVal_comp_iff.symm

/-- **Open targets.** `Dg` is a weak differential of a map `g` into an open subset `V` of `N`
exactly when `Dg` followed by the differential of the inclusion, which is the identity of the model
space, is a weak differential of `g` as a map into `N`. -/
theorem hasWeakMFDerivMap_subtypeVal_comp_iff [OpensMeasurableSpace E] [IsManifold J 1 N]
    {g : M → V} {Dg : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (g x)} :
    HasWeakMFDerivMap I J (((↑) : V → N) ∘ g)
        (fun x ↦ (mfderiv J J ((↑) : V → N) (g x)).comp (Dg x)) ↔
      HasWeakMFDerivMap I J g Dg :=
  hasWeakMFDerivMap_comp_iff_of_extChartAt_eq continuous_subtypeVal
    (fun y ↦ ext fun z ↦ (V.mem_extChartAt_source_iff y z).symm)
    fun y z ↦ (V.extChartAt_apply y z).symm

end Target

/-! ### Locality -/

section Local

variable {U : Opens M}

omit [MeasureSpace E] in
/-- For `z ∈ U`, the domain of the representative of `f` in the restricted chart
`(chartAt H z).restr U` and the preferred chart at `f z` is the domain of the representative at `z`
of the restriction of `f` to `U`. -/
private theorem chartDomain_comp_subtypeVal_eq {z : M} (hzU : z ∈ U) :
    chartDomain I J (f ∘ ((↑) : U → M)) ⟨z, hzU⟩ =
      ⟨interior ((((chartAt H z).restr U).extend I).target ∩
        (((chartAt H z).restr U).extend I).symm ⁻¹' (f ⁻¹' (chartAt H' (f z)).source)),
        isOpen_interior⟩ := by
  refine Opens.ext ?_
  rw [coe_chartDomain, Opens.coe_mk, U.extend_restr_chartAt_target hzU]
  congr 1
  ext y
  refine and_congr_right fun hy ↦ ?_
  simp only [mem_preimage, U.extend_restr_chartAt_symm_apply hzU hy, Function.comp_apply,
    extChartAt_source]

omit [MeasureSpace E] in
/-- The representative of the restriction of `f` to `U`, in the preferred charts at `z ∈ U`, is the
representative of `f` in the restricted chart `(chartAt H z).restr U`. -/
private theorem writtenInExtChartAt_comp_subtypeVal_eqOn {z : M} (hzU : z ∈ U) :
    EqOn (writtenInExtChartAt I J (⟨z, hzU⟩ : U) (f ∘ ((↑) : U → M)))
      ((chartAt H' (f z)).extend J ∘ f ∘ (((chartAt H z).restr U).extend I).symm)
      (chartDomain I J (f ∘ ((↑) : U → M)) ⟨z, hzU⟩) := fun y hy ↦ by
  simp only [writtenInExtChartAt, Function.comp_apply,
    U.extend_restr_chartAt_symm_apply hzU (chartDomain_subset hy).1, extChartAt]

omit [MeasureSpace E] in
/-- For `z ∈ U`, the chart expression of the restriction of `Df` to `U`, in the preferred chart of
`U` at `z`, is that of `Df` in the restricted chart `(chartAt H z).restr U`. The chart `e'` of the
target is arbitrary. -/
theorem chartTangentHom_comp_subtypeVal_eq_restr [IsManifold I 1 M] {z : M} (hzU : z ∈ U)
    (e' : OpenPartialHomeomorph N H') {y : E} (hy : y ∈ (extChartAt I (⟨z, hzU⟩ : U)).target) :
    chartTangentHom I J (chartAt H (⟨z, hzU⟩ : U)) e' (f ∘ ((↑) : U → M))
        (fun x : U ↦ (Df x).comp (mfderiv I I ((↑) : U → M) x)) y =
      chartTangentHom I J ((chartAt H z).restr U) e' f Df y := by
  refine (chartTangentHom_comp_of_extChartAt_symm_eq (θ := ((↑) : U → M)) continuous_subtypeVal
    U.extChartAt_target_subset (fun x _ hy ↦ U.coe_extChartAt_symm_apply x hy) e'
    ⟨z, hzU⟩ hy).trans ?_
  -- The restricted chart has the inverse of the chart at `z`, so the two expressions agree.
  have hsymm : ⇑(((chartAt H z).restr U).extend I).symm = ((chartAt H z).extend I).symm := by
    ext w
    simp only [OpenPartialHomeomorph.extend_coe_symm, OpenPartialHomeomorph.restr_symm_apply,
      Function.comp_apply]
  rw [chartTangentHom_apply, chartTangentHom_apply, hsymm]

omit [MeasureSpace E] in
/-- **Chart witness for locality.** For `z ∈ U`, the restricted chart `(chartAt H z).restr U` and
the preferred chart at `f z` belong to the maximal atlases and contain `z` and `f z`, and the domain
of the representative of `f` in them is that of the restriction of `f` to `U` at `z`. So a property
`P` of this chart pair and the domain of the restriction gives a chart pair around `z` with `P`. -/
private theorem exists_mem_maximalAtlas_of_comp_subtypeVal [IsManifold I 1 M] [IsManifold J 1 N]
    {z : M} (hzU : z ∈ U)
    (P : OpenPartialHomeomorph M H → OpenPartialHomeomorph N H' → Opens E → Prop)
    (hP : P ((chartAt H z).restr U) (chartAt H' (f z))
      (chartDomain I J (f ∘ ((↑) : U → M)) ⟨z, hzU⟩)) :
    ∃ e ∈ IsManifold.maximalAtlas I 1 M, ∃ e' ∈ IsManifold.maximalAtlas J 1 N,
      z ∈ e.source ∧ f z ∈ e'.source ∧ P e e' ⟨interior ((e.extend I).target ∩
        (e.extend I).symm ⁻¹' (f ⁻¹' e'.source)), isOpen_interior⟩ := by
  refine ⟨(chartAt H z).restr U,
    restr_mem_maximalAtlas _ (IsManifold.chart_mem_maximalAtlas z) U.isOpen, chartAt H' (f z),
    IsManifold.chart_mem_maximalAtlas (f z), by simp [U.isOpen.interior_eq, hzU],
    mem_chart_source H' (f z), ?_⟩
  rwa [← chartDomain_comp_subtypeVal_eq (J := J) (f := f) hzU]

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [J.Boundaryless] [IsManifold I 1 M] [IsManifold J 1 N]

/-- **Locality.** Between boundaryless `C¹` manifolds, a map is in `W^{1,p}_loc(M, N)` when every
point of `M` has an open neighbourhood `U` on which its restriction is in `W^{1,p}_loc(U, N)`. -/
theorem isSobolevMap_of_forall_exists_opens
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ IsSobolevMap I J p (f ∘ ((↑) : U → M))) :
    IsSobolevMap I J p f := by
  have hf : Continuous f := continuous_iff_continuousAt.2 fun x ↦ by
    obtain ⟨U, hxU, hU⟩ := h x
    exact (U.isOpenEmbedding'.continuousAt_iff (x := ⟨x, hxU⟩)).1 hU.continuous.continuousAt
  -- If `M` is empty there is nothing to test; otherwise the target model is complete.
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact isSobolevMap_iff.2 ⟨hf, fun x ↦ (hM.false x).elim⟩
  have : CompleteSpace E' := by
    obtain ⟨U, hxU, hU⟩ := h x₀
    exact (hU.memW1pLoc ⟨x₀, hxU⟩).completeSpace
  refine isSobolevMap_iff_forall_mem_maximalAtlas.2 ⟨hf, fun e he e' he' ↦
    memW1pLoc_extend_comp_extend_symm_of_forall_exists hf he he' fun z _ ↦ ?_⟩
  obtain ⟨U, hzU, hU⟩ := h z
  exact exists_mem_maximalAtlas_of_comp_subtypeVal hzU
    (fun e e' Ω ↦ MemW1pLoc p Ω (e'.extend J ∘ f ∘ (e.extend I).symm))
    ((hU.memW1pLoc ⟨z, hzU⟩).congr (writtenInExtChartAt_comp_subtypeVal_eqOn hzU).symm)

/-- **Sheaf property.** Between boundaryless `C¹` manifolds, for open sets `U i` covering `M`, a map
is in `W^{1,p}_loc(M, N)` exactly when each restriction is in `W^{1,p}_loc(U i, N)`. -/
theorem isSobolevMap_iff_of_iSup_eq_top {ι : Sort*} {U : ι → Opens M} (hU : iSup U = ⊤) :
    IsSobolevMap I J p f ↔ ∀ i, IsSobolevMap I J p (f ∘ ((↑) : U i → M)) := by
  refine ⟨fun hf i ↦ hf.comp_subtypeVal (U i),
    fun h ↦ isSobolevMap_of_forall_exists_opens fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Opens.mem_top x))
  exact ⟨U i, hi, h i⟩

/-- **Locality of the weak differential.** Between boundaryless `C¹` manifolds, `Df` is a weak
differential of the continuous map `f` when every point of `M` has an open neighbourhood `U` on
which the restriction of `Df` is a weak differential of the restriction of `f`. -/
theorem hasWeakMFDerivMap_of_forall_exists_opens (hf : Continuous f)
    (h : ∀ x : M, ∃ U : Opens M, x ∈ U ∧ HasWeakMFDerivMap I J (f ∘ ((↑) : U → M))
      fun x : U ↦ (Df x).comp (mfderiv I I ((↑) : U → M) x)) :
    HasWeakMFDerivMap I J f Df := by
  -- If `M` is empty there is nothing to test; otherwise the target model is complete.
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact hasWeakMFDerivMap_iff.2 fun x ↦ (hM.false x).elim
  have : CompleteSpace E' := by
    obtain ⟨U, hxU, hU⟩ := h x₀
    exact (hasWeakMFDerivMap_iff.1 hU ⟨x₀, hxU⟩).completeSpace
  refine (hasWeakMFDerivMap_iff_forall_mem_maximalAtlas hf).2 fun e he e' he' ↦
    hasWeakFDerivOn_extend_comp_extend_symm_of_forall_exists hf he he' fun z _ ↦ ?_
  obtain ⟨U, hzU, hU⟩ := h z
  refine exists_mem_maximalAtlas_of_comp_subtypeVal hzU (fun e e' Ω ↦ HasWeakFDerivOn volume Ω
    (e'.extend J ∘ f ∘ (e.extend I).symm) (chartTangentHom I J e e' f Df)) ?_
  have hΩ := (chartDomain I J (f ∘ ((↑) : U → M)) ⟨z, hzU⟩).isOpen.measurableSet
  exact ((hasWeakMFDerivMap_iff.1 hU ⟨z, hzU⟩).congr_ae (ae_restrict_of_forall_mem hΩ
    (writtenInExtChartAt_comp_subtypeVal_eqOn hzU))).congr_ae_deriv
      (ae_restrict_of_forall_mem hΩ fun y hy ↦
        chartTangentHom_comp_subtypeVal_eq_restr hzU (chartAt H' (f z)) (chartDomain_subset hy).1)

/-- **Sheaf property of the weak differential.** Between boundaryless `C¹` manifolds, for open sets
`U i` covering `M`, `Df` is a weak differential of the continuous map `f` exactly when its
restriction to each `U i` is a weak differential of the restriction of `f`. -/
theorem hasWeakMFDerivMap_iff_of_iSup_eq_top (hf : Continuous f) {ι : Sort*} {U : ι → Opens M}
    (hU : iSup U = ⊤) :
    HasWeakMFDerivMap I J f Df ↔ ∀ i, HasWeakMFDerivMap I J (f ∘ ((↑) : U i → M))
      fun x : U i ↦ (Df x).comp (mfderiv I I ((↑) : U i → M) x) := by
  refine ⟨fun h i ↦ h.comp_subtypeVal (U i),
    fun h ↦ hasWeakMFDerivMap_of_forall_exists_opens hf fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hU.ge (Opens.mem_top x))
  exact ⟨U i, hi, h i⟩

end Local

/-! ### Gluing -/

section Gluing

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [IsManifold I 1 M] [IsManifold J 1 N] {ι : Type*} {U : ι → Opens M}
  {D : ∀ i, (x : U i) → TangentSpace I x →L[ℝ] TangentSpace J (f x)}

/-- Weak differentials of the restrictions of a continuous map to `U i` and to `U j` agree almost
everywhere on a second-countable open subset of the overlap, as families on `U i`. -/
private theorem isNullSet_ne_of_le (hf : Continuous f)
    (hD : ∀ i, HasWeakMFDerivMap I J (f ∘ ((↑) : U i → M)) (D i)) {i j : ι} {W : Opens M}
    [SecondCountableTopology W] (hi : W ≤ U i) (hj : W ≤ U j) :
    IsNullSet I {x : U i | ∃ hx : (x : M) ∈ W, ∃ v : E, D j ⟨x, hj hx⟩ v ≠ D i x v} := by
  have hres (k : ι) (hk : W ≤ U k) := (hD k).comp_of_extChartAt_symm_eq
    (θ := Opens.inclusion hk) (Opens.isOpenEmbedding_of_le hk).continuous
    (extChartAt_target_subset_inclusion hk) fun x _ ↦ inclusion_extChartAt_symm_apply hk x
  have hnull := Manifold.ae_iff.1 ((hres j hj).ae_eq (hf.comp continuous_subtypeVal) (hres i hi))
  refine (hnull.image_of_mdifferentiableOn le_rfl (g := Opens.inclusion hi) (J := I)
    ((contMDiff_inclusion hi).mdifferentiable one_ne_zero).mdifferentiableOn).mono ?_
  rintro x ⟨hx, v, hv⟩
  refine ⟨⟨x, hx⟩, fun h ↦ hv ?_, rfl⟩
  -- The differentials of the inclusions fix every vector of the model space.
  exact (congrArg (D j ⟨x, hj hx⟩) (Manifold.mfderiv_inclusion_apply hj ⟨x, hx⟩ v)).symm.trans
    ((DFunLike.congr_fun h v).trans
      (congrArg (D i ⟨x, hi hx⟩) (Manifold.mfderiv_inclusion_apply hi ⟨x, hx⟩ v)))

/-- **Gluing weak differentials.** Between boundaryless `C¹` manifolds, let `f` be continuous and
let the open sets `U i`, for an arbitrary index type, cover `M`. Weak differentials `D i` of the
restrictions of `f` to `U i` glue to a weak differential of `f`, which restricts to `D i` almost
everywhere on each `U i`. -/
theorem exists_hasWeakMFDerivMap_of_iSup_eq_top [I.Boundaryless] [J.Boundaryless]
    (hf : Continuous f) (hU : iSup U = ⊤)
    (hD : ∀ i, HasWeakMFDerivMap I J (f ∘ ((↑) : U i → M)) (D i)) :
    ∃ Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J (f x), HasWeakMFDerivMap I J f Df ∧
      ∀ i, ∀ᶠ x : U i in Manifold.ae I (U i),
        (Df x).comp (mfderiv I I ((↑) : U i → M) x) = D i x := by
  have hcov (s : Set M) : s ⊆ ⋃ i, (U i : Set M) := fun x _ ↦
    mem_iUnion.2 ((Opens.iSup_eq_top_iff_forall_exists_mem U).1 hU x)
  -- At each point, take the value of the first member of the cover that contains it.
  let wf := (WellOrderingRel.isWellOrder (α := ι)).wf
  let c (x : M) : ι := wf.min {i | x ∈ (U i : Set M)} (mem_iUnion.1 (hcov univ (mem_univ x)))
  have hc (x : M) : x ∈ U (c x) := wf.min_mem {i | x ∈ (U i : Set M)} _
  let Df (x : M) : TangentSpace I x →L[ℝ] TangentSpace J (f x) :=
    (D (c x) ⟨x, hc x⟩).comp
      (Manifold.tangentSpaceOpenEquiv (I := I) (⟨x, hc x⟩ : U (c x))).symm.toContinuousLinearMap
  have hae (i : ι) : ∀ᶠ x : U i in Manifold.ae I (U i),
      (Df x).comp (mfderiv I I ((↑) : U i → M) x) = D i x := by
    -- Near each point only countably many members are first, and each agrees with `D i`.
    refine Manifold.ae_iff.2 (isNullSet_iff_forall_exists_nhds.2 fun x _ ↦ ?_)
    have := I.secondCountableTopology
    have := (chartAt H (x : M)).secondCountableTopology_source
    let C : Opens M := chartSource (H := H) (x : M)
    refine ⟨((↑) : U i → M) ⁻¹' C, (C.isOpen.preimage continuous_subtypeVal).mem_nhds
      (mem_chart_source H (x : M)), ?_⟩
    have hq := wf.countable_range_min_of_isOpen_cover (fun i ↦ (U i).isOpen) (hcov C)
    have hW (j : ι) : SecondCountableTopology (U i ⊓ U j ⊓ C : Opens M) :=
      (IsEmbedding.inclusion (inf_le_right : U i ⊓ U j ⊓ C ≤ C)).secondCountableTopology
    refine (IsNullSet.biUnion hq fun j _ ↦ isNullSet_ne_of_le (W := U i ⊓ U j ⊓ C) (i := i)
      (j := j) hf hD (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right)).mono ?_
    rintro y ⟨hy, hyC⟩
    refine mem_iUnion₂.2 ⟨c y, mem_range_self (⟨y, hyC⟩ : C), ⟨⟨y.property, hc y⟩, hyC⟩, ?_⟩
    by_contra! hv
    refine hy (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [ContinuousLinearMap.comp_apply, Manifold.mfderiv_subtype_val_apply]
    exact (congrArg (D (c y) ⟨y, hc y⟩)
      (Manifold.tangentSpaceOpenEquiv_symm_apply _ v)).trans (hv v)
  exact ⟨Df, (hasWeakMFDerivMap_iff_of_iSup_eq_top hf hU).2 fun i ↦
    (hD i).congr_ae_deriv ((hae i).mono fun _ h ↦ h.symm), hae⟩

end Gluing

end TauCeti
