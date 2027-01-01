/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.Geometry.Manifold.VectorBundle.Basic
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Topology.VectorBundle.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.PreferredChartReading
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import TauCeti.Analysis.Calculus.ContDiff.Indicator
import TauCeti.Geometry.Manifold.VectorBundle.Trivialization
import TauCeti.Topology.VectorBundle.Trivialization

/-!
# Finite atlases of bundle charts

Let `M` be a manifold modelled on `E` and `V → M` a fibre bundle with model fibre `F`. A
`TauCeti.FiniteBundleAtlas E M F V` is a finite cover of `M` by open sets `dom i`, each with compact
closure inside the source of the preferred manifold chart and the base set of the preferred bundle
trivialization at a point `center i`. Every compact Hausdorff manifold has one
(`TauCeti.FiniteBundleAtlas.nonempty`), even one whose chart domains have
closures inside any prescribed open neighbourhoods of their centres
(`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset`), or, for a model space in which closed
balls are compact, one whose chart images are open balls
(`TauCeti.FiniteBundleAtlas.exists_image_eq_ball`), and the chart domains of a finite bundle
atlas of a Hausdorff manifold, or of any family of its charts still covering it, have a shrinking
(`TauCeti.FiniteBundleAtlas.exists_isOpen_closure_subset_dom`). Such atlases are the finite chart
data from which function spaces of sections, such as Sobolev spaces, are built chartwise.

The same chart domains serve as a finite bundle atlas of any other fibre bundle `V'` over `M` as
soon as their closures also lie in the base sets of the preferred trivializations of `V'`
(`TauCeti.FiniteBundleAtlas.ofBaseSet`); such joint atlases exist on every compact Hausdorff
manifold (`TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`).

In chart `i` a section `s` is read as the `F`-valued function `A.coord i s` on the open set
`A.image i = chart i '' dom i` of the model space. On the overlap `A.overlap i i'` of two charts,
read in chart `i'`, the coordinates in chart `i'` are the coordinate change of the bundle applied
to the coordinates in chart `i` composed with the chart transition `A.transition i i'`
(`TauCeti.FiniteBundleAtlas.coord_eq_coordChange`). For a `Cⁿ` manifold without boundary with
model `𝓘(𝕜, E)`, over any field `𝕜` over which `E` is a normed space, chart transitions are `Cⁿ`
over `𝕜` on the overlaps (`TauCeti.FiniteBundleAtlas.contDiffOn_transition`); for a real `C¹`
manifold they are differentiable (`TauCeti.FiniteBundleAtlas.differentiableOn_transition`), and
for a Riemann surface, modelled on `ℂ`, they are holomorphic
(`TauCeti.FiniteBundleAtlas.hasDerivAt_transition`). Charts of manifolds modelled on the
closed upper half-plane are read in `ℂ` in
`TauCeti.Geometry.Manifold.VectorBundle.FiniteBundleAtlas.HalfPlane`.

## Main definitions

* `TauCeti.FiniteBundleAtlas E M F V`: a finite cover of `M` by relatively compact open sets inside
  preferred manifold and bundle charts.
* `TauCeti.FiniteBundleAtlas.image`, `TauCeti.FiniteBundleAtlas.overlap`: chart images of the chart
  domains and of their pairwise intersections.
* `TauCeti.FiniteBundleAtlas.transition`: the chart transition between two charts.
* `TauCeti.FiniteBundleAtlas.coord`: a section read in a chart.
* `TauCeti.FiniteBundleAtlas.preferredChartReading_center`: the reading of a section in the
  preferred charts at the centre of a chart is its reading in that chart.
* `TauCeti.FiniteBundleAtlas.chartSection`: the section with prescribed coordinates on the domain
  of one chart, extended by zero.
* `TauCeti.FiniteBundleAtlas.ofBaseSet`: the charts of an atlas of `V` as an atlas of `V'`.
* `TauCeti.FiniteBundleAtlas.enlarge`: the same charts with larger chart domains.
* `TauCeti.FiniteBundleAtlas.append`: the union of two finite bundle atlases of `V`.
* `TauCeti.FiniteBundleAtlas.focus`: the same charts, with a closed set inside the domain of one
  chart removed from the domains of the others.

## Main results

* `TauCeti.FiniteBundleAtlas.nonempty`: compact Hausdorff manifolds have finite bundle atlases.
* `TauCeti.FiniteBundleAtlas.exists_dom_eq`: on a compact manifold, finitely many of any family of
  admissible neighbourhoods of the points are the chart domains of a finite bundle atlas.
* `TauCeti.FiniteBundleAtlas.exists_closure_dom_subset`,
  `TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet`,
  `TauCeti.FiniteBundleAtlas.exists_closure_dom_subset_baseSet₂`: existence of atlases subordinate
  to given neighbourhoods, and of joint atlases of two and of three bundles.
* `TauCeti.FiniteBundleAtlas.exists_image_eq_ball` and
  `TauCeti.FiniteBundleAtlas.exists_forall_convex_image`: over a proper model space, existence of
  atlases whose chart images are balls, respectively convex.
* `TauCeti.FiniteBundleAtlas.compactSpace`: a manifold with a finite bundle atlas is compact.
* `TauCeti.FiniteBundleAtlas.t2Space`: if the model is Hausdorff, so is the manifold.
* `TauCeti.FiniteBundleAtlas.exists_isOpen_closure_subset_dom`: the chart domains of a finite
  bundle atlas of a Hausdorff manifold, or of any family of its charts still covering it, have a
  shrinking.
* `TauCeti.FiniteBundleAtlas.compactSpace_closure_image`: the closures of the chart images are
  compact spaces.
* `TauCeti.FiniteBundleAtlas.continuousOn_coord_target_inter_preimage_baseSet`: the chart
  expression of a continuous section is continuous on the part of the chart target over which the
  bundle is trivialized; in particular on the chart image
  (`TauCeti.FiniteBundleAtlas.continuousOn_coord`).
* `TauCeti.FiniteBundleAtlas.eq_of_forall_eqOn_coord`: a section is determined by its chart
  expressions on the chart images.
* `TauCeti.FiniteBundleAtlas.coord_eq_continuousLinearMapAt` and
  `TauCeti.FiniteBundleAtlas.coord_chart_eq_continuousLinearMapAt`: the reading of a section is the
  trivialization applied to its value.
* `TauCeti.FiniteBundleAtlas.coord_eq_coordChange`: coordinates in two charts differ by the
  coordinate change of the bundle; `TauCeti.FiniteBundleAtlas.coord_eq_coordChangeL_coord` and
  `TauCeti.FiniteBundleAtlas.coord_chart_eq_coordChangeL_coord_chart` are the same for charts of
  two different atlases.
* `TauCeti.FiniteBundleAtlas.exists_continuous_coord_eqOn`: functions continuous on the chart
  images and related by these coordinate changes are the chart expressions of a continuous section.
* `TauCeti.FiniteBundleAtlas.contDiffOn_transition`: chart transitions of a `Cⁿ` manifold with
  model `𝓘(𝕜, E)`, over any field `𝕜`, are `Cⁿ` over `𝕜`.
* `TauCeti.FiniteBundleAtlas.hasDerivAt_transition`: chart transitions of a Riemann surface are
  holomorphic.
* `TauCeti.FiniteBundleAtlas.differentiableOn_transition`: chart transitions are differentiable
  for a `C¹` manifold.
* `TauCeti.FiniteBundleAtlas.exists_bound_comp_chart_symm`: a `C¹` function read in a chart is
  bounded, with bounded derivative, on the chart image.
* `TauCeti.FiniteBundleAtlas.exists_contDiff_eqOn_comp_chart_symm`: a `Cⁿ` function supported in
  a chart domain, read in the chart and extended by zero, is `Cⁿ` on the model space.
* `TauCeti.FiniteBundleAtlas.contMDiff_smul_chartSection`: a `Cⁿ` cutoff supported in a chart
  domain times a section that is `Cⁿ` in that chart is a `Cⁿ` section.
* `TauCeti.FiniteBundleAtlas.contDiffOn_coord`: the chart coordinates of a `Cᵏ` section of a `Cᵏ`
  vector bundle are `Cᵏ`, on an open set containing the compact image of the closure of the chart
  domain (`TauCeti.FiniteBundleAtlas.chart_image_closure_dom_subset`), in particular on the chart
  image (`TauCeti.FiniteBundleAtlas.contDiffOn_coord_image`). More generally, the
  expression of such a section in any chart of the maximal atlas and any trivialization of the
  trivialization atlas is `Cᵏ` (`TauCeti.contDiffOn_trivialization_comp_chart_symm_of_contMDiff`).
* `TauCeti.FiniteBundleAtlas.contMDiff_of_forall_contDiffOn_coord`: conversely, a section whose
  chart expressions are `Cⁿ` on the chart images is `Cⁿ`.
* `TauCeti.FiniteBundleAtlas.differentiableAt_coord`: the chart coordinates of a section
  differentiable at a point of a chart domain are differentiable at its chart point, and
  `TauCeti.FiniteBundleAtlas.differentiableOn_coord_image`: those of a differentiable section are
  differentiable on the chart images.
* `TauCeti.FiniteBundleAtlas.differentiableAt_coordChangeL_apply`: for a `C¹` vector bundle, a
  coordinate change between two trivializations of the atlas, read in a chart and applied to a
  fixed vector, is differentiable where both trivializations are defined.
-/

public section

noncomputable section

open Bundle Set TopologicalSpace
open scoped Manifold Topology

universe u

namespace TauCeti

section Atlas

variable (E : Type u) [TopologicalSpace E] (M : Type*) [TopologicalSpace M] [ChartedSpace E M]
  (F : Type*) [TopologicalSpace F] (V : M → Type*) [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

/-- A finite atlas of bundle charts: finitely many open sets `dom i` covering `M`, each with compact
closure contained in the source of the preferred manifold chart `chartAt E (center i)` and in the
base set of the preferred trivialization `trivializationAt F V (center i)`. Relative compactness
makes continuous functions on these chart sources and base sets, such as the coordinate changes of
the bundle, bounded on the chart domains. -/
structure FiniteBundleAtlas where
  /-- The number of charts. -/
  n : ℕ
  /-- The point whose preferred charts are used for the `i`th chart. -/
  center : Fin n → M
  /-- The domain of the `i`th chart. -/
  dom : Fin n → Set M
  isOpen_dom : ∀ i, IsOpen (dom i)
  isCompact_closure_dom : ∀ i, IsCompact (closure (dom i))
  closure_dom_subset_source : ∀ i, closure (dom i) ⊆ (chartAt E (center i)).source
  closure_dom_subset_baseSet : ∀ i, closure (dom i) ⊆ (trivializationAt F V (center i)).baseSet
  iUnion_dom : ⋃ i, dom i = univ

variable {E M F V}
  {F' : Type*} [TopologicalSpace F'] {V' : M → Type*} [TopologicalSpace (TotalSpace F' V')]
  [∀ x, TopologicalSpace (V' x)] [FiberBundle F' V']

namespace FiniteBundleAtlas

/-- **Atlases with prescribed chart domains.** On a compact manifold, let `D x` be an open
neighbourhood of each point `x` whose closure is compact and lies in the source of the preferred
manifold chart and the base set of the preferred bundle trivialization at `x`. Then finitely many
of the sets `D x` are the chart domains of a finite bundle atlas, `A.dom i = D (A.center i)`. -/
theorem exists_dom_eq [CompactSpace M] (D : M → Set M) (hD : ∀ x, IsOpen (D x))
    (hxD : ∀ x, x ∈ D x) (hDc : ∀ x, IsCompact (closure (D x)))
    (hDs : ∀ x, closure (D x) ⊆ (chartAt E x).source)
    (hDb : ∀ x, closure (D x) ⊆ (trivializationAt F V x).baseSet) :
    ∃ A : FiniteBundleAtlas E M F V, ∀ i, A.dom i = D (A.center i) := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover D hD fun x _ ↦ mem_iUnion.2 ⟨x, hxD x⟩
  let c : Fin t.card → M := fun i ↦ (t.equivFin.symm i).val
  refine ⟨⟨t.card, c, fun i ↦ D (c i), fun i ↦ hD _, fun i ↦ hDc _, fun i ↦ hDs _, fun i ↦ hDb _,
    eq_univ_of_forall fun x ↦ ?_⟩, fun i ↦ rfl⟩
  obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht (mem_univ x))
  exact mem_iUnion.2 ⟨t.equivFin ⟨y, hy⟩, by simpa [c] using hxy⟩

/-- **Atlases subordinate to given neighbourhoods.** On a compact Hausdorff manifold, for every
family of open neighbourhoods `U x ∋ x` there is a finite bundle atlas whose chart domains have
closures inside the neighbourhood of their centre. -/
theorem exists_closure_dom_subset [CompactSpace M] [T2Space M]
    (U : M → Set M) (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ A : FiniteBundleAtlas E M F V, ∀ i, closure (A.dom i) ⊆ U (A.center i) := by
  let W : M → Set M := fun x ↦ U x ∩ ((chartAt E x).source ∩ (trivializationAt F V x).baseSet)
  have hW (x : M) : IsOpen (W x) :=
    (hU x).inter ((chartAt E x).open_source.inter (trivializationAt F V x).open_baseSet)
  have hxW (x : M) : x ∈ W x :=
    ⟨hxU x, mem_chart_source E x, mem_baseSet_trivializationAt F V x⟩
  -- Shrink each `W x` to the interior of a compact neighbourhood of `x` inside it.
  choose K hK hxK hKW using fun x ↦ exists_compact_subset (hW x) (hxW x)
  have hcl (x : M) : closure (interior (K x)) ⊆ W x :=
    (closure_mono interior_subset).trans ((hK x).isClosed.closure_subset.trans (hKW x))
  obtain ⟨A, hA⟩ := exists_dom_eq (F := F) (V := V) (fun x ↦ interior (K x))
    (fun _ ↦ isOpen_interior) hxK (fun x ↦ (hK x).closure_of_subset interior_subset)
    (fun x ↦ (hcl x).trans (inter_subset_right.trans inter_subset_left))
    fun x ↦ (hcl x).trans (inter_subset_right.trans inter_subset_right)
  exact ⟨A, fun i ↦ by rw [hA i]; exact (hcl _).trans inter_subset_left⟩

/-- A compact Hausdorff manifold has a finite bundle atlas. -/
theorem nonempty [CompactSpace M] [T2Space M] :
    Nonempty (FiniteBundleAtlas E M F V) :=
  (exists_closure_dom_subset (fun _ ↦ univ) (fun _ ↦ isOpen_univ) fun _ ↦ mem_univ _).elim
    fun A _ ↦ ⟨A⟩

variable (F' V') in
/-- **Joint atlases.** A compact Hausdorff manifold has a
finite bundle atlas of `V` whose chart domains have closures inside the base sets of the preferred
trivializations of a second fibre bundle `V'`, so that the same charts form an atlas of `V'`
(`TauCeti.FiniteBundleAtlas.ofBaseSet`). -/
theorem exists_closure_dom_subset_baseSet [CompactSpace M] [T2Space M] :
    ∃ A : FiniteBundleAtlas E M F V,
      ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet :=
  exists_closure_dom_subset _ (fun x ↦ (trivializationAt F' V' x).open_baseSet)
    fun x ↦ mem_baseSet_trivializationAt F' V' x

variable (F' V') in
/-- **Joint atlases of three bundles.** A compact Hausdorff manifold has a finite bundle atlas of
`V` whose chart domains have closures inside the base sets of the preferred trivializations of two
further fibre bundles `V'` and `V''`. -/
theorem exists_closure_dom_subset_baseSet₂ [CompactSpace M] [T2Space M]
    (F'' : Type*) [TopologicalSpace F''] (V'' : M → Type*) [TopologicalSpace (TotalSpace F'' V'')]
    [∀ x, TopologicalSpace (V'' x)] [FiberBundle F'' V''] :
    ∃ A : FiniteBundleAtlas E M F V,
      (∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) ∧
        ∀ i, closure (A.dom i) ⊆ (trivializationAt F'' V'' (A.center i)).baseSet := by
  obtain ⟨A, hA⟩ := exists_closure_dom_subset (E := E) (F := F) (V := V)
    (fun x ↦ (trivializationAt F' V' x).baseSet ∩ (trivializationAt F'' V'' x).baseSet)
    (fun x ↦ (trivializationAt F' V' x).open_baseSet.inter
      (trivializationAt F'' V'' x).open_baseSet)
    fun x ↦ ⟨mem_baseSet_trivializationAt F' V' x, mem_baseSet_trivializationAt F'' V'' x⟩
  exact ⟨A, fun i ↦ (hA i).trans inter_subset_left, fun i ↦ (hA i).trans inter_subset_right⟩

variable (A : FiniteBundleAtlas E M F V)

include A in
/-- A manifold with a finite bundle atlas is compact. -/
theorem compactSpace : CompactSpace M := by
  refine ⟨?_⟩
  have huniv : (univ : Set M) = ⋃ i, closure (A.dom i) :=
    (eq_univ_of_univ_subset (A.iUnion_dom ▸ iUnion_mono fun i ↦ subset_closure)).symm
  rw [huniv]
  exact isCompact_iUnion fun i ↦ A.isCompact_closure_dom i

/-- The chart domains of a finite bundle atlas of a Hausdorff manifold have a shrinking: for any
family `σ` of charts whose domains cover `M`, open sets `D l` with
`closure (D l) ⊆ A.dom (σ l)` still covering `M`. -/
theorem exists_isOpen_closure_subset_dom [T2Space M] {ι : Type*} (σ : ι → Fin A.n)
    (hσ : ⋃ l, A.dom (σ l) = univ) :
    ∃ D : ι → Set M, (∀ l, IsOpen (D l)) ∧ (∀ l, closure (D l) ⊆ A.dom (σ l)) ∧
      ∀ x, ∃ l, x ∈ D l := by
  have := A.compactSpace
  -- Shrink the finitely many chart domains in the range of `σ`.
  obtain ⟨D, hcov, hDo, hD⟩ := exists_subset_iUnion_closure_subset isClosed_univ
    (fun i : Set.range σ ↦ A.isOpen_dom i) (fun _ _ ↦ toFinite _)
    (fun x _ ↦ by
      obtain ⟨l, hl⟩ := mem_iUnion.1 (hσ ▸ mem_univ x)
      exact mem_iUnion.2 ⟨⟨σ l, l, rfl⟩, hl⟩)
  refine ⟨fun l ↦ D (Set.rangeFactorization σ l), fun l ↦ hDo _,
    fun l ↦ by simpa only [Set.subtypeVal_rangeFactorization] using hD (Set.rangeFactorization σ l),
    fun x ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov (mem_univ x))
  obtain ⟨l, rfl⟩ := Set.rangeFactorization_surjective i
  exact ⟨l, hi⟩

/-- The manifold chart of the `i`th bundle chart. -/
abbrev chart (i : Fin A.n) : OpenPartialHomeomorph M E :=
  chartAt E (A.center i)

/-- The bundle trivialization of the `i`th bundle chart. -/
abbrev triv (i : Fin A.n) : Trivialization F (π F V) :=
  trivializationAt F V (A.center i)

theorem dom_subset_chart_source (i : Fin A.n) : A.dom i ⊆ (A.chart i).source :=
  subset_closure.trans (A.closure_dom_subset_source i)

theorem dom_subset_baseSet (i : Fin A.n) : A.dom i ⊆ (A.triv i).baseSet :=
  subset_closure.trans (A.closure_dom_subset_baseSet i)

theorem exists_mem_dom (x : M) : ∃ i, x ∈ A.dom i :=
  mem_iUnion.1 (A.iUnion_dom ▸ mem_univ x)

include A in
/-- A finite bundle atlas with Hausdorff model space makes the manifold Hausdorff. -/
theorem t2Space [T2Space E] : T2Space M := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy ↦ ?_
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  by_cases hy : y ∈ closure (A.dom i)
  · let e := A.chart i
    have hxs := A.dom_subset_chart_source i hx
    have hys := A.closure_dom_subset_source i hy
    exact (e.continuousAt hxs).tendsto.disjoint
      (disjoint_nhds_nhds.2 ((e.injOn.ne_iff hxs hys).2 hxy)) (e.continuousAt hys).tendsto
  · exact Filter.disjoint_of_disjoint_of_mem (disjoint_compl_right.mono_left subset_closure)
      ((A.isOpen_dom i).mem_nhds hx) (isClosed_closure.isOpen_compl.mem_nhds hy)

/-- The open set `chart i '' dom i` of the model space on which sections are read in chart `i`. -/
def image (i : Fin A.n) : Opens E :=
  ⟨A.chart i '' A.dom i, (A.chart i).isOpen_image_of_subset_source (A.isOpen_dom i)
    (A.dom_subset_chart_source i)⟩

theorem mem_image {i : Fin A.n} {y : E} : y ∈ A.image i ↔ y ∈ A.chart i '' A.dom i :=
  Iff.rfl

/-- The overlap of the domains of charts `i` and `i'`, in the coordinates of chart `i'`. -/
def overlap (i i' : Fin A.n) : Set E :=
  A.chart i' '' (A.dom i ∩ A.dom i')

theorem mem_overlap {i i' : Fin A.n} {y : E} :
    y ∈ A.overlap i i' ↔ y ∈ A.chart i' '' (A.dom i ∩ A.dom i') :=
  Iff.rfl

theorem chart_mem_overlap {i i' : Fin A.n} {x : M} (hx : x ∈ A.dom i) (hx' : x ∈ A.dom i') :
    A.chart i' x ∈ A.overlap i i' :=
  ⟨x, ⟨hx, hx'⟩, rfl⟩

theorem isOpen_overlap (i i' : Fin A.n) : IsOpen (A.overlap i i') :=
  (A.chart i').isOpen_image_of_subset_source ((A.isOpen_dom i).inter (A.isOpen_dom i'))
    (inter_subset_right.trans (A.dom_subset_chart_source i'))

theorem overlap_subset_image (i i' : Fin A.n) : A.overlap i i' ⊆ A.image i' :=
  image_mono inter_subset_right

/-- The chart transition from chart `i'` to chart `i`. -/
def transition (i i' : Fin A.n) (y : E) : E :=
  A.chart i ((A.chart i').symm y)

/-- The chart transition from chart `i'` to chart `i` is the inverse of chart `i'` followed by
chart `i`. -/
theorem transition_eq_symm_trans (i i' : Fin A.n) :
    A.transition i i' = (A.chart i').symm ≫ₕ A.chart i :=
  (OpenPartialHomeomorph.coe_trans _ _).symm

theorem transition_chart {i i' : Fin A.n} {x : M} (hx : x ∈ A.dom i') :
    A.transition i i' (A.chart i' x) = A.chart i x := by
  rw [transition, (A.chart i').left_inv (A.dom_subset_chart_source i' hx)]

theorem transition_mem_overlap {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i') :
    A.transition i i' y ∈ A.overlap i' i := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [transition_chart A hx.2]
  exact ⟨x, ⟨hx.2, hx.1⟩, rfl⟩

theorem transition_transition {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i') :
    A.transition i' i (A.transition i i' y) = y := by
  obtain ⟨x, hx, rfl⟩ := hy
  rw [transition_chart A hx.2, transition_chart A hx.1]

/-- The inverse of chart `i'` carries the overlap of charts `i` and `i'` into both chart domains. -/
theorem symm_mem_dom_of_mem_overlap {i i' : Fin A.n} {y : E} (hy : y ∈ A.overlap i i') :
    (A.chart i').symm y ∈ A.dom i ∩ A.dom i' := by
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [(A.chart i').left_inv (A.dom_subset_chart_source i' hx.2)]

/-- The inverse of chart `i'` carries the overlap of charts `i` and `i'` into the base sets of the
trivializations of both charts. -/
theorem symm_mem_baseSet_inter_of_mem_overlap {i i' : Fin A.n} {y : E}
    (hy : y ∈ A.overlap i i') :
    (A.chart i').symm y ∈ (A.triv i).baseSet ∩ (A.triv i').baseSet :=
  ⟨A.dom_subset_baseSet i (A.symm_mem_dom_of_mem_overlap hy).1,
    A.dom_subset_baseSet i' (A.symm_mem_dom_of_mem_overlap hy).2⟩

/-- A section read in chart `i`: its coordinates in the trivialization of chart `i`, as a function
on the model space of `M`. -/
def coord (i : Fin A.n) (s : ∀ x, V x) (y : E) : F :=
  (A.triv i ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩).2

theorem coord_def (i : Fin A.n) (s : ∀ x, V x) (y : E) :
    A.coord i s y = (A.triv i ⟨(A.chart i).symm y, s ((A.chart i).symm y)⟩).2 :=
  (rfl)

/-- The reading of a section in the preferred charts at the centre of chart `i` is its reading in
chart `i`. -/
theorem preferredChartReading_center (i : Fin A.n) (s : ∀ x, V x) :
    preferredChartReading E F s (A.center i) = A.coord i s :=
  (rfl)

theorem coord_chart {i : Fin A.n} (s : ∀ x, V x) {x : M} (hx : x ∈ A.dom i) :
    A.coord i s (A.chart i x) = (A.triv i ⟨x, s x⟩).2 := by
  rw [coord, (A.chart i).left_inv (A.dom_subset_chart_source i hx)]

/-- Two sections agree at a point of the domain of chart `i` if their chart expressions in chart
`i` agree at the image of the point. -/
theorem eq_of_coord_chart_eq {i : Fin A.n} {s t : ∀ x, V x} {x : M} (hx : x ∈ A.dom i)
    (h : A.coord i s (A.chart i x) = A.coord i t (A.chart i x)) : s x = t x := by
  rw [A.coord_chart s hx, A.coord_chart t hx] at h
  have hb : x ∈ (A.triv i).baseSet := A.dom_subset_baseSet i hx
  have himage : A.triv i ⟨x, s x⟩ = A.triv i ⟨x, t x⟩ := by
    rw [← (A.triv i).mk_proj_snd' (x := ⟨x, s x⟩) hb,
      ← (A.triv i).mk_proj_snd' (x := ⟨x, t x⟩) hb, h]
  exact TotalSpace.mk_inj.1 ((A.triv i).injOn ((A.triv i).mem_source.2 hb)
    ((A.triv i).mem_source.2 hb) himage)

/-- **Sections are determined by their chart expressions.** Two sections whose chart expressions
agree on the image of every chart are equal. -/
theorem eq_of_forall_eqOn_coord {s t : ∀ x, V x}
    (h : ∀ i, EqOn (A.coord i s) (A.coord i t) (A.image i)) : s = t :=
  funext fun x ↦ by
    obtain ⟨i, hx⟩ := A.exists_mem_dom x
    exact A.eq_of_coord_chart_eq hx (h i (A.mem_image.2 ⟨x, hx, rfl⟩))

theorem symm_mem_dom {i : Fin A.n} {y : E} (hy : y ∈ A.image i) : (A.chart i).symm y ∈ A.dom i := by
  obtain ⟨x, hx, rfl⟩ := hy
  rwa [(A.chart i).left_inv (A.dom_subset_chart_source i hx)]

/-- On the chart image `A.image i`, two sections have the same reading in chart `i` exactly when
they agree at the corresponding point of `M`: the trivialization is injective on its source. -/
theorem coord_eq_coord_iff {i : Fin A.n} {s t : ∀ x, V x} {y : E} (hy : y ∈ A.image i) :
    A.coord i s y = A.coord i t y ↔ s ((A.chart i).symm y) = t ((A.chart i).symm y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [coord_def, coord_def, h]⟩
  obtain ⟨x, hx, rfl⟩ := hy
  rw [(A.chart i).left_inv (A.dom_subset_chart_source i hx)]
  exact A.eq_of_coord_chart_eq hx h

/-- The section reading as the constant `v` in the trivialization of chart `i` reads as `v` on the
image of chart `i`. -/
theorem coord_triv_symm [∀ x, Zero (V x)] {i : Fin A.n} (v : F) {z : E} (hz : z ∈ A.image i) :
    A.coord i (fun x ↦ (A.triv i).symm x v) z = v := by
  rw [coord_def, (A.triv i).apply_mk_symm (A.dom_subset_baseSet i (A.symm_mem_dom hz))]

/-- The inverse of chart `i` is continuous on the chart image `A.image i`. -/
theorem continuousOn_chart_symm (i : Fin A.n) : ContinuousOn (A.chart i).symm (A.image i) :=
  (A.chart i).continuousOn_symm.mono fun y hy ↦ by
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    exact (A.chart i).map_source (A.dom_subset_chart_source i hx)

/-- Chart transitions are continuous on the overlaps. -/
theorem continuousOn_transition (i i' : Fin A.n) :
    ContinuousOn (A.transition i i') (A.overlap i i') :=
  (A.chart i).continuousOn.comp ((A.continuousOn_chart_symm i').mono
    (A.overlap_subset_image i i')) fun _ hy ↦
      A.dom_subset_chart_source i (A.symm_mem_dom_of_mem_overlap hy).1

/-- The image under chart `i` of the closure of its domain is a compact set. -/
theorem isCompact_chart_image_closure_dom (i : Fin A.n) :
    IsCompact (A.chart i '' closure (A.dom i)) :=
  (A.isCompact_closure_dom i).image_of_continuousOn
    ((A.chart i).continuousOn.mono (A.closure_dom_subset_source i))

/-- The image under chart `i` of a closed subset of its domain is a compact set. -/
theorem isCompact_chart_image_of_isClosed {i : Fin A.n} {L : Set M} (hL : IsClosed L)
    (hLi : L ⊆ A.dom i) : IsCompact (A.chart i '' L) :=
  ((A.isCompact_closure_dom i).of_isClosed_subset hL
    (hLi.trans subset_closure)).image_of_continuousOn
      ((A.chart i).continuousOn.mono (hLi.trans (A.dom_subset_chart_source i)))

/-- The points of the closure of the domain of chart `i` that chart `i` reads in a closed set `K`
form a closed set. -/
theorem isClosed_closure_dom_inter_preimage (i : Fin A.n) {K : Set E} (hK : IsClosed K) :
    IsClosed (closure (A.dom i) ∩ A.chart i ⁻¹' K) :=
  ((A.chart i).continuousOn.mono (A.closure_dom_subset_source i)).preimage_isClosed_of_isClosed
    isClosed_closure hK

/-- For `K` inside the image of chart `i`, the points of the closure of the domain read in `K` lie
in the domain itself, since the chart is injective on its source. -/
theorem closure_dom_inter_preimage_subset_dom {i : Fin A.n} {K : Set E}
    (hKi : K ⊆ A.image i) : closure (A.dom i) ∩ A.chart i ⁻¹' K ⊆ A.dom i := by
  rintro x ⟨hx, hxK⟩
  obtain ⟨x', hx', hxx'⟩ := A.mem_image.1 (hKi hxK)
  rwa [← (A.chart i).injOn (A.dom_subset_chart_source i hx') (A.closure_dom_subset_source i hx)
    hxx']

/-- The inverse chart takes the points of `K ⊆ A.image i` to points of the closure of the domain
read in `K`. -/
theorem symm_mem_closure_dom_inter_preimage {i : Fin A.n} {K : Set E}
    (hKi : K ⊆ A.image i) {y : E} (hy : y ∈ K) :
    (A.chart i).symm y ∈ closure (A.dom i) ∩ A.chart i ⁻¹' K := by
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 (hKi hy)
  rw [mem_inter_iff, mem_preimage, (A.chart i).left_inv (A.dom_subset_chart_source i hx)]
  exact ⟨subset_closure hx, hy⟩

/-- The image of chart `i` lies in the image of the closure of the chart domain. -/
theorem image_subset_chart_image_closure_dom (i : Fin A.n) :
    (A.image i : Set E) ⊆ A.chart i '' closure (A.dom i) := fun _ hy ↦
  image_mono subset_closure (A.mem_image.1 hy)

/-- The image under chart `i` of the closure of its domain consists of points of the chart target
whose preimage lies in the base set of the bundle chart. -/
theorem chart_image_closure_dom_subset (i : Fin A.n) :
    A.chart i '' closure (A.dom i) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet := by
  rintro _ ⟨x, hx, rfl⟩
  have hs := A.closure_dom_subset_source i hx
  refine ⟨(A.chart i).map_source hs, ?_⟩
  rw [mem_preimage, (A.chart i).left_inv hs]
  exact A.closure_dom_subset_baseSet i hx

/-- The image of chart `i` consists of points of the chart target whose preimage lies in the base
set of the bundle chart. -/
theorem image_subset_target_inter_preimage_baseSet (i : Fin A.n) :
    (A.image i : Set E) ⊆ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet :=
  (A.image_subset_chart_image_closure_dom i).trans (A.chart_image_closure_dom_subset i)

/-- The chart expression in chart `i` of a continuous section is continuous on the part of the
target of chart `i` over which the bundle is trivialized. -/
theorem continuousOn_coord_target_inter_preimage_baseSet {s : ∀ x, V x}
    (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x)) (i : Fin A.n) :
    ContinuousOn (A.coord i s) ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
  (continuous_snd.comp_continuousOn ((A.triv i).continuousOn.comp
    (hs.comp_continuousOn ((A.chart i).continuousOn_symm.mono inter_subset_left))
      fun _ hy ↦ (A.triv i).mem_source.2 hy.2)).congr fun y _ ↦ A.coord_def i s y

/-- The chart expression in chart `i` of a continuous section is continuous on `A.image i`. -/
theorem continuousOn_coord {s : ∀ x, V x} (hs : Continuous fun x ↦ TotalSpace.mk' F x (s x))
    (i : Fin A.n) : ContinuousOn (A.coord i s) (A.image i) :=
  (A.continuousOn_coord_target_inter_preimage_baseSet hs i).mono
    (A.image_subset_target_inter_preimage_baseSet i)

/-- Every point of the domain of chart `i` is read in chart `i` inside the chart image. -/
theorem dom_subset_dom_inter_preimage_image (i : Fin A.n) :
    A.dom i ⊆ A.dom i ∩ A.chart i ⁻¹' A.image i :=
  fun x hx ↦ ⟨hx, A.mem_image.2 ⟨x, hx, rfl⟩⟩

/-- The points of the domain of chart `i` read in chart `i` inside an open set form an open set. -/
theorem isOpen_dom_inter_preimage (i : Fin A.n) {W : Set E} (hW : IsOpen W) :
    IsOpen (A.dom i ∩ A.chart i ⁻¹' W) :=
  ((A.chart i).continuousOn.mono (A.dom_subset_chart_source i)).isOpen_inter_preimage
    (A.isOpen_dom i) hW

/-- The closure of the image of chart `i` lies in the image of the closure of the chart domain. -/
theorem closure_image_subset_chart_image_closure_dom [T2Space E] (i : Fin A.n) :
    closure (A.image i : Set E) ⊆ A.chart i '' closure (A.dom i) :=
  closure_minimal (A.image_subset_chart_image_closure_dom i)
    (A.isCompact_chart_image_closure_dom i).isClosed

/-- The closure of the image of chart `i` consists of points of the chart target whose preimage
lies in the base set of the bundle chart. -/
theorem closure_image_subset_target_inter_preimage_baseSet [T2Space E] (i : Fin A.n) :
    closure (A.image i : Set E) ⊆
      (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet :=
  (A.closure_image_subset_chart_image_closure_dom i).trans (A.chart_image_closure_dom_subset i)

/-- The image of chart `i` has compact closure. -/
theorem isCompact_closure_image [T2Space E] (i : Fin A.n) :
    IsCompact (closure (A.image i : Set E)) :=
  (A.isCompact_chart_image_closure_dom i).closure_of_subset
    (A.image_subset_chart_image_closure_dom i)

/-- The closure of a chart image is a compact space. -/
instance compactSpace_closure_image [T2Space E] (i : Fin A.n) :
    CompactSpace (closure (A.image i : Set E)) :=
  isCompact_iff_compactSpace.1 (A.isCompact_closure_image i)

/-- The closure of the image of chart `i` lies in the chart target. -/
theorem closure_image_subset_target [T2Space E] (i : Fin A.n) :
    closure (A.image i : Set E) ⊆ (A.chart i).target :=
  (A.closure_image_subset_target_inter_preimage_baseSet i).trans inter_subset_left

/-- The charts of a finite bundle atlas of `V` as a finite bundle atlas of a second fibre bundle
`V'`, when the closures of the chart domains lie in the base sets of the preferred trivializations
of `V'`: the number of charts, the centres and the chart domains are unchanged. -/
@[expose, simps n center dom]
def ofBaseSet (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) :
    FiniteBundleAtlas E M F' V' where
  n := A.n
  center := A.center
  dom := A.dom
  isOpen_dom := A.isOpen_dom
  isCompact_closure_dom := A.isCompact_closure_dom
  closure_dom_subset_source := A.closure_dom_subset_source
  closure_dom_subset_baseSet := h
  iUnion_dom := A.iUnion_dom

section OfBaseSet

variable {A} {h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet}

@[simp]
theorem chart_ofBaseSet (i : Fin A.n) : (A.ofBaseSet h).chart i = A.chart i :=
  rfl

@[simp]
theorem image_ofBaseSet (i : Fin A.n) : (A.ofBaseSet h).image i = A.image i :=
  SetLike.ext fun _ ↦ (mem_image (A := A.ofBaseSet h) (i := i)).trans (mem_image (A := A)).symm

variable (A h) in
/-- The chart images of `A`, as an atlas of another bundle, lie in those of `A`. -/
theorem image_ofBaseSet_subset (i : Fin A.n) :
    ((A.ofBaseSet h).image i : Set E) ⊆ A.image i :=
  SetLike.coe_subset_coe.2 (image_ofBaseSet i).le

variable (A) in
/-- If the closures of the chart domains of `A` lie in the base sets of the preferred
trivializations of `V'`, then chart `i` sends the points of the closure of its image back into the
base set of the preferred trivialization of `V'` at its centre. -/
theorem symm_mem_baseSet_trivializationAt_of_mem_closure_image [T2Space E]
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F' V' (A.center i)).baseSet) {i : Fin A.n}
    {y : E} (hy : y ∈ closure (A.image i : Set E)) :
    (A.chart i).symm y ∈ (trivializationAt F' V' (A.center i)).baseSet := by
  rw [← image_ofBaseSet (h := h) i] at hy
  exact ((A.ofBaseSet h).closure_image_subset_target_inter_preimage_baseSet i hy).2

@[simp]
theorem overlap_ofBaseSet (i i' : Fin A.n) : (A.ofBaseSet h).overlap i i' = A.overlap i i' :=
  Set.ext fun _ ↦ (mem_overlap (A := A.ofBaseSet h) (i := i) (i' := i')).trans
    (mem_overlap (A := A)).symm

@[simp]
theorem transition_ofBaseSet (i i' : Fin A.n) :
    (A.ofBaseSet h).transition i i' = A.transition i i' := by
  funext y
  rfl

/-- The charts of `A` taken as an atlas of the same bundle are `A`. -/
@[simp]
theorem ofBaseSet_self
    (h : ∀ i, closure (A.dom i) ⊆ (trivializationAt F V (A.center i)).baseSet) :
    A.ofBaseSet h = A :=
  (rfl)

/-- The charts of `A.ofBaseSet h`, taken as an atlas of a third bundle `V''`, are the charts of
`A` taken as an atlas of `V''`. -/
@[simp]
theorem ofBaseSet_ofBaseSet {F'' : Type*} [TopologicalSpace F''] {V'' : M → Type*}
    [TopologicalSpace (TotalSpace F'' V'')] [∀ x, TopologicalSpace (V'' x)] [FiberBundle F'' V'']
    (h' : ∀ i, closure ((A.ofBaseSet h).dom i) ⊆
      (trivializationAt F'' V'' ((A.ofBaseSet h).center i)).baseSet) :
    (A.ofBaseSet h).ofBaseSet h' = A.ofBaseSet h' :=
  (rfl)

variable (A) in
/-- The chart domains of a finite bundle atlas lie in the base sets of the trivial bundle with any
fibre, so its charts are also an atlas of that bundle (`TauCeti.FiniteBundleAtlas.ofBaseSet`). -/
theorem closure_dom_subset_baseSet_trivial (G : Type*) [TopologicalSpace G] (i : Fin A.n) :
    closure (A.dom i) ⊆ (trivializationAt G (Bundle.Trivial M G) (A.center i)).baseSet := by
  simp [Bundle.Trivial.fiberBundle_trivializationAt']

end OfBaseSet

/-- The finite bundle atlas with the centers of `A` and larger chart domains `U j`, open with
compact closure inside the source of the chart and the base set of the bundle chart. -/
@[expose, simps n center dom]
def enlarge (U : Fin A.n → Set M) (hU : ∀ j, IsOpen (U j))
    (hAU : ∀ j, A.dom j ⊆ U j) (hUc : ∀ j, IsCompact (closure (U j)))
    (hUs : ∀ j, closure (U j) ⊆ (A.chart j).source ∩ (A.triv j).baseSet) :
    FiniteBundleAtlas E M F V where
  n := A.n
  center := A.center
  dom := U
  isOpen_dom := hU
  isCompact_closure_dom := hUc
  closure_dom_subset_source j := (hUs j).trans inter_subset_left
  closure_dom_subset_baseSet j := (hUs j).trans inter_subset_right
  iUnion_dom := eq_univ_of_forall fun x ↦ by
    obtain ⟨j, hj⟩ := A.exists_mem_dom x
    exact mem_iUnion.2 ⟨j, hAU j hj⟩

section Enlarge

variable {A} {U : Fin A.n → Set M} {hU : ∀ j, IsOpen (U j)} {hAU : ∀ j, A.dom j ⊆ U j}
  {hUc : ∀ j, IsCompact (closure (U j))}
  {hUs : ∀ j, closure (U j) ⊆ (A.chart j).source ∩ (A.triv j).baseSet}

/-- The charts of `A.enlarge U hU hAU hUc hUs` are those of `A`. -/
@[simp]
theorem chart_enlarge (j : Fin A.n) : (A.enlarge U hU hAU hUc hUs).chart j = A.chart j :=
  (rfl)

/-- The bundle charts of `A.enlarge U hU hAU hUc hUs` are those of `A`. -/
@[simp]
theorem triv_enlarge (j : Fin A.n) : (A.enlarge U hU hAU hUc hUs).triv j = A.triv j :=
  (rfl)

/-- Sections are read in the charts of `A.enlarge U hU hAU hUc hUs` as in those of `A`. -/
@[simp]
theorem coord_enlarge (j : Fin A.n) : (A.enlarge U hU hAU hUc hUs).coord j = A.coord j :=
  (rfl)

/-- The chart images of `A` lie in those of `A.enlarge U hU hAU hUc hUs`. -/
theorem image_le_image_enlarge (j : Fin A.n) : A.image j ≤ (A.enlarge U hU hAU hUc hUs).image j :=
  fun _ ⟨x, hx, hxy⟩ ↦ ⟨x, hAU j hx, hxy⟩

end Enlarge

/-- **Larger chart domains.** On a Hausdorff base there are
open sets `U j` containing the closures of the chart domains of `A`, with compact closure inside
the source of the chart and the base set of the bundle chart. -/
theorem exists_open_between_closure_dom_and_isCompact_closure [T2Space M] :
    ∃ U : Fin A.n → Set M, (∀ j, IsOpen (U j)) ∧ (∀ j, closure (A.dom j) ⊆ U j) ∧
      (∀ j, IsCompact (closure (U j))) ∧
        ∀ j, closure (U j) ⊆ (A.chart j).source ∩ (A.triv j).baseSet := by
  have := A.compactSpace
  choose U hU hAU hUs hUc using fun j ↦ exists_open_between_and_isCompact_closure
    (A.isCompact_closure_dom j) ((A.chart j).open_source.inter (A.triv j).open_baseSet)
    (subset_inter (A.closure_dom_subset_source j) (A.closure_dom_subset_baseSet j))
  exact ⟨U, hU, hAU, hUc, hUs⟩

/-- The union of two finite bundle atlases of the same bundle: the charts of `A` followed by those
of `B`. Charts of the two atlases are thereby charts of a single atlas, so that chart data can be
compared between them. It is reducible, so that the charts `Fin.castAdd B.n i` of `A` and
`Fin.natAdd A.n j` of `B` are charts of the union for every transparency. -/
@[expose, reducible, simps n center dom]
def append (B : FiniteBundleAtlas E M F V) : FiniteBundleAtlas E M F V where
  n := A.n + B.n
  center := Fin.append A.center B.center
  dom := Fin.append A.dom B.dom
  isOpen_dom i := by
    induction i using Fin.addCases <;> simp [A.isOpen_dom, B.isOpen_dom]
  isCompact_closure_dom i := by
    induction i using Fin.addCases <;> simp [A.isCompact_closure_dom, B.isCompact_closure_dom]
  closure_dom_subset_source i := by
    induction i using Fin.addCases <;>
      simp [A.closure_dom_subset_source, B.closure_dom_subset_source]
  closure_dom_subset_baseSet i := by
    induction i using Fin.addCases <;>
      simp [A.closure_dom_subset_baseSet, B.closure_dom_subset_baseSet]
  iUnion_dom := eq_univ_of_forall fun x ↦ by
    obtain ⟨i, hi⟩ := A.exists_mem_dom x
    exact mem_iUnion.2 ⟨Fin.castAdd B.n i, by simpa using hi⟩

section Append

variable (B : FiniteBundleAtlas E M F V)

@[simp]
theorem chart_append_castAdd (i : Fin A.n) :
    (A.append B).chart (Fin.castAdd B.n i) = A.chart i := by
  simp [chart]

@[simp]
theorem chart_append_natAdd (j : Fin B.n) :
    (A.append B).chart (Fin.natAdd A.n j) = B.chart j := by
  simp [chart]

@[simp]
theorem triv_append_castAdd (i : Fin A.n) :
    (A.append B).triv (Fin.castAdd B.n i) = A.triv i := by
  simp [triv]

@[simp]
theorem triv_append_natAdd (j : Fin B.n) :
    (A.append B).triv (Fin.natAdd A.n j) = B.triv j := by
  simp [triv]

@[simp]
theorem image_append_castAdd (i : Fin A.n) :
    (A.append B).image (Fin.castAdd B.n i) = A.image i :=
  SetLike.ext fun _ ↦ by simp [mem_image]

@[simp]
theorem image_append_natAdd (j : Fin B.n) :
    (A.append B).image (Fin.natAdd A.n j) = B.image j :=
  SetLike.ext fun _ ↦ by simp [mem_image]

@[simp]
theorem coord_append_castAdd (i : Fin A.n) :
    (A.append B).coord (Fin.castAdd B.n i) = A.coord i := by
  funext s y
  rw [coord_def, coord_def, chart_append_castAdd, triv_append_castAdd]

@[simp]
theorem coord_append_natAdd (j : Fin B.n) :
    (A.append B).coord (Fin.natAdd A.n j) = B.coord j := by
  funext s y
  rw [coord_def, coord_def, chart_append_natAdd, triv_append_natAdd]

end Append

open Classical in
/-- The atlas with the charts of `A` in which a closed set `L` inside the domain of chart `i` is
removed from the domains of all other charts: chart `i` keeps its domain, and chart `j ≠ i` has
domain `A.dom j \ L`. A section vanishing off `L` is then zero in every chart other than `i`. -/
@[expose, simps n center dom]
def focus (i : Fin A.n) {L : Set M} (hL : IsClosed L) (hLi : L ⊆ A.dom i) :
    FiniteBundleAtlas E M F V where
  n := A.n
  center := A.center
  dom j := if j = i then A.dom i else A.dom j \ L
  isOpen_dom j := by
    split_ifs
    exacts [A.isOpen_dom i, (A.isOpen_dom j).sdiff hL]
  isCompact_closure_dom j := by
    split_ifs with h
    · exact A.isCompact_closure_dom i
    · exact (A.isCompact_closure_dom j).of_isClosed_subset isClosed_closure
        (closure_mono sdiff_subset)
  closure_dom_subset_source j := by
    split_ifs with h
    · exact h ▸ A.closure_dom_subset_source j
    · exact (closure_mono sdiff_subset).trans (A.closure_dom_subset_source j)
  closure_dom_subset_baseSet j := by
    split_ifs with h
    · exact h ▸ A.closure_dom_subset_baseSet j
    · exact (closure_mono sdiff_subset).trans (A.closure_dom_subset_baseSet j)
  iUnion_dom := eq_univ_of_forall fun x ↦ by
    by_cases hx : x ∈ L
    · exact mem_iUnion.2 ⟨i, by simpa using hLi hx⟩
    obtain ⟨j, hj⟩ := A.exists_mem_dom x
    refine mem_iUnion.2 ⟨j, ?_⟩
    split_ifs with h
    · exact h ▸ hj
    · exact ⟨hj, hx⟩

section Focus

variable {i : Fin A.n} {L : Set M} (hL : IsClosed L) (hLi : L ⊆ A.dom i)

@[simp]
theorem chart_focus (j : Fin A.n) : (A.focus i hL hLi).chart j = A.chart j :=
  (rfl)

@[simp]
theorem triv_focus (j : Fin A.n) : (A.focus i hL hLi).triv j = A.triv j :=
  (rfl)

/-- The readings of a section in the charts of `A.focus i hL hLi` are its readings in `A`. -/
@[simp]
theorem coord_focus (j : Fin A.n) : (A.focus i hL hLi).coord j = A.coord j :=
  (rfl)

/-- Chart `i` of `A.focus i hL hLi` keeps its domain. -/
theorem focus_dom_self : (A.focus i hL hLi).dom i = A.dom i := by
  simp

/-- A chart of `A.focus i hL hLi` other than `i` has the domain of `A` minus `L`. -/
theorem focus_dom_of_ne {j : Fin A.n} (hj : j ≠ i) : (A.focus i hL hLi).dom j = A.dom j \ L := by
  simp [hj]

/-- The chart domains of `A.focus i hL hLi` lie in those of `A`. -/
theorem focus_dom_subset (j : Fin A.n) : (A.focus i hL hLi).dom j ⊆ A.dom j := by
  by_cases hj : j = i
  · subst hj
    rw [focus_dom_self]
  · rw [A.focus_dom_of_ne hL hLi hj]
    exact sdiff_subset

/-- The chart domains of `A.focus i hL hLi` other than that of chart `i` do not meet `L`. -/
theorem focus_dom_inter {j : Fin A.n} (hj : j ≠ i) : (A.focus i hL hLi).dom j ∩ L = ∅ := by
  rw [A.focus_dom_of_ne hL hLi hj, sdiff_inter_self]

end Focus

end FiniteBundleAtlas

end Atlas

section Coordinates

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [TopologicalSpace F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

namespace FiniteBundleAtlas

omit [NormedSpace ℝ E] in
/-- **Atlases with round chart images.** A compact Hausdorff manifold modelled on a proper normed
space, such as a finite-dimensional one, has a finite bundle atlas whose chart images
`chart i '' dom i` are open balls around the images of the centres, so in particular convex. -/
theorem exists_image_eq_ball [ProperSpace E] [CompactSpace M] [T2Space M] :
    ∃ A : FiniteBundleAtlas E M F V,
      ∀ i, ∃ r, (A.image i : Set E) = Metric.ball (A.chart i (A.center i)) r := by
  -- Around the image of each point, a closed ball inside the chart target whose preimage lies in
  -- the base set of the preferred trivialization.
  have hW (x : M) : ∃ r > 0, Metric.closedBall (chartAt E x x) r ⊆
      (chartAt E x).target ∩ (chartAt E x).symm ⁻¹' (trivializationAt F V x).baseSet := by
    refine Metric.nhds_basis_closedBall.mem_iff.1 <| IsOpen.mem_nhds
      ((chartAt E x).isOpen_inter_preimage_symm (trivializationAt F V x).open_baseSet)
      ⟨mem_chart_target E x, ?_⟩
    rw [mem_preimage, (chartAt E x).left_inv (mem_chart_source E x)]
    exact mem_baseSet_trivializationAt F V x
  choose r hr hrW using hW
  let D (x : M) : Set M :=
    (chartAt E x).source ∩ chartAt E x ⁻¹' Metric.ball (chartAt E x x) (r x)
  have hDo (x : M) : IsOpen (D x) := (chartAt E x).isOpen_inter_preimage Metric.isOpen_ball
  have hxD (x : M) : x ∈ D x := ⟨mem_chart_source E x, Metric.mem_ball_self (hr x)⟩
  have hK (x : M) : IsCompact ((chartAt E x).symm '' Metric.closedBall (chartAt E x x) (r x)) :=
    (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt E x).continuousOn_symm.mono fun _ hy ↦ (hrW x hy).1)
  have hcl (x : M) :
      closure (D x) ⊆ (chartAt E x).symm '' Metric.closedBall (chartAt E x x) (r x) :=
    (hK x).isClosed.closure_subset_iff.2 fun y hy ↦
      ⟨chartAt E x y, Metric.ball_subset_closedBall hy.2, (chartAt E x).left_inv hy.1⟩
  have hs (x : M) : closure (D x) ⊆ (chartAt E x).source := by
    refine (hcl x).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (chartAt E x).map_target (hrW _ hy).1
  have hb (x : M) : closure (D x) ⊆ (trivializationAt F V x).baseSet := by
    refine (hcl x).trans ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (hrW _ hy).2
  obtain ⟨A, hA⟩ := exists_dom_eq D hDo hxD
    (fun x ↦ (hK x).of_isClosed_subset isClosed_closure (hcl x)) hs hb
  refine ⟨A, fun i ↦ ⟨r (A.center i), ?_⟩⟩
  ext y
  rw [SetLike.mem_coe, mem_image, hA i]
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨z, hz, rfl⟩
    exact hz.2
  · have hyt := (hrW _ (Metric.ball_subset_closedBall hy)).1
    refine ⟨(A.chart i).symm y, ⟨(A.chart i).map_target hyt, ?_⟩, (A.chart i).right_inv hyt⟩
    rw [mem_preimage, (A.chart i).right_inv hyt]
    exact hy

/-- **Atlases with convex chart images.** A compact Hausdorff manifold modelled on a proper normed
space has a finite bundle atlas whose chart images are convex. Statements about sections which do
not depend on the atlas may therefore be proved for atlases with convex chart images. -/
theorem exists_forall_convex_image [ProperSpace E] [CompactSpace M] [T2Space M] :
    ∃ A : FiniteBundleAtlas E M F V, ∀ i, Convex ℝ (A.image i : Set E) := by
  obtain ⟨A, hA⟩ := exists_image_eq_ball (E := E) (M := M) (F := F) (V := V)
  refine ⟨A, fun i ↦ ?_⟩
  obtain ⟨r, hr⟩ := hA i
  exact hr ▸ convex_ball _ _

variable (A : FiniteBundleAtlas E M F V)

omit [NormedSpace ℝ E] in
/-- The image of chart `i` lies in the target of the extended chart at its centre. -/
theorem image_subset_extChartAt_target {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    (i : Fin A.n) : (A.image i : Set E) ⊆ (extChartAt 𝓘(𝕜, E) (A.center i)).target := by
  rw [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id, modelWithCornersSelf_coe,
    range_id, inter_univ]
  exact fun z hz ↦ (A.image_subset_target_inter_preimage_baseSet i hz).1

omit [NormedSpace ℝ E] in
/-- The overlap of the chart domains lies in the source of the change of extended charts between
the centres, for the model `𝓘(𝕜, E)` over any field `𝕜` over which `E` is a normed space. -/
theorem overlap_subset_extChartAt_symm_trans_source {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    [NormedSpace 𝕜 E] (i i' : Fin A.n) :
    A.overlap i i' ⊆
      ((extChartAt 𝓘(𝕜, E) (A.center i')).symm.trans (extChartAt 𝓘(𝕜, E) (A.center i))).source := by
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ (A.chart i').source := A.dom_subset_chart_source i' hx.2
  simp only [PartialEquiv.trans_source, PartialEquiv.symm_source, mem_inter_iff, mem_preimage,
    extChartAt_target, extChartAt_source, extChartAt_coe_symm, modelWithCornersSelf_coe,
    modelWithCornersSelf_coe_symm, Function.comp_apply, id_eq, range_id, inter_univ,
    preimage_id_eq]
  exact ⟨(A.chart i').map_source hx', by
    rw [(A.chart i').left_inv hx']; exact A.dom_subset_chart_source i hx.1⟩

omit [NormedSpace ℝ E] in
/-- Chart transitions of a `Cⁿ` manifold, for the model `𝓘(𝕜, E)` over any field `𝕜` over which
`E` is a normed space, are `Cⁿ` over `𝕜` on the overlap of the chart domains. -/
theorem contDiffOn_transition {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]
    {n : WithTop ℕ∞} [IsManifold 𝓘(𝕜, E) n M] (i i' : Fin A.n) :
    ContDiffOn 𝕜 n (A.transition i i') (A.overlap i i') :=
  (contDiffOn_ext_coord_change (I := 𝓘(𝕜, E)) (n := n) (A.center i)
    (A.center i')).congr_mono (fun y _ ↦ by simp [transition])
    (A.overlap_subset_extChartAt_symm_trans_source i i')

/-- Chart transitions are differentiable on the overlap of the chart domains. -/
theorem differentiableOn_transition [IsManifold 𝓘(ℝ, E) 1 M] (i i' : Fin A.n) :
    DifferentiableOn ℝ (A.transition i i') (A.overlap i i') :=
  (A.contDiffOn_transition (n := 1) i i').differentiableOn one_ne_zero

/-- A `Cⁿ` function on `M`, read in chart `i`, is `Cⁿ` on the chart target. -/
theorem contDiffOn_comp_chart_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n M] {φ : M → G} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) n φ)
    (i : Fin A.n) :
    ContDiffOn ℝ n (fun y ↦ φ ((A.chart i).symm y)) (A.chart i).target := by
  rw [← contMDiffOn_iff_contDiffOn]
  exact hφ.contMDiffOn.comp (t := univ) contMDiffOn_chart_symm fun _ _ ↦ mem_univ _

/-- A `C¹` function on `M`, read in chart `i`, is bounded and has bounded derivative on the image
of the chart, whose closure is a compact subset of the chart target. -/
theorem exists_bound_comp_chart_symm {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [IsManifold 𝓘(ℝ, E) 1 M] {φ : M → G} (hφ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) 1 φ) (i : Fin A.n) :
    ∃ B L : NNReal, ∀ z ∈ (A.image i : Set E), ‖φ ((A.chart i).symm z)‖ ≤ B ∧
      ‖fderiv ℝ (fun y ↦ φ ((A.chart i).symm y)) z‖ ≤ L := by
  have hφ' := A.contDiffOn_comp_chart_symm hφ i
  have hcl := A.closure_image_subset_target i
  obtain ⟨B, hB⟩ :=
    (A.isCompact_closure_image i).exists_bound_of_continuousOn (hφ'.continuousOn.mono hcl)
  obtain ⟨L, hL⟩ := (A.isCompact_closure_image i).exists_bound_of_continuousOn
    ((hφ'.continuousOn_fderiv_of_isOpen (A.chart i).open_target le_rfl).mono hcl)
  exact ⟨B.toNNReal, L.toNNReal, fun z hz ↦
    ⟨(hB z (subset_closure hz)).trans (Real.le_coe_toNNReal _),
      (hL z (subset_closure hz)).trans (Real.le_coe_toNNReal _)⟩⟩

/-- **Chart cutoffs.** A `Cⁿ` function `ρ` on `M` whose support lies in the domain of chart `i`,
read in chart `i` and extended by zero, is a `Cⁿ` function on `E` vanishing off the chart image of
the support of `ρ`. -/
theorem exists_contDiff_eqOn_comp_chart_symm {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n M] {ρ : M → G}
    (hρ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, G) n ρ) {i : Fin A.n} (hρi : tsupport ρ ⊆ A.dom i) :
    ∃ χ : E → G, ContDiff ℝ n χ ∧ (∀ y ∉ A.chart i '' tsupport ρ, χ y = 0) ∧
      EqOn χ (fun y ↦ ρ ((A.chart i).symm y)) (A.image i) := by
  set K := A.chart i '' tsupport ρ
  have hKt : K ⊆ (A.chart i).target :=
    image_subset_iff.2 fun x hx ↦ (A.chart i).map_source (A.dom_subset_chart_source i (hρi hx))
  have hχK (y : E) (hy : y ∉ K) :
      (A.chart i).target.indicator (fun y ↦ ρ ((A.chart i).symm y)) y = 0 := by
    by_cases hyt : y ∈ (A.chart i).target
    · rw [indicator_of_mem hyt]
      exact image_eq_zero_of_notMem_tsupport fun h ↦ hy ⟨_, h, (A.chart i).right_inv hyt⟩
    · exact indicator_of_notMem hyt _
  refine ⟨_, (A.contDiffOn_comp_chart_symm hρ i).contDiff_indicator_of_isClosed
    (A.chart i).open_target (A.isCompact_chart_image_of_isClosed (isClosed_tsupport ρ) hρi).isClosed
    hKt fun y ⟨hyt, hy⟩ ↦ ⟨_, subset_tsupport ρ hy, (A.chart i).right_inv hyt⟩, hχK,
    fun y hy ↦ indicator_of_mem ((A.image_subset_target_inter_preimage_baseSet i hy).1) _⟩

end FiniteBundleAtlas

end Coordinates

section Complex

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] {F : Type*} [TopologicalSpace F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas ℂ M F V)

/-- **The chart transitions of a Riemann surface are holomorphic** on the overlap of the chart
domains. -/
theorem hasDerivAt_transition [IsManifold 𝓘(ℂ, ℂ) 1 M] {i i' : Fin A.n} {z : ℂ}
    (hz : z ∈ A.overlap i i') : HasDerivAt (A.transition i i') (deriv (A.transition i i') z) z :=
  (((A.contDiffOn_transition (𝕜 := ℂ) (n := 1) i i').contDiffAt
    ((A.isOpen_overlap i i').mem_nhds hz)).differentiableAt one_ne_zero).hasDerivAt

end FiniteBundleAtlas

end Complex

section ScalarLinear

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas E M F V)

/-- The trivializations of a `𝕜`-vector bundle are `𝕜`-linear: on the image of chart `i`, the
reading of `c • s` is `c` times the reading of `s`, for every scalar `c : 𝕜`. -/
theorem coord_smul (i : Fin A.n) (c : 𝕜) (s : ∀ x, V x) {y : E} (hy : y ∈ A.image i) :
    A.coord i (c • s) y = c • A.coord i s y := by
  have h := A.dom_subset_baseSet i (A.symm_mem_dom hy)
  rw [coord_def, coord_def, ← (A.triv i).continuousLinearMapAt_apply_of_mem (R := 𝕜) h,
    ← (A.triv i).continuousLinearMapAt_apply_of_mem (R := 𝕜) h, Pi.smul_apply, map_smul]

variable (𝕜) in
include 𝕜 in
/-- The reading of the zero section in chart `i` vanishes at the points read from the base set of
bundle chart `i`, in particular on the closure of the image of the chart
(`TauCeti.FiniteBundleAtlas.closure_image_subset_target_inter_preimage_baseSet`). -/
theorem coord_zero (i : Fin A.n) {y : E} (hy : (A.chart i).symm y ∈ (A.triv i).baseSet) :
    A.coord i (0 : ∀ x, V x) y = 0 := by
  rw [coord_def]
  exact congrArg Prod.snd ((A.triv i).zeroSection 𝕜 hy)

/-- The derivative of the reading of the zero section in chart `i` vanishes at the points of the
chart target lying over the base set of bundle chart `i`. -/
theorem fderiv_coord_zero {E : Type u} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [ChartedSpace E M]
    (A : FiniteBundleAtlas E M F V) (i : Fin A.n) {y : E}
    (hy : y ∈ (A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :
    fderiv 𝕜 (A.coord i (0 : ∀ x, V x)) y = 0 := by
  have hO : IsOpen ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
    (A.chart i).isOpen_inter_preimage_symm (A.triv i).open_baseSet
  refine (Filter.EventuallyEq.fderiv_eq (f := fun _ ↦ (0 : F)) ?_).trans (fderiv_const_apply 0)
  filter_upwards [hO.mem_nhds hy] with z hz using A.coord_zero 𝕜 i hz.2

end FiniteBundleAtlas

end ScalarLinear

section Linear

variable {E : Type u} [TopologicalSpace E] {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas E M F V)

theorem coord_add (i : Fin A.n) (s t : ∀ x, V x) {y : E} (hy : y ∈ A.image i) :
    A.coord i (s + t) y = A.coord i s y + A.coord i t y := by
  have h := A.dom_subset_baseSet i (A.symm_mem_dom hy)
  simp only [coord, Pi.add_apply, ← (A.triv i).continuousLinearMapAt_apply_of_mem (R := ℝ) h,
    map_add]

/-- On the image of chart `i`, the reading of `s - t` is the difference of the readings of `s` and
`t`, because the bundle chart is fibrewise linear. -/
theorem coord_sub (i : Fin A.n) (s t : ∀ x, V x) {y : E} (hy : y ∈ A.image i) :
    A.coord i (s - t) y = A.coord i s y - A.coord i t y := by
  have h := A.dom_subset_baseSet i (A.symm_mem_dom hy)
  simp only [coord, Pi.sub_apply, ← (A.triv i).continuousLinearMapAt_apply_of_mem (R := ℝ) h,
    map_sub]

/-- The chart coordinates of `x ↦ φ x • s x` are those of `s` multiplied by `φ` read in the
chart, because the bundle chart is fibrewise linear. -/
theorem coord_fun_smul (i : Fin A.n) (φ : M → ℝ) (s : ∀ x, V x) {y : E} (hy : y ∈ A.image i) :
    A.coord i (fun x ↦ φ x • s x) y = φ ((A.chart i).symm y) • A.coord i s y := by
  have h := A.dom_subset_baseSet i (A.symm_mem_dom hy)
  simp only [coord, ← (A.triv i).continuousLinearMapAt_apply_of_mem (R := ℝ) h, map_smul]

/-- At a point of the base set of bundle chart `i`, a section is recovered from its reading in
chart `i` by the inverse of the trivialization. -/
theorem symmL_coord {i : Fin A.n} {y : E} (hb : (A.chart i).symm y ∈ (A.triv i).baseSet)
    (s : ∀ x, V x) :
    (A.triv i).symmL ℝ ((A.chart i).symm y) (A.coord i s y) = s ((A.chart i).symm y) := by
  rw [coord_def, Trivialization.symmL_apply _ hb, Trivialization.symm_apply_apply_mk _ hb]

/-- At a point of the chart source and the base set of bundle chart `i`, a section is recovered
from its reading at the chart point by the inverse of the trivialization. -/
theorem symmL_coord_chart {i : Fin A.n} {x : M} (hx : x ∈ (A.chart i).source)
    (hb : x ∈ (A.triv i).baseSet) (s : ∀ x, V x) :
    (A.triv i).symmL ℝ x (A.coord i s (A.chart i x)) = s x := by
  have hxy : (A.chart i).symm (A.chart i x) = x := (A.chart i).left_inv hx
  have h := A.symmL_coord (i := i) (hxy.symm ▸ hb) s
  rwa [hxy] at h

/-- At the points read from the base set of bundle chart `i`, the reading of a section is the
trivialization at the point applied to its value. -/
theorem coord_eq_continuousLinearMapAt {i : Fin A.n} {y : E}
    (hb : (A.chart i).symm y ∈ (A.triv i).baseSet) (s : ∀ x, V x) :
    A.coord i s y = (A.triv i).continuousLinearMapAt ℝ ((A.chart i).symm y)
      (s ((A.chart i).symm y)) := by
  rw [coord_def, (A.triv i).continuousLinearMapAt_apply_of_mem (R := ℝ) hb]

/-- The reading of a section in chart `i` at the chart point of `x ∈ A.dom i` is its coordinate in
the trivialization of chart `i`. -/
theorem coord_chart_eq_continuousLinearMapAt {i : Fin A.n} (s : ∀ x, V x) {x : M}
    (hx : x ∈ A.dom i) :
    A.coord i s (A.chart i x) = (A.triv i).continuousLinearMapAt ℝ x (s x) := by
  rw [A.coord_chart s hx, (A.triv i).continuousLinearMapAt_apply_of_mem
    (R := ℝ) (A.dom_subset_baseSet i hx)]

/-- At the points read from the base set of bundle chart `i`, the section given by a constant
vector in the trivialization reads as that vector. -/
theorem coord_symmL {i : Fin A.n} {y : E} (hb : (A.chart i).symm y ∈ (A.triv i).baseSet)
    (v : F) : A.coord i (fun x ↦ (A.triv i).symmL ℝ x v) y = v := by
  rw [coord_def, Trivialization.symmL_apply _ hb, Trivialization.apply_mk_symm _ hb]

/-- At a point over the domain of chart `i` of `A` and the base set of bundle chart `i'` of another
atlas `A'`, the reading of a section in chart `i'` of `A'` is the coordinate change of the bundle
applied to its reading in chart `i` of `A`. -/
theorem coord_eq_coordChangeL_coord (A' : FiniteBundleAtlas E M F V) {i : Fin A.n}
    {i' : Fin A'.n} (s : ∀ x, V x) {y : E} (hj : (A'.chart i').symm y ∈ (A'.triv i').baseSet)
    (hi : (A'.chart i').symm y ∈ A.dom i) :
    A'.coord i' s y = (A.triv i).coordChangeL ℝ (A'.triv i') ((A'.chart i').symm y)
      (A.coord i s (A.chart i ((A'.chart i').symm y))) := by
  rw [A.coord_chart s hi, A'.coord_def]
  exact (Trivialization.coordChangeL_apply_snd ℝ (A.triv i) (A'.triv i') (p := ⟨_, s _⟩)
    (A.dom_subset_baseSet i hi) hj).symm

/-- At a point of the domains of chart `i` of `A` and chart `i'` of another atlas `A'`, the
reading of a section in chart `i'` of `A'` is the coordinate change of the bundle applied to its
reading in chart `i` of `A`. -/
theorem coord_chart_eq_coordChangeL_coord_chart (A' : FiniteBundleAtlas E M F V) {i : Fin A.n}
    {i' : Fin A'.n} (s : ∀ x, V x) {x : M} (hi : x ∈ A.dom i) (hi' : x ∈ A'.dom i') :
    A'.coord i' s (A'.chart i' x) =
      (A.triv i).coordChangeL ℝ (A'.triv i') x (A.coord i s (A.chart i x)) := by
  have hx : (A'.chart i').symm (A'.chart i' x) = x :=
    (A'.chart i').left_inv (A'.dom_subset_chart_source i' hi')
  have h := A.coord_eq_coordChangeL_coord A' s (y := A'.chart i' x)
    (by rw [hx]; exact A'.dom_subset_baseSet i' hi') (by rw [hx]; exact hi)
  rwa [hx] at h

/-- On the overlap of two charts, the coordinates of a section in chart `i'` are the coordinate
change applied to its coordinates in chart `i` at the transition point. -/
theorem coord_eq_coordChange {i i' : Fin A.n} (s : ∀ x, V x) {y : E} (hy : y ∈ A.overlap i i') :
    A.coord i' s y = (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y)
      (A.coord i s (A.transition i i' y)) := by
  refine A.coord_eq_coordChangeL_coord A s
    (A.dom_subset_baseSet i' (A.symm_mem_dom (A.overlap_subset_image i i' hy))) ?_
  obtain ⟨x, hx, rfl⟩ := hy
  rw [(A.chart i').left_inv (A.dom_subset_chart_source i' hx.2)]
  exact hx.1

/-- A function continuous on the image of chart `i`, transported to chart `i'` by the chart
transition and the coordinate change of the bundle, is continuous on the overlap. -/
theorem continuousOn_coordChange_transition {i i' : Fin A.n} {g : E → F}
    (hg : ContinuousOn g (A.image i)) :
    ContinuousOn (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y)
      (g (A.transition i i' y))) (A.overlap i i') :=
  ((continuousOn_coordChange ℝ (A.triv i) (A.triv i')).comp
    ((A.continuousOn_chart_symm i').mono (A.overlap_subset_image i i')) fun _ hy ↦
      A.symm_mem_baseSet_inter_of_mem_overlap hy).clm_apply
    (hg.comp (A.continuousOn_transition i i') fun _ hy ↦
      A.overlap_subset_image i' i (A.transition_mem_overlap hy))

/-- **Gluing chart expressions.** Functions `g i`, continuous on the chart images `A.image i` and
related on every overlap by the coordinate changes of the bundle, are the chart expressions of a
continuous section. -/
theorem exists_continuous_coord_eqOn {g : Fin A.n → E → F}
    (hg : ∀ i, ContinuousOn (g i) (A.image i))
    (hcompat : ∀ i i', EqOn (g i')
      (fun y ↦ (A.triv i).coordChangeL ℝ (A.triv i') ((A.chart i').symm y)
        (g i (A.transition i i' y))) (A.overlap i i')) :
    ∃ t : ∀ x, V x, Continuous (fun x ↦ TotalSpace.mk' F x (t x)) ∧
      ∀ i, EqOn (A.coord i t) (g i) (A.image i) := by
  -- The section read off from the function of a chosen chart at each point.
  let idx : M → Fin A.n := fun x ↦ (A.exists_mem_dom x).choose
  have hidx (x : M) : x ∈ A.dom (idx x) := (A.exists_mem_dom x).choose_spec
  let t : ∀ x, V x := fun x ↦ (A.triv (idx x)).symm x (g (idx x) (A.chart (idx x) x))
  have hcoord (i : Fin A.n) : EqOn (A.coord i t) (g i) (A.image i) := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
    have hov : A.chart i x ∈ A.overlap (idx x) i := A.chart_mem_overlap (hidx x) hx
    rw [hcompat (idx x) i hov, A.coord_chart t hx]
    beta_reduce
    rw [A.transition_chart hx,
      (A.chart i).left_inv (A.dom_subset_chart_source i hx),
      Trivialization.coordChangeL_apply _ _
        ⟨A.dom_subset_baseSet _ (hidx x), A.dom_subset_baseSet i hx⟩]
  refine ⟨t, continuous_iff_continuousAt.2 fun x₀ ↦ ?_, hcoord⟩
  obtain ⟨i, hx₀⟩ := A.exists_mem_dom x₀
  -- On `A.dom i` the section is the inverse of the trivialization of chart `i` applied to the
  -- function of chart `i`.
  have heq : EqOn (fun x ↦ TotalSpace.mk' F x (t x))
      ((fun z : M × F ↦ TotalSpace.mk' F z.1 ((A.triv i).symm z.1 z.2)) ∘
        fun x ↦ (x, g i (A.chart i x))) (A.dom i) := by
    intro x hx
    simp only [Function.comp_apply]
    rw [← hcoord i (A.mem_image.2 ⟨x, hx, rfl⟩), A.coord_chart t hx,
      (A.triv i).symm_apply_apply_mk (A.dom_subset_baseSet i hx)]
  have hcont : ContinuousOn
      ((fun z : M × F ↦ TotalSpace.mk' F z.1 ((A.triv i).symm z.1 z.2)) ∘
        fun x ↦ (x, g i (A.chart i x))) (A.dom i) :=
    (A.triv i).continuousOn_symm.comp (continuousOn_id.prodMk ((hg i).comp
      ((A.chart i).continuousOn.mono (A.dom_subset_chart_source i))
        fun x hx ↦ A.mem_image.2 ⟨x, hx, rfl⟩))
      fun x hx ↦ ⟨A.dom_subset_baseSet i hx, mem_univ _⟩
  exact (hcont.congr heq).continuousAt ((A.isOpen_dom i).mem_nhds hx₀)

/-- The coordinates of a section vanish at the points over which it vanishes. -/
theorem coord_eq_zero {s : ∀ x, V x} {i : Fin A.n} {y : E} (hy : y ∈ A.image i)
    (h : s ((A.chart i).symm y) = 0) : A.coord i s y = 0 := by
  rw [A.coord_def, h]
  simpa only [A.coord_def, Pi.zero_apply] using
    A.coord_zero ℝ i (A.dom_subset_baseSet i (A.symm_mem_dom hy))

/-- On the image of chart `i`, the reading of a section vanishes exactly where the section
vanishes. -/
theorem coord_eq_zero_iff {s : ∀ x, V x} {i : Fin A.n} {y : E} (hy : y ∈ A.image i) :
    A.coord i s y = 0 ↔ s ((A.chart i).symm y) = 0 := by
  refine ⟨fun h ↦ ?_, A.coord_eq_zero hy⟩
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  rw [(A.chart i).left_inv (A.dom_subset_chart_source i hx)]
  exact A.eq_of_coord_chart_eq (t := 0) hx (h.trans (A.coord_eq_zero (s := 0) hy rfl).symm)

open Classical in
/-- The section whose coordinates in chart `i` are `G` on the domain of the chart, and which
vanishes off it. -/
def chartSection (i : Fin A.n) (G : E → F) : ∀ x, V x := fun x ↦
  if x ∈ A.dom i then (A.triv i).symmₗ ℝ x (G (A.chart i x)) else 0

variable {A}

theorem triv_chartSection {i : Fin A.n} (G : E → F) {x : M} (hx : x ∈ A.dom i) :
    (A.triv i ⟨x, A.chartSection i G x⟩).2 = G (A.chart i x) := by
  have hb := A.dom_subset_baseSet i hx
  simp only [chartSection, ite_eq_left hx, Trivialization.symmₗ_apply _ hb,
    Trivialization.apply_mk_symm _ hb]

/-- The coordinates in chart `i` of `A.chartSection i G` are `G` on the chart image. -/
theorem coord_chartSection {i : Fin A.n} (G : E → F) {y : E} (hy : y ∈ A.image i) :
    A.coord i (A.chartSection i G) y = G y := by
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  rw [A.coord_chart _ hx, triv_chartSection G hx]

theorem chartSection_eq_zero {i : Fin A.n} {G : E → F} {x : M}
    (h : x ∈ A.dom i → G (A.chart i x) = 0) : A.chartSection i G x = 0 := by
  by_cases hx : x ∈ A.dom i
  · simp only [chartSection, ite_eq_left hx, h hx, map_zero]
  · simp only [chartSection, ite_eq_right hx]

end FiniteBundleAtlas

end Linear

section Smooth

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {k : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)]

namespace FiniteBundleAtlas

variable (A : FiniteBundleAtlas E M F V)

/-- **The chart coordinates of a `Cᵏ` section are `Cᵏ`** on the open set of points of the chart
target whose preimage lies in the base set of the bundle chart. This is
`TauCeti.contDiffOn_trivialization_comp_chart_symm_of_contMDiff` for the charts and trivializations
of `A`. -/
theorem contDiffOn_coord {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x (s x))
    (i : Fin A.n) :
    ContDiffOn ℝ k (A.coord i s)
      ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (A.triv i).baseSet) :=
  (contDiffOn_trivialization_comp_chart_symm_of_contMDiff hs
    (IsManifold.chart_mem_maximalAtlas _) (A.triv i)).congr fun y _ ↦ A.coord_def i s y

omit [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] in
/-- **The chart coordinates of a section differentiable at a point are differentiable at its chart
point**, for a point of the domain of the chart. -/
theorem differentiableAt_coord [IsManifold 𝓘(ℝ, E) 1 M] [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)]
    {s : ∀ x, V x} {x : M}
    (hs : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) (fun x ↦ TotalSpace.mk' F x (s x)) x)
    {i : Fin A.n} (hx : x ∈ A.dom i) : DifferentiableAt ℝ (A.coord i s) (A.chart i x) := by
  have hsrc := A.dom_subset_chart_source i hx
  rw [(A.triv i).mdifferentiableAt_section_iff 𝓘(ℝ, E) s (A.dom_subset_baseSet i hx),
    ← (A.chart i).left_inv hsrc] at hs
  have hc := mdifferentiableAt_atlas_symm (I := 𝓘(ℝ, E)) (chart_mem_atlas E (A.center i))
    ((A.chart i).map_source hsrc)
  exact mdifferentiableAt_iff_differentiableAt.1 (hs.comp _ hc)

omit [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] in
/-- **The chart coordinates of a differentiable section are differentiable on the chart images.** -/
theorem differentiableOn_coord_image [IsManifold 𝓘(ℝ, E) 1 M]
    [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] {s : ∀ x, V x}
    (hs : MDifferentiable 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) fun x ↦ TotalSpace.mk' F x (s x))
    (i : Fin A.n) : DifferentiableOn ℝ (A.coord i s) (A.image i) := fun y hy ↦ by
  obtain ⟨x, hx, rfl⟩ := A.mem_image.1 hy
  exact (A.differentiableAt_coord (hs x) hx).differentiableWithinAt

omit [IsManifold 𝓘(ℝ, E) k M] [ContMDiffVectorBundle k F V 𝓘(ℝ, E)] in
/-- **Coordinate changes read in a chart are differentiable.** Read in chart `j`, the coordinate
change of `V` between two trivializations of `A` applied to a fixed vector `v` is real
differentiable at every point of the chart target whose preimage lies in both base sets. -/
theorem differentiableAt_coordChangeL_apply [IsManifold 𝓘(ℝ, E) 1 M]
    [ContMDiffVectorBundle 1 F V 𝓘(ℝ, E)] {j a b : Fin A.n} {z : E} (hz : z ∈ (A.chart j).target)
    (hab : (A.chart j).symm z ∈ (A.triv a).baseSet ∩ (A.triv b).baseSet) (v : F) :
    DifferentiableAt ℝ (fun y ↦ (A.triv a).coordChangeL ℝ (A.triv b) ((A.chart j).symm y) v) z := by
  set S := (A.chart j).target ∩ (A.chart j).symm ⁻¹' ((A.triv a).baseSet ∩ (A.triv b).baseSet)
  have hSo : IsOpen S :=
    (A.chart j).isOpen_inter_preimage_symm ((A.triv a).open_baseSet.inter (A.triv b).open_baseSet)
  have hS : S ⊆ (extChartAt 𝓘(ℝ, E) (A.center j)).target := by
    intro y hy
    rw [extChartAt_target, modelWithCornersSelf_coe, range_id, inter_univ,
      modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq]
    exact hy.1
  have hcd := Bundle.Trivialization.contDiffOn_coordChangeL_comp_symm (A.triv a) (A.triv b)
    (I := 𝓘(ℝ, E)) (n := 1) (A.center j) hS (fun y hy ↦ by simpa using hy.2)
  have hd := ((hcd.clm_apply (contDiffOn_const (c := v))).contDiffAt
    (hSo.mem_nhds ⟨hz, hab⟩)).differentiableAt one_ne_zero
  simpa using hd

/-- **The chart coordinates of a `Cᵏ` section are `Cᵏ` on the chart image.** -/
theorem contDiffOn_coord_image {s : ∀ x, V x}
    (hs : ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) k fun x ↦ TotalSpace.mk' F x (s x))
    (i : Fin A.n) : ContDiffOn ℝ k (A.coord i s) (A.image i) :=
  (A.contDiffOn_coord hs i).mono (A.image_subset_target_inter_preimage_baseSet i)

end FiniteBundleAtlas

end Smooth

section SmoothChartSection

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : WithTop ℕ∞} [IsManifold 𝓘(ℝ, E) n M] [ContMDiffVectorBundle n F V 𝓘(ℝ, E)]

namespace FiniteBundleAtlas

variable {A : FiniteBundleAtlas E M F V}

/-- **Cut-off chart sections.** The product of a `Cⁿ` function `ψ` with the section equal in
chart `i` to a function `G` is a `Cⁿ` section, if `G` is `Cⁿ` on an open set `W` and the support of
`ψ` consists of points of the domain of chart `i` read in chart `i` inside `W`, for instance
`W = A.image i` and `ψ` supported in the domain of chart `i`. -/
theorem contMDiff_smul_chartSection {i : Fin A.n} {ψ : M → ℝ}
    (hψ : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ) n ψ) {W : Set E} (hW : IsOpen W)
    (hψi : tsupport ψ ⊆ A.dom i ∩ A.chart i ⁻¹' W) {G : E → F} (hG : ContDiffOn ℝ n G W) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n
      fun x ↦ TotalSpace.mk' F x (ψ x • A.chartSection i G x) :=
  hψ.contMDiffOn.smul_section_of_tsupport (A.isOpen_dom_inter_preimage i hW) hψi <|
    ((A.triv i).contMDiffOn_section_iff (A.isOpen_dom_inter_preimage i hW)
      (inter_subset_left.trans (A.dom_subset_baseSet i))).2 <|
      (hG.contMDiffOn.comp (contMDiffOn_chart.mono
        (inter_subset_left.trans (A.dom_subset_chart_source i))) fun _ hx ↦ hx.2).congr
          fun _ hx ↦ triv_chartSection G hx.1

/-- **A section with `Cⁿ` chart expressions is `Cⁿ`.** If the chart expression `A.coord i s` of a
section `s` is `Cⁿ` on the chart image `A.image i` for every chart `i`, then `s` is a `Cⁿ` section.
This is the converse of `TauCeti.FiniteBundleAtlas.contDiffOn_coord`. -/
theorem contMDiff_of_forall_contDiffOn_coord {s : ∀ x, V x}
    (hs : ∀ i, ContDiffOn ℝ n (A.coord i s) (A.image i)) :
    ContMDiff 𝓘(ℝ, E) (𝓘(ℝ, E).prod 𝓘(ℝ, F)) n fun x ↦ TotalSpace.mk' F x (s x) := by
  intro x
  obtain ⟨i, hx⟩ := A.exists_mem_dom x
  rw [(A.triv i).contMDiffAt_section_iff (A.dom_subset_baseSet i hx)]
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) n (A.chart i) x :=
    contMDiffOn_chart.contMDiffAt
      ((A.chart i).open_source.mem_nhds (A.dom_subset_chart_source i hx))
  have hg : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, F) n (A.coord i s) (A.chart i x) :=
    ((hs i).contDiffAt ((A.image i).isOpen.mem_nhds (A.mem_image.2 ⟨x, hx, rfl⟩))).contMDiffAt
  refine (hg.comp x hc).congr_of_eventuallyEq ?_
  filter_upwards [(A.isOpen_dom i).mem_nhds hx] with y hy
  exact (A.coord_chart s hy).symm

end FiniteBundleAtlas

end SmoothChartSection

end TauCeti
