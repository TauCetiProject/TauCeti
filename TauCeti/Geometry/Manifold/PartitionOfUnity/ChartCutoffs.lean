/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.Algebra.Structures
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import Mathlib.Topology.Sets.Compacts
public import TauCeti.Geometry.Manifold.ContMDiffMap.Prod
import TauCeti.Geometry.Manifold.IsManifold.MaximalAtlas
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# Charts with subordinate cutoffs

To transport a construction from model spaces to a manifold `P` one covers `P` by charts into the
model space `E` and cuts functions off with a partition of unity subordinate to the charts. A
`TauCeti.ChartCutoffs I P n ι` packages this data: charts `cᵢ : P → E`, `C^n` with `C^n` inverses,
and `C^n` cutoffs `ρᵢ` summing to `1` with compact `tsupport ρᵢ` in the source of `cᵢ`, finitely
many of which meet any compact set. The image of `tsupport ρᵢ` under `cᵢ` is a compact subset of the
target (`TauCeti.ChartCutoffs.chartSupport`).

On a Hausdorff `σ`-compact manifold with finite-dimensional model, every family of such charts
indexed by the points of `P`, each containing its point, carries cutoffs
(`TauCeti.ChartCutoffs.exists_chart_eq`); for a boundaryless model, chart cutoffs exist
(`TauCeti.ChartCutoffs.nonempty`), even with the chart at each point inside a prescribed open
neighbourhood of it (`TauCeti.ChartCutoffs.exists_source_subset`), since on any boundaryless
manifold each point has such a chart (`TauCeti.exists_chart_source_subset`). Chart cutoffs on `M`
and on `N` multiply to chart cutoffs on `M × N` with the product charts
(`TauCeti.ChartCutoffs.prod`).

## Main declarations

* `TauCeti.exists_chart_source_subset`: a smooth chart at a point inside a given open
  neighbourhood of it.
* `TauCeti.ChartCutoffs`: charts with subordinate cutoffs.
* `TauCeti.ChartCutoffs.meeting`: the finitely many indices whose cutoffs meet a compact set; the
  corresponding cutoffs sum to `1` on it (`TauCeti.ChartCutoffs.sum_meeting_eq_one`).
* `TauCeti.ChartCutoffs.exists_chart_eq`, `TauCeti.ChartCutoffs.nonempty`,
  `TauCeti.ChartCutoffs.exists_source_subset`: existence.
* `TauCeti.ChartCutoffs.exists_mem_maximalAtlas_source_subset`: chart cutoffs with charts of the
  maximal smooth atlas inside prescribed open neighbourhoods of their points.
* `TauCeti.ChartCutoffs.prod`: product chart cutoffs, with the product targets
  (`TauCeti.ChartCutoffs.prod_chart_target`).
-/

public noncomputable section

open Function Set TopologicalSpace
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {P : Type*} [TopologicalSpace P] [ChartedSpace H P] {n : ℕ∞}

/-- On a manifold without boundary, every open neighbourhood `U` of a point `x` contains the source
of a `C^n` chart into the model space with `C^n` inverse whose source contains `x`. -/
theorem exists_chart_source_subset [BoundarylessManifold I P] {n : ℕ∞ω} [IsManifold I n P]
    {U : Set P} (hU : IsOpen U) {x : P} (hx : x ∈ U) :
    ∃ c : OpenPartialHomeomorph P E, ContMDiffOn I 𝓘(ℝ, E) n c c.source ∧
      ContMDiffOn 𝓘(ℝ, E) I n c.symm c.target ∧ c.source ⊆ U ∧ x ∈ c.source := by
  let e := TauCeti.extChartPartialDiffeomorph I n x
  refine ⟨e.toOpenPartialHomeomorph.restrOpen U hU,
    e.contMDiffOn_toOpenPartialHomeomorph_restrOpen hU,
    PartialDiffeomorph.contMDiffOn_toOpenPartialHomeomorph_restrOpen_symm e hU, ?_, ?_⟩
  · rw [OpenPartialHomeomorph.restrOpen_source]
    exact inter_subset_right
  · rw [OpenPartialHomeomorph.restrOpen_source,
      PartialDiffeomorph.toOpenPartialHomeomorph_source]
    exact ⟨(TauCeti.mem_extChartPartialDiffeomorph_source I n x).2
      (BoundarylessManifold.isInteriorPoint (I := I)), hx⟩

variable (ι : Type*) (I P n) in
/-- **Charts with subordinate cutoffs** on `P`, indexed by `ι`: `C^n` charts into the model space
with `C^n` inverses, and `C^n` cutoffs summing to `1`, each with compact support in the source of
its chart, finitely many of which meet any compact set. -/
structure ChartCutoffs where
  /-- The charts. -/
  chart : ι → OpenPartialHomeomorph P E
  /-- The charts are `C^n` on their sources. -/
  contMDiffOn_chart : ∀ i, ContMDiffOn I 𝓘(ℝ, E) n (chart i) (chart i).source
  /-- The inverses of the charts are `C^n` on their targets. -/
  contMDiffOn_chart_symm : ∀ i, ContMDiffOn 𝓘(ℝ, E) I n (chart i).symm (chart i).target
  /-- The cutoffs. -/
  cutoff : ι → C^n⟮I, P; ℝ⟯
  /-- Each cutoff is supported in the source of its chart. -/
  tsupport_subset : ∀ i, tsupport (cutoff i) ⊆ (chart i).source
  /-- The cutoffs have compact supports. -/
  isCompact_tsupport : ∀ i, IsCompact (tsupport (cutoff i))
  /-- Finitely many cutoffs meet a compact set. -/
  finite : ∀ K : Set P, IsCompact K → {i | (tsupport (cutoff i) ∩ K).Nonempty}.Finite
  /-- The cutoffs sum to `1`. -/
  sum_eq_one : ∀ z, ∑ᶠ i, cutoff i z = 1

namespace ChartCutoffs

variable {ι : Type*}

/-- The image `cᵢ '' tsupport ρᵢ` of the support of a cutoff under its chart, a compact subset of
the chart target. -/
def chartSupport (A : ChartCutoffs I P n ι) (i : ι) : Compacts E :=
  ⟨A.chart i '' tsupport (A.cutoff i), (A.isCompact_tsupport i).image_of_continuousOn
    ((A.chart i).continuousOn.mono (A.tsupport_subset i))⟩

@[simp]
theorem coe_chartSupport (A : ChartCutoffs I P n ι) (i : ι) :
    (A.chartSupport i : Set E) = A.chart i '' tsupport (A.cutoff i) :=
  (rfl)

/-- Each compact set `cᵢ '' tsupport ρᵢ` lies in the target of its chart. -/
theorem chartSupport_subset_target (A : ChartCutoffs I P n ι) (i : ι) :
    (A.chartSupport i : Set E) ⊆ (A.chart i).target := by
  rw [coe_chartSupport]
  exact image_subset_iff.2 fun _ hz ↦ (A.chart i).map_source (A.tsupport_subset i hz)

/-- Each chart maps the support of its cutoff into its compact set. -/
theorem mapsTo_chartSupport (A : ChartCutoffs I P n ι) (i : ι) :
    MapsTo (A.chart i) (tsupport (A.cutoff i)) (A.chartSupport i) := by
  rw [coe_chartSupport]
  exact mapsTo_image _ _

/-- The indices of the cutoffs meeting a compact set. -/
def meeting (A : ChartCutoffs I P n ι) (K : Set P) (hK : IsCompact K) : Finset ι :=
  (A.finite K hK).toFinset

@[simp]
theorem mem_meeting (A : ChartCutoffs I P n ι) {K : Set P} {hK : IsCompact K} {i : ι} :
    i ∈ A.meeting K hK ↔ (tsupport (A.cutoff i) ∩ K).Nonempty := by
  simp [meeting]

/-- A cutoff not meeting a compact set `K` vanishes on `K`. -/
theorem cutoff_eq_zero (A : ChartCutoffs I P n ι) {K : Set P} {hK : IsCompact K} {i : ι}
    (hi : i ∉ A.meeting K hK) {z : P} (hz : z ∈ K) : A.cutoff i z = 0 := by
  by_contra h
  exact hi (A.mem_meeting.2 ⟨z, subset_tsupport _ h, hz⟩)

/-- On a compact set `K` the cutoffs meeting `K` sum to `1`. -/
theorem sum_meeting_eq_one (A : ChartCutoffs I P n ι) {K : Set P} (hK : IsCompact K) {z : P}
    (hz : z ∈ K) : ∑ i ∈ A.meeting K hK, A.cutoff i z = 1 := by
  rw [← A.sum_eq_one z, finsum_eq_sum_of_support_subset]
  intro i hi
  by_contra h
  exact hi (A.cutoff_eq_zero h hz)

/-- A function of pairs of indices which vanishes unless its first index meets the compact set `K`
and its second index meets the compact set `L` has its sum over the pairs of meeting indices. -/
theorem finsum_prod_eq_sum_meeting {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
    [ChartedSpace H' N] {κ : Type*} {α : Type*} [AddCommMonoid α] (A : ChartCutoffs I P n ι)
    (B : ChartCutoffs J N n κ) {K : Set P} (hK : IsCompact K) {L : Set N} (hL : IsCompact L)
    {f : ι → κ → α} (hf₁ : ∀ i j, i ∉ A.meeting K hK → f i j = 0)
    (hf₂ : ∀ i j, j ∉ B.meeting L hL → f i j = 0) :
    ∑ᶠ p : ι × κ, f p.1 p.2 = ∑ i ∈ A.meeting K hK, ∑ j ∈ B.meeting L hL, f i j := by
  rw [finsum_eq_sum_of_support_subset (s := A.meeting K hK ×ˢ B.meeting L hL) _ fun p hp ↦ ?_,
    Finset.sum_product]
  rw [Finset.coe_product, mem_prod, Finset.mem_coe, Finset.mem_coe]
  by_contra h
  rcases not_and_or.1 h with h | h
  exacts [hp (hf₁ _ _ h), hp (hf₂ _ _ h)]

variable [IsManifold I ∞ P] [FiniteDimensional ℝ E] [T2Space P] [SigmaCompactSpace P]

/-- On a Hausdorff `σ`-compact manifold with finite-dimensional model, a family of `C^n` charts
with `C^n` inverses, indexed by the points of `P` and each containing its point, carries cutoffs. -/
theorem exists_chart_eq (c : P → OpenPartialHomeomorph P E)
    (hc : ∀ x, ContMDiffOn I 𝓘(ℝ, E) n (c x) (c x).source)
    (hcs : ∀ x, ContMDiffOn 𝓘(ℝ, E) I n (c x).symm (c x).target) (hxc : ∀ x, x ∈ (c x).source) :
    ∃ A : ChartCutoffs I P n P, A.chart = c := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace H P
  -- Shrink each chart source to an open neighbourhood with compact closure inside it.
  choose W hWo hxW hWs hWc using fun x : P ↦ exists_open_between_and_isCompact_closure
    isCompact_singleton (c x).open_source (singleton_subset_iff.2 (hxc x))
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ W hWo
    fun y _ ↦ mem_iUnion.2 ⟨y, hxW y rfl⟩
  exact ⟨{
    chart := c
    contMDiffOn_chart := hc
    contMDiffOn_chart_symm := hcs
    cutoff := fun x ↦ ⟨ρ x, (ρ x).contMDiff.of_le (WithTop.coe_le_coe.2 le_top)⟩
    tsupport_subset := fun x ↦ (hρ x).trans (subset_closure.trans (hWs x))
    isCompact_tsupport := fun x ↦ (hWc x).of_isClosed_subset (isClosed_tsupport _)
      ((hρ x).trans subset_closure)
    finite := fun K hK ↦ ρ.locallyFinite.closure.finite_nonempty_inter_compact hK
    sum_eq_one := fun z ↦ ρ.sum_eq_one (mem_univ z) }, rfl⟩

/-- On a boundaryless Hausdorff `σ`-compact manifold with finite-dimensional model, for every
family of open neighbourhoods `U x` of the points `x`, there are chart cutoffs whose chart at `x`
has its source in `U x`. For instance the charts can be chosen inside the base sets of
trivializations of a vector bundle. -/
theorem exists_source_subset [I.Boundaryless] {U : P → Set P} (hU : ∀ x, IsOpen (U x))
    (hxU : ∀ x, x ∈ U x) : ∃ A : ChartCutoffs I P n P, ∀ x, (A.chart x).source ⊆ U x := by
  choose c hc hcs hcU hxc using fun x ↦ exists_chart_source_subset (I := I) (n := ∞) (hU x) (hxU x)
  obtain ⟨A, hA⟩ := exists_chart_eq (n := n) c
    (fun x ↦ (hc x).of_le (WithTop.coe_le_coe.2 le_top))
    (fun x ↦ (hcs x).of_le (WithTop.coe_le_coe.2 le_top)) hxc
  exact ⟨A, hA ▸ hcU⟩

/-- On a Hausdorff `σ`-compact manifold modelled on a finite-dimensional space `E`, for every
family of open neighbourhoods `U x` of the points `x`, there are chart cutoffs whose charts are
charts of the maximal smooth atlas, with the chart at `x` having its source in `U x`. For instance
the charts can be chosen inside the base sets of trivializations of fibre bundles. -/
theorem exists_mem_maximalAtlas_source_subset {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
    [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [SigmaCompactSpace Q] {U : Q → Set Q}
    (hU : ∀ x, IsOpen (U x)) (hxU : ∀ x, x ∈ U x) :
    ∃ A : ChartCutoffs 𝓘(ℝ, E) Q n Q,
      (∀ x, A.chart x ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ Q) ∧ ∀ x, (A.chart x).source ⊆ U x := by
  choose c hc hxc hcU using fun x ↦
    OpenPartialHomeomorph.exists_mem_maximalAtlas_source_subset (I := 𝓘(ℝ, E)) (n := ∞) (hU x)
      (hxU x)
  obtain ⟨A, rfl⟩ := exists_chart_eq (n := n) c
    (fun x ↦ (contMDiffOn_of_mem_maximalAtlas (hc x)).of_le (WithTop.coe_le_coe.2 le_top))
    (fun x ↦ (contMDiffOn_symm_of_mem_maximalAtlas (hc x)).of_le (WithTop.coe_le_coe.2 le_top))
    hxc
  exact ⟨A, hc, hcU⟩

variable (ι I P n) in
/-- On a boundaryless Hausdorff `σ`-compact manifold with finite-dimensional model, chart cutoffs
exist. -/
theorem nonempty [I.Boundaryless] : Nonempty (ChartCutoffs I P n P) :=
  let ⟨A, _⟩ := exists_source_subset (I := I) (n := n) (fun _ : P ↦ isOpen_univ) fun _ ↦ mem_univ _
  ⟨A⟩

end ChartCutoffs

/-! ### Products -/

namespace ChartCutoffs

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {ι κ : Type*}

/-- The product of chart cutoffs on `P` and on `N`: the product charts `cᵢ × dⱼ` with the product
cutoffs `(x, y) ↦ ρᵢ x * σⱼ y`. -/
def prod (A : ChartCutoffs I P n ι) (B : ChartCutoffs J N n κ) :
    ChartCutoffs (I.prod J) (P × N) n (ι × κ) where
  chart p := (A.chart p.1).prod (B.chart p.2)
  contMDiffOn_chart p :=
    ((A.contMDiffOn_chart p.1).comp contMDiffOn_fst mapsTo_fst_prod).prodMk_space
      ((B.contMDiffOn_chart p.2).comp contMDiffOn_snd mapsTo_snd_prod)
  contMDiffOn_chart_symm p :=
    ((A.contMDiffOn_chart_symm p.1).comp contDiff_fst.contMDiff.contMDiffOn
      mapsTo_fst_prod).prodMk
    ((B.contMDiffOn_chart_symm p.2).comp contDiff_snd.contMDiff.contMDiffOn mapsTo_snd_prod)
  cutoff p := (A.cutoff p.1).mulProd (B.cutoff p.2)
  tsupport_subset p := (ContMDiffMap.tsupport_mulProd_subset _ _).trans
    (prod_mono (A.tsupport_subset p.1) (B.tsupport_subset p.2))
  isCompact_tsupport p := ((A.isCompact_tsupport p.1).prod
    (B.isCompact_tsupport p.2)).of_isClosed_subset (isClosed_tsupport _)
    (ContMDiffMap.tsupport_mulProd_subset _ _)
  finite K hK := ((A.finite _ (hK.image continuous_fst)).prod
    (B.finite _ (hK.image continuous_snd))).subset fun p ⟨z, hz, hzK⟩ ↦
      ⟨⟨z.1, (ContMDiffMap.tsupport_mulProd_subset _ _ hz).1, mem_image_of_mem _ hzK⟩,
        ⟨z.2, (ContMDiffMap.tsupport_mulProd_subset _ _ hz).2, mem_image_of_mem _ hzK⟩⟩
  sum_eq_one z := by
    simp_rw [ContMDiffMap.mulProd_apply]
    refine (A.finsum_prod_eq_sum_meeting B isCompact_singleton isCompact_singleton
      (f := fun i j ↦ A.cutoff i z.1 * B.cutoff j z.2)
      (fun i j hi ↦ by rw [A.cutoff_eq_zero hi rfl, zero_mul])
      (fun i j hj ↦ by rw [B.cutoff_eq_zero hj rfl, mul_zero])).trans ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    rw [A.sum_meeting_eq_one _ rfl, B.sum_meeting_eq_one _ rfl, one_mul]

@[simp]
theorem prod_chart (A : ChartCutoffs I P n ι) (B : ChartCutoffs J N n κ) (p : ι × κ) :
    (A.prod B).chart p = (A.chart p.1).prod (B.chart p.2) :=
  (rfl)

@[simp]
theorem prod_cutoff (A : ChartCutoffs I P n ι) (B : ChartCutoffs J N n κ) (p : ι × κ) :
    (A.prod B).cutoff p = (A.cutoff p.1).mulProd (B.cutoff p.2) :=
  (rfl)

/-- The target of a product chart is the product of the targets. -/
theorem prod_chart_target (A : ChartCutoffs I P n ι) (B : ChartCutoffs J N n κ) (p : ι × κ) :
    ((A.prod B).chart p).target = (A.chart p.1).target ×ˢ (B.chart p.2).target := by
  rw [prod_chart, OpenPartialHomeomorph.prod_target]

end ChartCutoffs

end TauCeti
