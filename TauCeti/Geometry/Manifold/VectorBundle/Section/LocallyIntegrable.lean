/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Topology.VectorBundle.Hom
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Geometry.Manifold.ExtChartAt.PartialHomeomorph
public import TauCeti.Geometry.Manifold.Measure.AE
public import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Basic
import TauCeti.Geometry.Manifold.ExtChartAt.Integral
import TauCeti.Geometry.Manifold.Measure.Atlas
import TauCeti.Geometry.Manifold.VectorBundle.FirstJet.Map
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Local integrability of sections in preferred charts

A section is **locally integrable** (`TauCeti.LocallyIntegrableSection`) when its local
representatives `TauCeti.FirstJetBundle.localRep I G u α` in the preferred chart and trivialization
at every point `α` are locally integrable where they are defined, for the Haar measure of the fixed
basis of the model.

For a real vector bundle with normed model fibre over a `C¹` manifold, even with boundary or
corners, it suffices to check local integrability on any open cover subordinate to preferred
charts and trivializations (`TauCeti.locallyIntegrableSection_iff_of_iUnion_eq_univ`). On compact
subsets of each overlap, the inverse Jacobian is continuous and the frame changes are continuous
linear maps varying continuously with the base point. This transfers integrability between
representatives (`IsCompact.integrableOn_localRep_of_locallyIntegrableOn`).

Almost everywhere equality of local representatives can also be checked on an arbitrary open cover
(`TauCeti.localRep_ae_eq_of_iUnion_eq_univ`), and it is almost everywhere equality of the sections
on the manifold (`TauCeti.ae_eq_iff_forall_localRep_ae_eq`). This works for any fibre bundle because
each trivialization is injective on its source and nullity is local.

The model fibre needs only a continuous extended norm for the definition, so the representatives
can take values in `ℝ≥0∞`. For operator spaces, `ContinuousLinearMap.instContinuousENorm`
selects the extended operator norm, including for duals of spaces of alternating forms.
Restricting the preferred chart to a smaller domain preserves local
integrability of the representative (`TauCeti.LocallyIntegrableSection.locallyIntegrableOn_target`).
For normed additive groups, continuous sections are locally integrable
(`Continuous.locallyIntegrableSection`). For vector bundles the locally integrable sections are
closed under finite sums and scalar multiplication, and under the action of continuous bundle maps
(`TauCeti.LocallyIntegrableSection.clm_bundle_apply`).
-/

public section

noncomputable section

open Bundle Set MeasureTheory
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

/-! ### Almost everywhere equality on a chart cover -/

section AlmostEverywhere

variable [IsManifold I 1 M] [MeasurableSpace E] [BorelSpace E]
  {G : Type*} [TopologicalSpace G] {W : M → Type*} [∀ x, TopologicalSpace (W x)]
  [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]

/-- Two sections of a fibre bundle whose local representatives agree almost everywhere in the charts
and trivializations of an open cover agree almost everywhere. The cover may be uncountable and the
manifold may have boundary or corners. -/
theorem ae_eq_of_iUnion_eq_univ {ι : Type*} (β : ι → M) (D : ι → Set M)
    (hD : ∀ j, IsOpen (D j)) (hDβ : ∀ j, D j ⊆ FirstJetBundle.baseSet (H := H) G W (β j))
    (hcover : ⋃ j, D j = univ) (μ : Measure E) [μ.IsAddHaarMeasure] {u v : (x : M) → W x}
    (h : ∀ j, FirstJetBundle.localRep I G u (β j) =ᵐ[μ.restrict (extChartAt I (β j) '' D j)]
      FirstJetBundle.localRep I G v (β j)) :
    ∀ᶠ x in Manifold.ae I M, u x = v x := by
  refine Manifold.ae_iff.2 (isNullSet_iff_forall_exists_nhds.2 fun x _ ↦ ?_)
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ x)
  have hs : D j ⊆ (chartAt H (β j)).source :=
    fun _ hy ↦ ((FirstJetBundle.mem_baseSet_iff G W).1 (hDβ j hy)).2
  refine ⟨D j, (hD j).mem_nhds hj, isNullSet_of_measure_extend_image_eq_zero
    (inter_subset_right.trans hs) (IsManifold.chart_mem_maximalAtlas (β j)) μ ?_⟩
  have hmeas := ((hD j).isChartMeasurable (I := I)).image_extChartAt (β j)
    (by rwa [extChartAt_source])
  have heq := (ae_restrict_iff' hmeas).1 (h j)
  refine measure_mono_null ?_ (MeasureTheory.ae_iff.1 heq)
  rintro _ ⟨z, ⟨hne, hz⟩, rfl⟩ he
  have he' : FirstJetBundle.localRep I G u (β j) (extChartAt I (β j) z) =
      FirstJetBundle.localRep I G v (β j) (extChartAt I (β j) z) := he ⟨z, hz, rfl⟩
  rw [FirstJetBundle.localRep_extChartAt I G _ (hs hz),
    FirstJetBundle.localRep_extChartAt I G _ (hs hz)] at he'
  have hb := ((FirstJetBundle.mem_baseSet_iff G W).1 (hDβ j hz)).1
  let : ∀ x, Nonempty (W x) := fun x ↦ ⟨u x⟩
  apply hne
  simpa only [Trivialization.symm_apply_apply_mk _ hb] using
    congrArg ((trivializationAt G W (β j)).symm z) he'

omit [IsManifold I 1 M] in
/-- The local representatives of two sections which agree almost everywhere agree almost everywhere
in every preferred chart. -/
theorem localRep_ae_eq_of_ae_eq {u v : (x : M) → W x}
    (huv : ∀ᶠ x in Manifold.ae I M, u x = v x) (α : M) :
    FirstJetBundle.localRep I G u α =ᵐ[(Module.finBasis ℝ E).addHaar.restrict
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)]
      FirstJetBundle.localRep I G v α := by
  refine (ae_restrict_iff' ((isChartMeasurable_def _).1
    ((trivializationAt G W α).open_baseSet.isChartMeasurable (I := I)) α)).2 ?_
  filter_upwards [(Manifold.ae_iff_of_isAddHaarMeasure _).1 huv α] with y hy hmem
  rw [FirstJetBundle.localRep_apply, FirstJetBundle.localRep_apply, hy hmem.1]

variable (I G) in
/-- If two sections of a fibre bundle agree almost everywhere in the charts and trivializations
of an open cover, their local representatives agree almost everywhere in every preferred chart.
The cover may be uncountable and the manifold may have boundary or corners. -/
theorem localRep_ae_eq_of_iUnion_eq_univ {ι : Type*} (β : ι → M) (D : ι → Set M)
    (hD : ∀ j, IsOpen (D j)) (hDβ : ∀ j, D j ⊆ FirstJetBundle.baseSet (H := H) G W (β j))
    (hcover : ⋃ j, D j = univ) (μ : Measure E) [μ.IsAddHaarMeasure] {u v : (x : M) → W x}
    (h : ∀ j, FirstJetBundle.localRep I G u (β j) =ᵐ[μ.restrict (extChartAt I (β j) '' D j)]
      FirstJetBundle.localRep I G v (β j)) (α : M) :
    FirstJetBundle.localRep I G u α =ᵐ[(Module.finBasis ℝ E).addHaar.restrict
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)]
      FirstJetBundle.localRep I G v α :=
  localRep_ae_eq_of_ae_eq (ae_eq_of_iUnion_eq_univ β D hD hDβ hcover μ h) α

/-- Two sections agree almost everywhere exactly when their local representatives do in every
preferred chart. -/
theorem ae_eq_iff_forall_localRep_ae_eq {u v : (x : M) → W x} :
    (∀ᶠ x in Manifold.ae I M, u x = v x) ↔
      ∀ α, FirstJetBundle.localRep I G u α =ᵐ[(Module.finBasis ℝ E).addHaar.restrict
        ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)]
        FirstJetBundle.localRep I G v α := by
  refine ⟨localRep_ae_eq_of_ae_eq, fun h ↦ ae_eq_of_iUnion_eq_univ (fun α ↦ α)
    (fun α ↦ FirstJetBundle.baseSet (H := H) G W α) (fun α ↦ ?_) (fun _ ↦ subset_rfl)
    (iUnion_eq_univ_iff.2 fun x ↦ ⟨x, ?_⟩) _ fun α ↦ ae_restrict_of_ae_restrict_of_subset ?_ (h α)⟩
  · exact FirstJetBundle.isOpen_baseSet G W α
  · exact FirstJetBundle.mem_baseSet_self G W x
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨hx, hxs⟩ := (FirstJetBundle.mem_baseSet_iff G W).1 hx
    rw [← extChartAt_source I] at hxs
    exact ⟨(extChartAt I α).map_source hxs, by rwa [mem_preimage, (extChartAt I α).left_inv hxs]⟩

end AlmostEverywhere

/-! ### Local integrability of sections -/

section LocalIntegrability

variable {G : Type*} [TopologicalSpace G] [ContinuousENorm G] {W : M → Type*}
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [MeasurableSpace E] [BorelSpace E]

variable (I G) in
/-- A section is locally integrable when its readings in the preferred charts and trivializations
are locally integrable where they are defined. This uses `MeasureTheory.LocallyIntegrableOn`
chart by chart with the continuous extended norm of the model fibre. -/
def LocallyIntegrableSection (u : (x : M) → W x) : Prop :=
  ∀ α : M, LocallyIntegrableOn (FirstJetBundle.localRep I G u α)
    ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)
    (Module.finBasis ℝ E).addHaar

/-- A section is locally integrable exactly when its readings in the preferred charts and
trivializations are locally integrable where they are defined. -/
theorem locallyIntegrableSection_def {u : (x : M) → W x} :
    LocallyIntegrableSection I G u ↔ ∀ α : M, LocallyIntegrableOn (FirstJetBundle.localRep I G u α)
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)
      (Module.finBasis ℝ E).addHaar :=
  Iff.rfl

/-- The reading of a locally integrable section at `α` is locally integrable where it is
defined. -/
theorem LocallyIntegrableSection.locallyIntegrableOn {u : (x : M) → W x}
    (hu : LocallyIntegrableSection I G u) (α : M) :
    LocallyIntegrableOn (FirstJetBundle.localRep I G u α)
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)
      (Module.finBasis ℝ E).addHaar :=
  locallyIntegrableSection_def.1 hu α

/-- A locally integrable section has a locally integrable reading on the target of any
restriction of the preferred chart to the domain of its trivialization. -/
theorem LocallyIntegrableSection.locallyIntegrableOn_target {α : M}
    {u : (x : M) → W x} (hu : LocallyIntegrableSection I G u) (c : PartialEquiv M E)
    (hs : c.source ⊆ (chartAt H α).source ∩ (trivializationAt G W α).baseSet)
    (hcα : ∀ x ∈ c.source, c x = extChartAt I α x) :
    LocallyIntegrableOn (FirstJetBundle.localRep I G u α) c.target (Module.finBasis ℝ E).addHaar :=
  (hu.locallyIntegrableOn α).mono_set (c.target_subset_inter_preimage_baseSet hs hcα)

/-- A section is locally integrable when, at every `α`, its reading agrees with a locally integrable
function wherever the reading is defined. -/
private theorem LocallyIntegrableSection.of_eq {u : (x : M) → W x} {f : M → E → G}
    (hf : ∀ α, LocallyIntegrableOn (f α)
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)
      (Module.finBasis ℝ E).addHaar)
    (h : ∀ α, EqOn (f α) (FirstJetBundle.localRep I G u α)
      ((extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' (trivializationAt G W α).baseSet)) :
    LocallyIntegrableSection I G u :=
  locallyIntegrableSection_def.2 fun α ↦ (hf α).congr <|
    (h α).aeEq_restrict ((isChartMeasurable_def _).1
      ((trivializationAt G W α).open_baseSet.isChartMeasurable (I := I)) α)

end LocalIntegrability

section ContinuousSections

variable {G : Type*} [NormedAddCommGroup G] {W : M → Type*}
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)] [FiberBundle G W]
  [MeasurableSpace E] [BorelSpace E]

variable (I) in
/-- A continuous section is locally integrable: its readings are continuous where they are
defined. -/
theorem _root_.Continuous.locallyIntegrableSection {u : (x : M) → W x}
    (hu : Continuous fun x ↦ TotalSpace.mk' G x (u x)) : LocallyIntegrableSection I G u :=
  locallyIntegrableSection_def.2 fun α ↦ (hu.continuousOn_localRep I α).locallyIntegrableOn
    ((isChartMeasurable_def _).1
      ((trivializationAt G W α).open_baseSet.isChartMeasurable (I := I)) α)

variable (I) in
/-- A continuous function `g : M → G` is a locally integrable section of the trivial bundle. -/
theorem _root_.Continuous.locallyIntegrableSection_trivial {g : M → G} (hg : Continuous g) :
    LocallyIntegrableSection I G (W := Trivial M G) g :=
  Continuous.locallyIntegrableSection I
    ((Trivial.homeomorphProd M G).symm.continuous.comp (continuous_id.prodMk hg))

end ContinuousSections

section VectorBundle

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {W : M → Type*} [∀ x, AddCommGroup (W x)] [∀ x, Module ℝ (W x)]
  [∀ x, TopologicalSpace (W x)] [TopologicalSpace (TotalSpace G W)]
  [FiberBundle G W] [VectorBundle ℝ G W]
  [MeasurableSpace E] [BorelSpace E]

/-- The zero section is locally integrable. -/
theorem LocallyIntegrableSection.zero : LocallyIntegrableSection I G fun x ↦ (0 : W x) :=
  .of_eq (fun _ ↦ locallyIntegrableOn_zero) fun α _ hy ↦ by
    rw [FirstJetBundle.localRep_apply, ((trivializationAt G W α).linear ℝ hy.2).map_zero]

/-- Sums of locally integrable sections are locally integrable. -/
theorem LocallyIntegrableSection.add {u v : (x : M) → W x} (hu : LocallyIntegrableSection I G u)
    (hv : LocallyIntegrableSection I G v) : LocallyIntegrableSection I G fun x ↦ u x + v x :=
  .of_eq (fun α ↦ (hu.locallyIntegrableOn α).add (hv.locallyIntegrableOn α)) fun α _ hy ↦ by
    simp only [Pi.add_apply, FirstJetBundle.localRep_apply,
      ((trivializationAt G W α).linear ℝ hy.2).map_add]

/-- Constant multiples of locally integrable sections are locally integrable. -/
theorem LocallyIntegrableSection.smul {u : (x : M) → W x} (hu : LocallyIntegrableSection I G u)
    (a : ℝ) : LocallyIntegrableSection I G fun x ↦ a • u x :=
  .of_eq (fun α ↦ (hu.locallyIntegrableOn α).smul a) fun α _ hy ↦ by
    simp only [Pi.smul_apply, FirstJetBundle.localRep_apply,
      ((trivializationAt G W α).linear ℝ hy.2).map_smul]

/-- Finite sums of locally integrable sections are locally integrable. -/
theorem LocallyIntegrableSection.sum {ι : Type*} (t : Finset ι) {u : ι → (x : M) → W x}
    (hu : ∀ i ∈ t, LocallyIntegrableSection I G (u i)) :
    LocallyIntegrableSection I G fun x ↦ ∑ i ∈ t, u i x := by
  rw [← Finset.sum_fn]
  exact Finset.sum_induction _ (LocallyIntegrableSection I G) (fun _ _ ↦ .add) .zero hu

/-! ### Changes of chart -/

section ChangeOfChart

open FirstJetBundle (mem_extChartAt_source_of_mem_baseSet)

variable [IsManifold I 1 M] {α β : M} {D : Set M}

/-- For a real vector bundle with normed model fibre, local integrability in the coordinates at
`β` implies integrability in those at `α` on a compact subset of the common chart and frame domain.
The frame changes are continuous linear maps varying continuously up to the boundary. -/
theorem _root_.IsCompact.integrableOn_localRep_of_locallyIntegrableOn {μ : Measure E}
    [μ.IsAddHaarMeasure] {u : (x : M) → W x} (hD : IsCompact D)
    (hDα : D ⊆ FirstJetBundle.baseSet (H := H) G W α)
    (hDβ : D ⊆ FirstJetBundle.baseSet (H := H) G W β)
    (hu : LocallyIntegrableOn (FirstJetBundle.localRep I G u β) (extChartAt I β '' D) μ) :
    IntegrableOn (FirstJetBundle.localRep I G u α) (extChartAt I α '' D) μ := by
  have hs : D ⊆ (extChartAt I α).source ∩ (extChartAt I β).source := fun _ hx ↦
    ⟨mem_extChartAt_source_of_mem_baseSet I (hDα hx),
      mem_extChartAt_source_of_mem_baseSet I (hDβ hx)⟩
  have hsub : extChartAt I α '' D ⊆ (extChartAt I α).target :=
    (image_mono (hs.trans inter_subset_left)).trans (extChartAt I α).image_source_subset
  have hK := hD.image_of_continuousOn ((continuousOn_extChartAt α).mono
    (hs.trans inter_subset_left))
  have hc : ContinuousOn (FirstJetBundle.fiberCoordChange I G W β α) (extChartAt I α '' D) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (FirstJetBundle.contDiffWithinAt_fiberCoordChange (I := I) (n := 0)
      (FirstJetBundle.baseSet_subset_trivializationAt_baseSet G W β (hDβ hx))
      (hDα hx)).continuousWithinAt.mono (hsub.trans (extChartAt_target_subset_range α))
  have hi := integrableOn_image_extChartAt_comp_changeChart hs hD hu
  refine (hi.continuousOn_clm_apply hc hK).congr_fun ?_ hK.measurableSet
  rintro _ ⟨x, hx, rfl⟩
  exact (FirstJetBundle.localRep_eventuallyEq_fiberCoordChange_nhds I G u (hDβ hx)
    (hDα hx)).eq_of_nhds.symm

variable (I G) in
/-- For a real vector bundle with normed model fibre on a `C¹` manifold, a section is locally
integrable if and only if its representatives on an open cover are locally integrable for one
additive Haar measure on the model. Each `D j` must lie in the common domain of the chart and
trivialization at `β j`. The frame changes on overlaps are continuous linear maps. -/
theorem locallyIntegrableSection_iff_of_iUnion_eq_univ {ι : Type*} (β : ι → M) (D : ι → Set M)
    (hD : ∀ j, IsOpen (D j)) (hDβ : ∀ j, D j ⊆ FirstJetBundle.baseSet (H := H) G W (β j))
    (hcover : ⋃ j, D j = univ) (μ : Measure E) [μ.IsAddHaarMeasure] {u : (x : M) → W x} :
    LocallyIntegrableSection I G u ↔
      ∀ j, LocallyIntegrableOn (FirstJetBundle.localRep I G u (β j)) (extChartAt I (β j) '' D j)
        μ := by
  refine ⟨fun hu j ↦ ((hu.locallyIntegrableOn (β j)).mono_set ?_).of_isAddHaarMeasure μ,
    fun h ↦ locallyIntegrableSection_def.2 fun α y hy ↦ ?_⟩
  · rw [← (extChartAt I (β j)).image_source_inter_eq', extChartAt_source, inter_comm]
    exact image_mono fun _ hx ↦ (FirstJetBundle.mem_baseSet_iff G W).1 (hDβ j hx)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover ▸ mem_univ ((extChartAt I α).symm y))
    have hx := (extChartAt I α).map_target hy.1
    rw [extChartAt_source] at hx
    let V := D j ∩ FirstJetBundle.baseSet (H := H) G W α
    have hV : IsOpen V := (hD j).inter (FirstJetBundle.isOpen_baseSet (H := H) G W α)
    have hv : (extChartAt I α).symm y ∈ V := ⟨hj,
      (FirstJetBundle.mem_baseSet_iff G W).2 ⟨hy.2, hx⟩⟩
    let : LocallyCompactSpace H := I.locallyCompactSpace
    let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
    obtain ⟨L, hL, hyl, hLV⟩ := exists_compact_subset hV hv
    have hloc := hL.integrableOn_localRep_of_locallyIntegrableOn
      (μ := (Module.finBasis ℝ E).addHaar) (hLV.trans inter_subset_right)
      (hLV.trans (inter_subset_left.trans (hDβ j)))
      (((h j).of_isAddHaarMeasure _).mono_set (image_mono (hLV.trans inter_subset_left)))
    refine ⟨_, ?_, hloc⟩
    rw [(extChartAt I α).image_eq_target_inter_inv_preimage (s := L)
      (fun _ hz ↦ mem_extChartAt_source_of_mem_baseSet I (hLV hz).2)]
    exact nhdsWithin_mono _ inter_subset_left <| Filter.inter_mem self_mem_nhdsWithin
      ((continuousOn_extChartAt_symm α y hy.1) (mem_interior_iff_mem_nhds.1 hyl))

end ChangeOfChart

/-! ### Bundle maps -/

/-- Applying a continuous section `A` of the hom bundle `Hom(W, W')` to a locally integrable
section `u` of `W` gives a locally integrable section `x ↦ A x (u x)` of `W'`. -/
theorem LocallyIntegrableSection.clm_bundle_apply [IsManifold I 1 M]
    {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G']
    {W' : M → Type*} [∀ x, AddCommGroup (W' x)] [∀ x, Module ℝ (W' x)]
    [∀ x, TopologicalSpace (W' x)] [TopologicalSpace (TotalSpace G' W')]
    [FiberBundle G' W'] [VectorBundle ℝ G' W'] [∀ x, IsTopologicalAddGroup (W' x)]
    [∀ x, ContinuousSMul ℝ (W' x)] {A : ∀ x, W x →L[ℝ] W' x}
    (hA : Continuous fun x ↦
      TotalSpace.mk' (G →L[ℝ] G') (E := fun x ↦ W x →L[ℝ] W' x) x (A x))
    {u : (x : M) → W x} (hu : LocallyIntegrableSection I G u) :
    LocallyIntegrableSection I G' fun x ↦ A x (u x) := by
  -- Read `A` and `u` in the preferred charts and the common domains of the preferred
  -- trivializations of `W` and `W'`, on which both readings are defined.
  let D (α : M) : Set M := (chartAt H α).source ∩
    ((trivializationAt G W α).baseSet ∩ (trivializationAt G' W' α).baseSet)
  have hD (α : M) : IsOpen (D α) := (chartAt H α).open_source.inter
    ((trivializationAt G W α).open_baseSet.inter (trivializationAt G' W' α).open_baseSet)
  refine (locallyIntegrableSection_iff_of_iUnion_eq_univ I G' id D hD
    (fun α x hx ↦ (FirstJetBundle.mem_baseSet_iff G' W').2 ⟨hx.2.2, hx.1⟩)
    (iUnion_eq_univ_iff.2 fun α ↦ ⟨α, mem_chart_source H α,
      FiberBundle.mem_baseSet_trivializationAt G W α,
      FiberBundle.mem_baseSet_trivializationAt G' W' α⟩) (Module.finBasis ℝ E).addHaar).2 fun α ↦ ?_
  have himage : extChartAt I α '' D α = (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹'
      ((trivializationAt G W α).baseSet ∩ (trivializationAt G' W' α).baseSet) := by
    rw [← (extChartAt I α).image_source_inter_eq', extChartAt_source]
  have hloc : IsLocallyClosed (extChartAt I α '' D α) := by
    obtain ⟨O, hO, hOeq⟩ := (continuousOn_iff'.1 (continuousOn_extChartAt_symm (I := I) α)) _
      ((trivializationAt G W α).open_baseSet.inter (trivializationAt G' W' α).open_baseSet)
    rw [himage, inter_comm, hOeq]
    exact hO.isLocallyClosed.inter (isLocallyClosed_extChartAt_target α)
  have hAc : ContinuousOn (FirstJetBundle.localRep I (G →L[ℝ] G') A α) (extChartAt I α '' D α) :=
    (hA.continuousOn_localRep I α).mono (by rw [himage, hom_trivializationAt_baseSet])
  have hui := (hu.locallyIntegrableOn α).mono_set
    (himage.subset.trans (inter_subset_inter_right _ (preimage_mono inter_subset_left)))
  refine (hui.continuousOn_clm_apply hloc hAc).congr
    (ae_restrict_of_forall_mem (((hD α).isChartMeasurable (I := I)).image_extChartAt α
      (inter_subset_left.trans (extChartAt_source I α).superset)) fun y hy ↦ ?_)
  obtain ⟨-, hW, hW'⟩ := himage.subset hy
  exact FirstJetBundle.localRep_apply_localRep A u hW hW'

end VectorBundle

end TauCeti
