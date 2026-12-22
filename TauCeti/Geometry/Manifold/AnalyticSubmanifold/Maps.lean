/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Analytic.Submanifold.ContDiff
public import TauCeti.Geometry.Manifold.AnalyticSubmanifold.Transport
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Analytic maps on submanifolds in manifold charts

An analytic parametrization of a stratum in a manifold and its inverse have different chart
tests. `TauCeti.AnalyticOnSubmanifoldInto` reads the values of a map in a target chart.
`TauCeti.ChartwiseAnalyticOn` reads its domain through a source chart. Both use
`TauCeti.AnalyticOnSubmanifold` for the resulting map in coordinates.

On an analytic submanifold both tests are equivalent to Mathlib's `ContMDiffOn` of order
`ω`. Thus they are independent of the maximal-atlas chart and the linear coordinates, and
are preserved and reflected by analytic diffeomorphisms. For `ChartwiseAnalyticOn`, the
comparison with `ContMDiffOn`, maximal-atlas independence and diffeomorphism transport
assume boundaryless models. These equivalences let one transport the parametrizations of
open simplices without choosing a manifold structure on each simplex or its image.

The comparison uses `contMDiffOn_iff_of_mem_maximalAtlas'` for the target and
`contMDiffOn_iff_source_of_mem_maximalAtlas` for the source. As in
`TauCeti.AnalyticOnSubmanifold`, the tests are vacuous on an empty domain. On a nonempty
domain they also detect the submanifold condition, with the dimension parameter capped
at the ambient dimension.
-/

public section

open Function IsManifold Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n n' m : ℕ} {e : E ≃L[𝕜] Fin n → 𝕜} {d : ℕ} {φ : OpenPartialHomeomorph M H}

section Into

variable {f g : (Fin m → 𝕜) → M} {S : Set (Fin m → 𝕜)}

variable (I e d) in
/-- An analytic map from a submanifold of coordinate space into a manifold. Near each point
of the domain the values must lie in the preferred chart at its image, and the expression
in that chart must be analytic in the straightening charts of the domain. -/
def AnalyticOnSubmanifoldInto (f : (Fin m → 𝕜) → M) (S : Set (Fin m → 𝕜)) : Prop :=
  ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ MapsTo f (S ∩ U) (chartAt H (f x)).source ∧
    AnalyticOnSubmanifold d (e ∘ extChartAt I (f x) ∘ f) (S ∩ U)

/-- The local test for analyticity into a manifold in the preferred charts. -/
theorem analyticOnSubmanifoldInto_iff :
    AnalyticOnSubmanifoldInto I e d f S ↔
      ∀ x ∈ S, ∃ U, IsOpen U ∧ x ∈ U ∧ MapsTo f (S ∩ U) (chartAt H (f x)).source ∧
        AnalyticOnSubmanifold d (e ∘ extChartAt I (f x) ∘ f) (S ∩ U) :=
  Iff.rfl

/-- Restricting the domain to an open set preserves analyticity into a manifold. -/
theorem AnalyticOnSubmanifoldInto.inter (hf : AnalyticOnSubmanifoldInto I e d f S)
    {U : Set (Fin m → 𝕜)} (hU : IsOpen U) : AnalyticOnSubmanifoldInto I e d f (S ∩ U) := by
  intro x hx
  obtain ⟨V, hV, hxV, hm, ha⟩ := hf x hx.1
  refine ⟨V, hV, hxV, ?_⟩
  rw [inter_right_comm]
  exact ⟨hm.mono_left inter_subset_left, ha.inter hU⟩

/-- Analyticity into a manifold depends only on the values on the domain. -/
theorem AnalyticOnSubmanifoldInto.congr (hf : AnalyticOnSubmanifoldInto I e d f S)
    (h : EqOn f g S) : AnalyticOnSubmanifoldInto I e d g S := by
  intro x hx
  obtain ⟨U, hU, hxU, hm, ha⟩ := hf x hx
  rw [← h hx]
  have heq := h.mono (inter_subset_left (t := U))
  exact ⟨U, hU, hxU, hm.congr heq, ha.congr heq.comp_left.comp_left⟩

/-- One can read the values in any linear coordinates on the target model. -/
theorem AnalyticOnSubmanifoldInto.of_continuousLinearEquiv
    (hf : AnalyticOnSubmanifoldInto I e d f S) (e' : E ≃L[𝕜] Fin n' → 𝕜) :
    AnalyticOnSubmanifoldInto I e' d f S := by
  intro x hx
  obtain ⟨U, hU, hxU, hm, ha⟩ := hf x hx
  refine ⟨U, hU, hxU, hm, ?_⟩
  have h := (e.symm.trans e').analyticOnNhd univ
  exact (h.comp_analyticOnSubmanifold ha (mapsTo_univ _ _)).congr fun y _ ↦ by simp

/-- Changing the linear target coordinates preserves analyticity. -/
theorem analyticOnSubmanifoldInto_iff_of_continuousLinearEquiv
    (e : E ≃L[𝕜] Fin n → 𝕜) (e' : E ≃L[𝕜] Fin n' → 𝕜) :
    AnalyticOnSubmanifoldInto I e d f S ↔ AnalyticOnSubmanifoldInto I e' d f S :=
  ⟨fun hf ↦ hf.of_continuousLinearEquiv e', fun hf ↦ hf.of_continuousLinearEquiv e⟩

/-- When the image lies in one target chart, the chart test separates into `C^ω` regularity
of the map and the submanifold condition on the domain. -/
theorem analyticOnSubmanifold_comp_extend_iff (hφ : φ ∈ maximalAtlas I ω M)
    (hm : MapsTo f S φ.source) :
    AnalyticOnSubmanifold d (e ∘ φ.extend I ∘ f) S ↔
      ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) I ω f S ∧
        (S.Nonempty → IsAnalyticSubmanifold (min d m) S) := by
  rw [analyticOnSubmanifold_iff_contDiffOn, e.comp_contDiffOn_iff]
  have h := contMDiffOn_iff_of_mem_maximalAtlas'
    (chart_mem_maximalAtlas (I := 𝓘(𝕜, Fin m → 𝕜)) (n := ω) (0 : Fin m → 𝕜)) hφ
    (by simp) hm
  apply and_congr_left'
  simpa only [mfld_simps, comp_id, image_id] using h.symm

private theorem exists_analyticOnSubmanifold_comp_extend
    (hc : ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) I ω f S) (hs : IsAnalyticSubmanifold (min d m) S)
    {x : Fin m → 𝕜} (hx : x ∈ S) (hφ : φ ∈ maximalAtlas I ω M) (hxφ : f x ∈ φ.source) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ MapsTo f (S ∩ U) φ.source ∧
      AnalyticOnSubmanifold d (e ∘ φ.extend I ∘ f) (S ∩ U) := by
  obtain ⟨U, hU, hxU, hsub⟩ := mem_nhdsWithin.mp
    (hc.continuousOn x hx (φ.open_source.mem_nhds hxφ))
  have hm : MapsTo f (S ∩ U) φ.source := fun _ hy ↦ hsub ⟨hy.2, hy.1⟩
  exact ⟨U, hU, hxU, hm, (analyticOnSubmanifold_comp_extend_iff hφ hm).mpr
    ⟨hc.mono inter_subset_left, hs.inter hU⟩⟩

variable [IsManifold I ω M]

/-- Intrinsic characterization of analyticity into a manifold, including the domain test. -/
theorem analyticOnSubmanifoldInto_iff_contMDiffOn :
    AnalyticOnSubmanifoldInto I e d f S ↔
      ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) I ω f S ∧
        (S.Nonempty → IsAnalyticSubmanifold (min d m) S) := by
  constructor
  · intro hf
    refine ⟨contMDiffOn_of_locally_contMDiffOn fun x hx ↦ ?_,
      fun hne ↦ isAnalyticSubmanifold_of_locally_isAnalyticSubmanifold hne fun x hx ↦ ?_⟩
    · obtain ⟨U, hU, hxU, hm, ha⟩ := hf x hx
      exact ⟨U, hU, hxU, ((analyticOnSubmanifold_comp_extend_iff
        (chart_mem_maximalAtlas (f x)) hm).mp ha).1⟩
    · obtain ⟨U, hU, hxU, -, ha⟩ := hf x hx
      exact ⟨U, hU, hxU, ha.isAnalyticSubmanifold ⟨x, hx, hxU⟩⟩
  · rintro ⟨hc, hs⟩ x hx
    exact exists_analyticOnSubmanifold_comp_extend hc (hs ⟨x, hx⟩) hx
      (chart_mem_maximalAtlas _) (mem_chart_source H _)

/-- On a given analytic submanifold, the target chart test is equivalent to being `C^ω`
within the domain. -/
theorem IsAnalyticSubmanifold.analyticOnSubmanifoldInto_iff_contMDiffOn
    (hs : IsAnalyticSubmanifold d S) :
    AnalyticOnSubmanifoldInto I e d f S ↔ ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) I ω f S := by
  rw [TauCeti.analyticOnSubmanifoldInto_iff_contMDiffOn, min_eq_left hs.le]
  exact and_iff_left (fun _ ↦ hs)

/-- The chart test implies `C^ω` regularity within the domain. -/
theorem AnalyticOnSubmanifoldInto.contMDiffOn (hf : AnalyticOnSubmanifoldInto I e d f S) :
    ContMDiffOn 𝓘(𝕜, Fin m → 𝕜) I ω f S :=
  (analyticOnSubmanifoldInto_iff_contMDiffOn.mp hf).1

/-- Any maximal-atlas chart containing the image may be used as the target chart. -/
theorem analyticOnSubmanifoldInto_iff_of_mem_maximalAtlas (hφ : φ ∈ maximalAtlas I ω M)
    (hm : MapsTo f S φ.source) :
    AnalyticOnSubmanifoldInto I e d f S ↔ AnalyticOnSubmanifold d (e ∘ φ.extend I ∘ f) S := by
  rw [analyticOnSubmanifoldInto_iff_contMDiffOn, analyticOnSubmanifold_comp_extend_iff hφ hm]

/-- An analytic map has an analytic expression near each point in every maximal-atlas
chart containing the corresponding value. -/
theorem AnalyticOnSubmanifoldInto.exists_analyticOnSubmanifold_comp_extend
    (hf : AnalyticOnSubmanifoldInto I e d f S) {x : Fin m → 𝕜} (hx : x ∈ S)
    (hφ : φ ∈ maximalAtlas I ω M) (hxφ : f x ∈ φ.source) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ MapsTo f (S ∩ U) φ.source ∧
      AnalyticOnSubmanifold d (e ∘ φ.extend I ∘ f) (S ∩ U) := by
  obtain ⟨hc, hs⟩ := analyticOnSubmanifoldInto_iff_contMDiffOn.mp hf
  exact TauCeti.exists_analyticOnSubmanifold_comp_extend hc (hs ⟨x, hx⟩) hx hφ hxφ

/-- One target chart per point suffices, with no compatibility required among the choices. -/
theorem analyticOnSubmanifoldInto_iff_exists_mem_maximalAtlas :
    AnalyticOnSubmanifoldInto I e d f S ↔
      ∀ x ∈ S, ∃ φ ∈ maximalAtlas I ω M, ∃ U, IsOpen U ∧ x ∈ U ∧
        MapsTo f (S ∩ U) φ.source ∧ AnalyticOnSubmanifold d (e ∘ φ.extend I ∘ f) (S ∩ U) := by
  refine ⟨fun hf x hx ↦ ⟨chartAt H (f x), chart_mem_maximalAtlas _, hf x hx⟩, fun h x hx ↦ ?_⟩
  obtain ⟨ψ, hψ, V, hV, hxV, hm, ha⟩ := h x hx
  have hv := (analyticOnSubmanifoldInto_iff_of_mem_maximalAtlas hψ hm).mpr ha
  obtain ⟨U, hU, hxU, hm', ha'⟩ := hv x ⟨hx, hxV⟩
  exact ⟨V ∩ U, hV.inter hU, ⟨hxV, hxU⟩, by rw [← inter_assoc]; exact ⟨hm', ha'⟩⟩

/-- On a coordinate space with the identity coordinates, the target chart test reduces to
analyticity in the straightening charts of the domain. -/
@[simp]
theorem analyticOnSubmanifoldInto_model_refl_iff {f : (Fin m → 𝕜) → Fin n → 𝕜} :
    AnalyticOnSubmanifoldInto 𝓘(𝕜, Fin n → 𝕜) (ContinuousLinearEquiv.refl 𝕜 _) d f S ↔
      AnalyticOnSubmanifold d f S := by
  rw [analyticOnSubmanifoldInto_iff_contMDiffOn, contMDiffOn_iff_contDiffOn,
    analyticOnSubmanifold_iff_contDiffOn]

end Into

section Out

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {f g : M → F} {s : Set M}

variable (I e d) in
/-- A map into a normed space is analytic on a submanifold of `M` if locally, in the
preferred chart at each point followed by `e`, it is analytic on the coordinate image
of the submanifold. Only values over the source of the chart enter the test. -/
def ChartwiseAnalyticOn (f : M → F) (s : Set M) : Prop :=
  ∀ x ∈ s, ∃ U, IsOpen U ∧ e (extChartAt I x x) ∈ U ∧ U ⊆ e '' (extChartAt I x).target ∧
    AnalyticOnSubmanifold d (f ∘ (extChartAt I x).symm ∘ e.symm)
      (U ∩ (e ∘ extChartAt I x) '' (s ∩ (extChartAt I x).source))

/-- The local test for analyticity out of a manifold in the preferred charts. -/
theorem chartwiseAnalyticOn_iff :
    ChartwiseAnalyticOn I e d f s ↔
      ∀ x ∈ s, ∃ U, IsOpen U ∧ e (extChartAt I x x) ∈ U ∧ U ⊆ e '' (extChartAt I x).target ∧
        AnalyticOnSubmanifold d (f ∘ (extChartAt I x).symm ∘ e.symm)
          (U ∩ (e ∘ extChartAt I x) '' (s ∩ (extChartAt I x).source)) :=
  Iff.rfl

/-- Analyticity in source charts depends only on the values on the domain. -/
theorem ChartwiseAnalyticOn.congr (hf : ChartwiseAnalyticOn I e d f s) (h : EqOn f g s) :
    ChartwiseAnalyticOn I e d g s := by
  intro x hx
  obtain ⟨U, hU, hxU, hsub, ha⟩ := hf x hx
  refine ⟨U, hU, hxU, hsub, ha.congr (h.comp_right ?_)⟩
  rintro _ ⟨-, y, ⟨hy, hy'⟩, rfl⟩
  simpa only [comp_apply, e.symm_apply_apply, (extChartAt I x).left_inv hy'] using hy

/-- Restricting the domain to an open set preserves analyticity in source charts. -/
theorem ChartwiseAnalyticOn.inter (hf : ChartwiseAnalyticOn I e d f s)
    {u : Set M} (hu : IsOpen u) : ChartwiseAnalyticOn I e d f (s ∩ u) := by
  intro x hx
  obtain ⟨U, hU, hxU, hsub, ha⟩ := hf x hx.1
  let p := (extChartAt I x).symm ∘ e.symm
  have hc : ContinuousOn p U := (continuousOn_extChartAt_symm x).comp
    e.symm.continuous.continuousOn (by rwa [e.image_eq_preimage_symm] at hsub)
  have hV := hc.isOpen_inter_preimage hU hu
  refine ⟨_, hV, ⟨hxU, ?_⟩, inter_subset_left.trans hsub, ?_⟩
  · simpa only [mem_preimage, p, comp_apply, e.symm_apply_apply, extChartAt_to_inv] using hx.2
  · have hleft : LeftInvOn p (e ∘ extChartAt I x) (s ∩ (extChartAt I x).source) := by
      intro y hy
      simp only [p, comp_apply, e.symm_apply_apply, (extChartAt I x).left_inv hy.2]
    have hdom : (U ∩ p ⁻¹' u) ∩ (e ∘ extChartAt I x) '' ((s ∩ u) ∩ (extChartAt I x).source) =
        (U ∩ (e ∘ extChartAt I x) '' (s ∩ (extChartAt I x).source)) ∩ (U ∩ p ⁻¹' u) := by
      have hs : (s ∩ u) ∩ (extChartAt I x).source = u ∩ (s ∩ (extChartAt I x).source) := by
        grind
      rw [hs, hleft.image_inter']
      grind
    rw [hdom]
    exact ha.inter hV

/-- One can read the domain in any linear coordinates on the source model. -/
theorem ChartwiseAnalyticOn.of_continuousLinearEquiv
    (hf : ChartwiseAnalyticOn I e d f s) (e' : E ≃L[𝕜] Fin n' → 𝕜) :
    ChartwiseAnalyticOn I e' d f s := by
  intro x hx
  obtain ⟨U, hU, hxU, hsub, ha⟩ := hf x hx
  let L := e.symm.trans e'
  have hL : L ∘ e = e' := funext fun y ↦ by simp [L]
  refine ⟨L '' U, L.toHomeomorph.isOpenMap U hU, ?_, ?_, ?_⟩
  · rw [← hL]
    exact mem_image_of_mem L hxU
  · simpa only [← image_comp, hL] using image_mono (f := L) hsub
  · have h := ha.comp_symm_continuousLinearEquiv L
    have him : L '' (U ∩ (e ∘ extChartAt I x) '' (s ∩ (extChartAt I x).source)) =
        L '' U ∩ (e' ∘ extChartAt I x) '' (s ∩ (extChartAt I x).source) := by
      simp [image_inter L.injective, image_image, L]
    rw [him] at h
    exact h.congr fun y _ ↦ by simp [L]

/-- Changing linear source coordinates preserves analyticity. -/
theorem chartwiseAnalyticOn_iff_of_continuousLinearEquiv
    (e : E ≃L[𝕜] Fin n → 𝕜) (e' : E ≃L[𝕜] Fin n' → 𝕜) :
    ChartwiseAnalyticOn I e d f s ↔ ChartwiseAnalyticOn I e' d f s :=
  ⟨fun hf ↦ hf.of_continuousLinearEquiv e', fun hf ↦ hf.of_continuousLinearEquiv e⟩

variable [I.Boundaryless] [IsManifold I ω M]

/-- In a maximal-atlas chart containing the domain, analyticity of the expression in
linear coordinates is equivalent to the intrinsic map and domain conditions. -/
theorem analyticOnSubmanifold_comp_extend_symm_iff (hφ : φ ∈ maximalAtlas I ω M)
    (hs : s ⊆ φ.source) :
    AnalyticOnSubmanifold d (f ∘ (φ.extend I).symm ∘ e.symm) ((e ∘ φ.extend I) '' s) ↔
      ContMDiffOn I 𝓘(𝕜, F) ω f s ∧ (s.Nonempty → IsMAnalyticSubmanifold I e (min d n) s) := by
  rw [analyticOnSubmanifold_iff_contDiffOn, contMDiffOn_iff_source_of_mem_maximalAtlas hφ hs,
    contMDiffOn_iff_contDiffOn, image_nonempty]
  refine and_congr ?_ ⟨fun h hne ↦ ?_, fun h hne ↦ ?_⟩
  · rw [image_comp, e.image_eq_preimage_symm, ← comp_assoc, e.symm.contDiffOn_comp_iff]
  · refine isMAnalyticSubmanifold_iff_exists_mem_maximalAtlas.mpr
      ⟨hne, fun x hx ↦ ⟨φ, hφ, hs hx, univ, isOpen_univ, mem_univ _, ?_⟩⟩
    rw [univ_inter, inter_eq_left.mpr hs]
    exact h hne
  · simpa only [inter_eq_left.mpr hs] using
      (h hne).image_extend_of_mem_maximalAtlas hφ (by rwa [inter_eq_left.mpr hs])

/-- Intrinsic characterization of the source chart test, including the domain condition. -/
theorem chartwiseAnalyticOn_iff_contMDiffOn :
    ChartwiseAnalyticOn I e d f s ↔
      ContMDiffOn I 𝓘(𝕜, F) ω f s ∧ (s.Nonempty → IsMAnalyticSubmanifold I e (min d n) s) := by
  constructor
  · intro hf
    refine ⟨contMDiffOn_of_locally_contMDiffOn fun x hx ↦ ?_, fun hne ↦ ?_⟩
    · obtain ⟨U, hU, hxU, -, ha⟩ := hf x hx
      let V := (extChartAt I x).source ∩ (e ∘ extChartAt I x) ⁻¹' U
      have hV : IsOpen V :=
        (e.continuous.comp_continuousOn (continuousOn_extChartAt x)).isOpen_inter_preimage
          (isOpen_extChartAt_source x) hU
      have him : (e ∘ extChartAt I x) '' (s ∩ V) =
          U ∩ (e ∘ extChartAt I x) '' (s ∩ (extChartAt I x).source) := by
        rw [inter_comm U, ← image_inter_preimage, inter_assoc]
      rw [← him] at ha
      have hv : s ∩ V ⊆ (chartAt H x).source := by
        rw [← extChartAt_source (I := I)]
        exact fun _ hy ↦ hy.2.1
      exact ⟨V, hV, ⟨mem_extChartAt_source x, hxU⟩, ((analyticOnSubmanifold_comp_extend_symm_iff
        (chart_mem_maximalAtlas x) hv).mp ha).1⟩
    · refine isMAnalyticSubmanifold_iff_exists_isOpen_extChartAt.mpr ⟨hne, fun x hx ↦ ?_⟩
      obtain ⟨U, hU, hxU, hsub, ha⟩ := hf x hx
      exact ⟨U, hU, hxU, hsub,
        ha.isAnalyticSubmanifold ⟨_, hxU, x, ⟨hx, mem_extChartAt_source x⟩, rfl⟩⟩
  · rintro ⟨hc, hs⟩ x hx
    let U := e '' (extChartAt I x).target
    have hsub : (e ∘ extChartAt I x) '' (s ∩ (extChartAt I x).source) ⊆ U := by
      rintro _ ⟨y, ⟨-, hy⟩, rfl⟩
      exact mem_image_of_mem e ((extChartAt I x).map_source hy)
    refine ⟨U, e.toHomeomorph.isOpenMap _ (isOpen_extChartAt_target x),
      mem_image_of_mem e (mem_extChartAt_target x), Subset.rfl, ?_⟩
    rw [inter_eq_right.mpr hsub, extChartAt_source]
    exact (analyticOnSubmanifold_comp_extend_symm_iff (chart_mem_maximalAtlas x)
      inter_subset_right).mpr ⟨hc.mono inter_subset_left, (hs ⟨x, hx⟩).inter
        (chartAt H x).open_source⟩

/-- On an analytic submanifold of a manifold, reading the map in source charts is
equivalent to `C^ω` regularity within the submanifold. -/
theorem IsMAnalyticSubmanifold.chartwiseAnalyticOn_iff_contMDiffOn
    (hs : IsMAnalyticSubmanifold I e d s) :
    ChartwiseAnalyticOn I e d f s ↔ ContMDiffOn I 𝓘(𝕜, F) ω f s := by
  rw [TauCeti.chartwiseAnalyticOn_iff_contMDiffOn, min_eq_left hs.le]
  exact and_iff_left (fun _ ↦ hs)

/-- A map analytic in source charts is `C^ω` within its domain. -/
theorem ChartwiseAnalyticOn.contMDiffOn (hf : ChartwiseAnalyticOn I e d f s) :
    ContMDiffOn I 𝓘(𝕜, F) ω f s :=
  (chartwiseAnalyticOn_iff_contMDiffOn.mp hf).1

/-- Any maximal-atlas chart containing the domain suffices to test analyticity. -/
theorem chartwiseAnalyticOn_iff_of_mem_maximalAtlas (hφ : φ ∈ maximalAtlas I ω M)
    (hs : s ⊆ φ.source) :
    ChartwiseAnalyticOn I e d f s ↔
      AnalyticOnSubmanifold d (f ∘ (φ.extend I).symm ∘ e.symm) ((e ∘ φ.extend I) '' s) := by
  rw [chartwiseAnalyticOn_iff_contMDiffOn, analyticOnSubmanifold_comp_extend_symm_iff hφ hs]

/-- The chart expression is analytic on the entire part of the domain in any chart of
the maximal atlas. -/
theorem ChartwiseAnalyticOn.analyticOnSubmanifold_comp_extend_symm
    (hf : ChartwiseAnalyticOn I e d f s)
    (hφ : φ ∈ maximalAtlas I ω M) :
    AnalyticOnSubmanifold d (f ∘ (φ.extend I).symm ∘ e.symm)
      ((e ∘ φ.extend I) '' (s ∩ φ.source)) :=
  (chartwiseAnalyticOn_iff_of_mem_maximalAtlas hφ inter_subset_right).mp (hf.inter φ.open_source)

/-- One source chart per point suffices. The open patch can be chosen independently of
the chart, as long as it lies in the chart source. -/
theorem chartwiseAnalyticOn_iff_exists_mem_maximalAtlas :
    ChartwiseAnalyticOn I e d f s ↔
      ∀ x ∈ s, ∃ φ ∈ maximalAtlas I ω M, ∃ V, IsOpen V ∧ x ∈ V ∧ V ⊆ φ.source ∧
        AnalyticOnSubmanifold d (f ∘ (φ.extend I).symm ∘ e.symm)
          ((e ∘ φ.extend I) '' (s ∩ V)) := by
  constructor
  · intro hf x _
    exact ⟨chartAt H x, chart_mem_maximalAtlas x, _, (chartAt H x).open_source,
      mem_chart_source H x, Subset.rfl,
      hf.analyticOnSubmanifold_comp_extend_symm (chart_mem_maximalAtlas x)⟩
  · intro h
    have hloc (x) (hx : x ∈ s) :
        ∃ V, IsOpen V ∧ x ∈ V ∧ ChartwiseAnalyticOn I e d f (s ∩ V) := by
      obtain ⟨ψ, hψ, V, hV, hxV, hv, ha⟩ := h x hx
      exact ⟨V, hV, hxV, (chartwiseAnalyticOn_iff_of_mem_maximalAtlas hψ
        (inter_subset_right.trans hv)).mpr ha⟩
    refine chartwiseAnalyticOn_iff_contMDiffOn.mpr
      ⟨contMDiffOn_of_locally_contMDiffOn fun x hx ↦ ?_,
        fun hne ↦ isMAnalyticSubmanifold_of_locally_isMAnalyticSubmanifold hne fun x hx ↦ ?_⟩
    · obtain ⟨V, hV, hxV, ha⟩ := hloc x hx
      exact ⟨V, hV, hxV, ha.contMDiffOn⟩
    · obtain ⟨V, hV, hxV, ha⟩ := hloc x hx
      exact ⟨V, hV, hxV, (chartwiseAnalyticOn_iff_contMDiffOn.mp ha).2 ⟨x, hx, hxV⟩⟩

/-- In the identity coordinates of the model space, the source chart test reduces to
analyticity in straightening charts. -/
@[simp]
theorem chartwiseAnalyticOn_model_refl_iff {f : (Fin n → 𝕜) → F} {s : Set (Fin n → 𝕜)} :
    ChartwiseAnalyticOn 𝓘(𝕜, Fin n → 𝕜) (ContinuousLinearEquiv.refl 𝕜 _) d f s ↔
      AnalyticOnSubmanifold d f s := by
  rw [chartwiseAnalyticOn_iff_contMDiffOn, contMDiffOn_iff_contDiffOn,
    analyticOnSubmanifold_iff_contDiffOn, isMAnalyticSubmanifold_model_refl_iff]

end Out

/-- The identity theorem on a preconnected analytic submanifold. Agreement is only required
on a relative neighbourhood of a point of the submanifold. -/
theorem AnalyticOnSubmanifold.eqOn_of_preconnected_of_eventuallyEq [LocallyConnectedSpace 𝕜]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : (Fin n → 𝕜) → F}
    {S : Set (Fin n → 𝕜)} {x : Fin n → 𝕜} (hf : AnalyticOnSubmanifold d f S)
    (hg : AnalyticOnSubmanifold d g S) (hS : IsPreconnected S) (hx : x ∈ S)
    (he : f =ᶠ[𝓝[S] x] g) : EqOn f g S := by
  have := isPreconnected_iff_preconnectedSpace.mp hS
  obtain ⟨charts, hM, hval⟩ := (isMAnalyticSubmanifold_model_refl_iff.mpr
    (hf.isAnalyticSubmanifold ⟨x, hx⟩)).exists_isManifold
  rw [nhdsWithin_eq_map_subtypeVal hx, Filter.eventuallyEq_map] at he
  have h := ((contMDiffOn_iff_contDiffOn.mpr hf.contDiffOn).comp_contMDiff hval
    Subtype.property).eq_of_eventuallyEq
      ((contMDiffOn_iff_contDiffOn.mpr hg.contDiffOn).comp_contMDiff hval Subtype.property) he
  exact fun y hy ↦ congrFun h ⟨y, hy⟩

end TauCeti

namespace Diffeomorph

open TauCeti

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
  {H : Type*} [TopologicalSpace H] {H' : Type*} [TopologicalSpace H']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ω M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ω N]
  {n n' m d : ℕ}

/-- Postcomposition with an analytic diffeomorphism preserves and reflects analyticity
into a manifold, with arbitrary linear coordinates on either side. -/
theorem analyticOnSubmanifoldInto_comp_iff (Φ : M ≃ₘ^ω⟮I, J⟯ N)
    (e : E ≃L[𝕜] Fin n → 𝕜) {e' : E' ≃L[𝕜] Fin n' → 𝕜}
    {f : (Fin m → 𝕜) → M} {S : Set (Fin m → 𝕜)} :
    AnalyticOnSubmanifoldInto J e' d (Φ ∘ f) S ↔ AnalyticOnSubmanifoldInto I e d f S := by
  rw [analyticOnSubmanifoldInto_iff_contMDiffOn, analyticOnSubmanifoldInto_iff_contMDiffOn,
    Φ.contMDiffOn_diffeomorph_comp_iff le_rfl]

/-- Transporting an analytic submanifold and a map on it along an analytic diffeomorphism
preserves and reflects analyticity in source charts. -/
theorem chartwiseAnalyticOn_comp_symm_image_iff [I.Boundaryless] [J.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] (Φ : M ≃ₘ^ω⟮I, J⟯ N)
    (e : E ≃L[𝕜] Fin n → 𝕜) {e' : E' ≃L[𝕜] Fin n' → 𝕜} {f : M → F} {s : Set M} :
    ChartwiseAnalyticOn J e' d (f ∘ Φ.symm) (Φ '' s) ↔ ChartwiseAnalyticOn I e d f s := by
  rw [chartwiseAnalyticOn_iff_contMDiffOn, chartwiseAnalyticOn_iff_contMDiffOn,
    Φ.symm.contMDiffOn_comp_diffeomorph_iff le_rfl, ← Φ.symm.image_eq_preimage_symm,
    Φ.symm_image_image, image_nonempty, Φ.isMAnalyticSubmanifold_image_iff e]
  refine and_congr_right' (forall_congr' fun hne ↦ ?_)
  obtain ⟨x, -⟩ := hne
  rw [← (Φ.isLocalDiffeomorph x).eq_of_linearEquiv_fin (by simp) e.toLinearEquiv e'.toLinearEquiv]

end Diffeomorph
