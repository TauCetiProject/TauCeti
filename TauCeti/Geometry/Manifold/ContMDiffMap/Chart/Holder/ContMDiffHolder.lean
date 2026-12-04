/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Holder.Atlas
public import TauCeti.Geometry.Manifold.ContMDiff.Holder
import TauCeti.Geometry.Manifold.ExtChartAt.WrittenInModelSpace

/-!
# The finite-atlas Hölder space is the space of `C^{k,α}` maps

Let `A` be a compact chart atlas of a boundaryless `C^{k+1}` manifold `M` modelled on a real
normed space, and `α ≤ 1`. A vector-valued `C^k` map has `α`-Hölder `k`th
coordinate derivatives on the pieces of `A` exactly when it is `C^{k,α}` in the sense of
`TauCeti.ContMDiffHolder`, which asks for a Hölder bound on a small relative ball around each point
in its preferred chart (`TauCeti.CompactChartAtlas.forall_memChartHolder_iff_contMDiffHolder`). So
the set `A.CkHolderSpace k α F` does not depend on `A` and is the set of `C^{k,α}` maps
(`TauCeti.CompactChartAtlas.CkHolderSpace.contMDiffHolder`,
`TauCeti.CompactChartAtlas.CkHolderSpace.ofContMDiffHolder`).

On a relative ball inside the chart target, derivatives within the ball are derivatives within the
target, so the two definitions compare the same derivative fields
(`ContMDiffMap.contMDiffHolderAt_of_holderOnWith_chartIteratedFDeriv`,
`TauCeti.ContMDiffHolderAt.exists_memChartHolder_ball`). From the pieces to the balls,
`ContMDiffMap.MemChartHolder.of_cover` gives Hölder bounds in the chart at each point on compact
sets; back from the balls, the balls around all points have relative interiors covering `M`. If
`M` is nonempty, a piece of `A` is a compact neighbourhood in the model space, which is therefore
finite-dimensional, so the relative closed balls in the charts are compact.
-/

public section

open Set Filter Topology
open scoped Manifold NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {k : ℕ} {α : ℝ≥0}

namespace TauCeti

/-- On a relative ball inside a set `T` of the model range, derivatives within the ball are
derivatives within `T`. -/
private theorem iteratedFDerivWithin_range_inter_ball_eq {g : E → F} {T : Set E}
    (hT : T ⊆ range I) {z₀ z : E} {r : ℝ} (hsub : range I ∩ Metric.ball z₀ r ⊆ T)
    (hz : z ∈ Metric.ball z₀ r) :
    iteratedFDerivWithin ℝ k g (range I ∩ Metric.ball z₀ r) z =
      iteratedFDerivWithin ℝ k g T z := by
  have h : range I ∩ Metric.ball z₀ r = T ∩ Metric.ball z₀ r :=
    Subset.antisymm (fun w hw ↦ ⟨hsub hw, hw.2⟩) fun w hw ↦ ⟨hT hw.1, hw.2⟩
  rw [h, iteratedFDerivWithin_inter_open Metric.isOpen_ball hz]

end TauCeti

namespace ContMDiffMap

variable [IsManifold I k M]

/-- A `C^k` map whose `k`th coordinate derivative in the chart at `x` is `α`-Hölder on a relative
ball around `extChartAt I x x` inside the chart target is `C^{k,α}` at `x`. -/
theorem contMDiffHolderAt_of_holderOnWith_chartIteratedFDeriv (f : C^k⟮I, M; 𝓘(ℝ, F), F⟯)
    (x : M) {r : ℝ} (hr : 0 < r)
    (hsub : range I ∩ Metric.ball (extChartAt I x x) r ⊆ (extChartAt I x).target) {C : ℝ≥0}
    (hH : HolderOnWith C α (chartIteratedFDeriv f x k le_rfl)
      {z | (z : E) ∈ Metric.ball (extChartAt I x x) r}) :
    TauCeti.ContMDiffHolderAt I 𝓘(ℝ, F) k α f x := by
  have hT : (extChartAt I x).target ⊆ range I := extChartAt_target_subset_range x
  refine TauCeti.contMDiffHolderAt_iff.2 ⟨f.contMDiff.continuous.continuousAt, r, hr, C,
    fun z hz ↦ ⟨hsub hz, by simp⟩,
    ((f.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn).mono hsub,
    fun z hz w hw ↦ ?_⟩
  rw [TauCeti.iteratedFDerivWithin_range_inter_ball_eq hT hsub hz.2,
    TauCeti.iteratedFDerivWithin_range_inter_ball_eq hT hsub hw.2]
  have h := hH ⟨z, hsub hz⟩ hz.2 ⟨w, hsub hw⟩ hw.2
  rw [chartIteratedFDeriv_self_target_apply, chartIteratedFDeriv_self_target_apply] at h
  rwa [TauCeti.writtenInExtChartAt_modelWithCornersSelf]

end ContMDiffMap

namespace TauCeti

variable [IsManifold I k M]

/-- A `C^k` map that is `C^{k,α}` at `x` has `α`-Hölder `k`th coordinate derivative in the chart
at `x` on a relative ball around `extChartAt I x x` inside the chart target. -/
theorem ContMDiffHolderAt.exists_memChartHolder_ball {f : C^k⟮I, M; 𝓘(ℝ, F), F⟯} {x : M}
    (hf : ContMDiffHolderAt I 𝓘(ℝ, F) k α f x) :
    ∃ r > 0, range I ∩ Metric.ball (extChartAt I x x) r ⊆ (extChartAt I x).target ∧
      ContMDiffMap.MemChartHolder x {z | (z : E) ∈ Metric.ball (extChartAt I x x) r} k le_rfl α
        f := by
  obtain ⟨-, r, hr, C, hdom, -, hH⟩ := contMDiffHolderAt_iff.1 hf
  have hsub : range I ∩ Metric.ball (extChartAt I x x) r ⊆ (extChartAt I x).target :=
    fun z hz ↦ (hdom hz).1
  have hT : (extChartAt I x).target ⊆ range I := extChartAt_target_subset_range x
  refine ⟨r, hr, hsub, .of_holderOnWith (C := C) fun z hz w hw ↦ ?_⟩
  have h := hH z ⟨hT z.property, hz⟩ w ⟨hT w.property, hw⟩
  rw [iteratedFDerivWithin_range_inter_ball_eq hT hsub hz,
    iteratedFDerivWithin_range_inter_ball_eq hT hsub hw,
    writtenInExtChartAt_modelWithCornersSelf] at h
  rwa [ContMDiffMap.chartIteratedFDeriv_self_target_apply,
    ContMDiffMap.chartIteratedFDeriv_self_target_apply]

namespace CompactChartAtlas

variable [I.Boundaryless] [IsManifold I (k + 1) M]

/-- **The pieces of a compact chart atlas test `C^{k,α}` regularity.** For `α ≤ 1`, a `C^k` map
has `α`-Hölder `k`th coordinate derivatives on the pieces of a compact chart atlas exactly when it
is `C^{k,α}`. -/
theorem forall_memChartHolder_iff_contMDiffHolder (A : CompactChartAtlas I M) (hα : α ≤ 1)
    {f : C^k⟮I, M; 𝓘(ℝ, F), F⟯} :
    (∀ i, ContMDiffMap.MemChartHolder (A.center i) (A.piece i) k le_rfl α f) ↔
      ContMDiffHolder I 𝓘(ℝ, F) k α f := by
  constructor
  · intro h
    refine contMDiffHolder_iff.2 fun x ↦ ?_
    -- A piece is a compact neighbourhood in `E`, so `E` is finite-dimensional by Riesz's theorem.
    have : FiniteDimensional ℝ E := by
      obtain ⟨i, _, hxi⟩ := A.interior_cover x
      have hval := (isOpen_extChartAt_target (I := I) (A.center i)).isOpenEmbedding_subtypeVal
      have := ((A.piece i).isCompact.image continuous_subtypeVal)
        |>.locallyCompactSpace_of_mem_nhds_of_addGroup
          (hval.isOpenMap.image_mem_nhds (mem_interior_iff_mem_nhds.1 hxi))
      exact .of_locallyCompactSpace ℝ
    set z₀ := extChartAt I x x
    obtain ⟨ε, hε, hεT⟩ := Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := I) x)
    have hsub : range I ∩ Metric.closedBall z₀ (ε / 2) ⊆ (extChartAt I x).target :=
      fun z hz ↦ hεT ⟨Metric.closedBall_subset_ball (half_lt_self hε) hz.2, hz.1⟩
    set L : Set (extChartAt I x).target := {z | (z : E) ∈ Metric.closedBall z₀ (ε / 2)}
    have hL : IsCompact L := by
      rw [Subtype.isCompact_iff]
      convert (isCompact_closedBall z₀ (ε / 2)).inter_left I.isClosed_range using 1
      ext z
      exact ⟨fun ⟨w, hw, hwz⟩ ↦ hwz ▸ ⟨extChartAt_target_subset_range x w.property, hw⟩,
        fun hz ↦ ⟨⟨z, hsub hz⟩, hz.2, rfl⟩⟩
    obtain ⟨C, hC⟩ := ContMDiffMap.memChartHolder_iff.1
      (ContMDiffMap.MemChartHolder.of_cover hα A.interior_cover h x hL)
    have hC' := (HolderWith.restrict_iff (s := L)).1 hC
    exact ContMDiffMap.contMDiffHolderAt_of_holderOnWith_chartIteratedFDeriv f x (half_pos hε)
      ((inter_subset_inter_right _ Metric.ball_subset_closedBall).trans hsub)
      (C := C) fun z hz w hw ↦ hC' z (Metric.ball_subset_closedBall hz)
        w (Metric.ball_subset_closedBall hw)
  · intro h i
    choose r hr _ hmem using fun y ↦ (contMDiffHolder_iff.1 h y).exists_memChartHolder_ball
    refine ContMDiffMap.MemChartHolder.of_cover hα (c := id) (fun y ↦ ⟨y, mem_extChartAt_source y,
      ?_⟩) hmem _ (A.piece i).isCompact
    have hopen : IsOpen {z : (extChartAt I y).target |
        (z : E) ∈ Metric.ball (extChartAt I y y) (r y)} :=
      Metric.isOpen_ball.preimage continuous_subtypeVal
    rw [hopen.interior_eq]
    exact Metric.mem_ball_self (hr y)

namespace CkHolderSpace

/-- An element of the finite-atlas Hölder space `C^{k,α}(M, F)` is `C^{k,α}`, for `α ≤ 1`. -/
theorem contMDiffHolder {A : CompactChartAtlas I M} (hα : α ≤ 1) (f : A.CkHolderSpace k α F) :
    ContMDiffHolder I 𝓘(ℝ, F) k α f :=
  (forall_memChartHolder_iff_contMDiffHolder A hα).1 (memChartHolder f)

/-- A `C^{k,α}` map, for `α ≤ 1`, as an element of the finite-atlas Hölder space
`C^{k,α}(M, F)`. -/
noncomputable def ofContMDiffHolder (A : CompactChartAtlas I M) (hα : α ≤ 1)
    (f : C^k⟮I, M; 𝓘(ℝ, F), F⟯) (hf : ContMDiffHolder I 𝓘(ℝ, F) k α f) :
    A.CkHolderSpace k α F :=
  mk f ((forall_memChartHolder_iff_contMDiffHolder A hα).2 hf)

@[simp]
theorem coe_ofContMDiffHolder (A : CompactChartAtlas I M) (hα : α ≤ 1)
    (f : C^k⟮I, M; 𝓘(ℝ, F), F⟯) (hf : ContMDiffHolder I 𝓘(ℝ, F) k α f) :
    ⇑(ofContMDiffHolder A hα f hf) = f :=
  coe_mk _ _

end CkHolderSpace

end CompactChartAtlas

end TauCeti
