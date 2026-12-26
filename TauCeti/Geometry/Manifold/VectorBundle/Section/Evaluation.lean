/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.FiniteAtlas
import TauCeti.Analysis.Calculus.ContDiff.OperatorFamily
import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.FiniteAtlas
import TauCeti.Geometry.Manifold.ExtChartAt.LocallyCompact
import TauCeti.Geometry.Manifold.VectorBundle.Section.FrameCover

/-!
# Evaluation on Banach spaces of `C^k` sections is `C^k`

Let `V` be a smooth vector bundle with model fibre `F` over a boundaryless manifold `M` modelled
on a locally compact space over `ℝ` or `ℂ`. Let `T : N → Cₛ^k⟮I; F, V⟯` be a linear map from a
normed space which is bounded into every compact chart-frame `C^k` seminorm: in any smooth
trivialization and on any compact subset of a chart target, the coordinate derivatives through
order `k` of the frame coefficients of `T a` are bounded by a fixed multiple of `‖a‖`. This file
proves that the map `(a, x) ↦ T a x`, with values in the total space of `V`, is `C^k` on `N × M`
(`ContMDiffSection.contMDiff_totalSpace_eval_of_chartCkSeminorm_le`). This holds in particular
when `T` is continuous for the compact derivative topology `ContMDiffSection.frameTopology` of a
covering system of smooth frames (`ContMDiffSection.contMDiff_totalSpace_eval_of_continuous`).

Near a point `x₀`, this map is read in the trivialization `e` of `V` at `x₀` and the chart of `M`
at `x₀`: its fibre component is `(a, w) ↦ e (T a (φ⁻¹ w))`, where `φ` is the extended chart. For
each `w` in the chart target this is a continuous linear function of `a`. Its derivatives in `w`
of order at most `k` are bounded near each point of the chart target by a compact chart-frame
`C^k` seminorm of `T a`, hence by a multiple of `‖a‖`. The joint regularity theorem for pointwise
smooth families of operators, `TauCeti.contDiffOn_apply_of_forall_norm_iteratedFDeriv_le`, then
gives joint `C^k` regularity in the chart
(`ContMDiffSection.contDiffOn_frameCoordinates_extChartAt_symm_of_chartCkSeminorm_le`). For the
frame topology, every compact chart-frame seminorm is continuous
(`ContMDiffSection.continuous_chartCkSeminorm_of_cover`), so a continuous `T` is bounded into it.

The main case is the evaluation map `(s, x) ↦ s x` on the Banach space of `C^k` sections with the
norm of a finite chart-frame atlas whose compact pieces have relative interiors covering `M`
(`ContMDiffSection.finiteAtlasNormedAddCommGroup`), whose topology is the frame topology
(`ContMDiffSection.contMDiff_totalSpace_eval_finiteAtlas`). It is the bundle version of
`ContMDiffMap.contMDiff_eval_finiteAtlas` for vector-valued maps. On a noncompact manifold there is
no such norm, but continuous linear maps from Banach spaces still give jointly `C^k` families, and
the sections supported in a fixed compact set form such a Banach space.

Joint regularity of evaluation is what makes universal constructions over spaces of `C^k` sections
smooth. For the tangent bundle, it says that the family of all `C^k` vector fields, parametrized by
the Banach space of `C^k` vector fields, is jointly `C^k`, which is the hypothesis of the parametric
results on flows of families of vector fields.

## Main results

* `ContMDiffSection.contDiffOn_frameCoordinates_extChartAt_symm_of_chartCkSeminorm_le`: in a chart
  and a smooth trivialization, the frame coefficients `(a, w) ↦ e (T a (φ⁻¹ w))` are jointly `C^k`
  when `T` is bounded into every compact chart-frame `C^k` seminorm.
* `ContMDiffSection.contMDiff_totalSpace_eval_of_chartCkSeminorm_le`: for such `T`,
  `(a, x) ↦ T a x` is `C^k`.
* `ContMDiffSection.contDiffOn_frameCoordinates_extChartAt_symm_of_continuous`: in a chart and a
  smooth trivialization, the frame coefficients `(a, w) ↦ e (T a (φ⁻¹ w))` are jointly `C^k`.
* `ContMDiffSection.contMDiff_totalSpace_eval_of_continuous`: `(a, x) ↦ T a x` is `C^k`.
* `ContMDiffSection.contDiffOn_frameCoordinates_extChartAt_symm_finiteAtlas`: in a chart and a
  smooth trivialization, the frame coefficients `(s, w) ↦ e (s (φ⁻¹ w))` are jointly `C^k`.
* `ContMDiffSection.contMDiff_totalSpace_eval_finiteAtlas`: evaluation is `C^k` for the
  finite-atlas `C^k` norm.

## References

* R. Abraham and J. Robbin, *Transversal mappings and flows*, W. A. Benjamin, 1967, Chapter II
  (the evaluation map of a space of `C^k` sections is `C^k`).
-/

public section

noncomputable section

open Bundle Set Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace ContMDiffSection

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)]
  [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]
  [IsRCLikeNormedField 𝕜] [I.Boundaryless] [LocallyCompactSpace E]
  (k : ℕ) [ContMDiffVectorBundle k F V I] [IsManifold I k M]

section Bounded

variable {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N] (T : N →ₗ[𝕜] Cₛ^k⟮I; F, V⟯)
  (hT : ∀ (e' : Trivialization F (π F V)) [MemTrivializationAtlas e'] {U' : Opens M}
    (hU' : (U' : Set M) ⊆ e'.baseSet) (x : U') (L : Compacts (extChartAt I x).target),
    ∃ C, ∀ a, e'.chartCkSeminorm hU' x L k le_rfl (T a) ≤ C * ‖a‖)
include hT

/-- **Frame coefficients are jointly `C^k` in charts.** Let `T : N → Cₛ^k⟮I; F, V⟯` be a linear
map from a normed space, bounded into every compact chart-frame `C^k` seminorm. For any smooth
trivialization `e'` on an open set `U'` and any point `x` of `U'`, the frame coefficients
`(a, w) ↦ e' (T a (φ⁻¹ w))`, read in the extended chart `φ` of `U'` at `x`, are `C^k` on the
product of `N` with the chart target. -/
theorem contDiffOn_frameCoordinates_extChartAt_symm_of_chartCkSeminorm_le
    (e' : Trivialization F (π F V)) [MemTrivializationAtlas e'] {U' : Opens M}
    (hU' : (U' : Set M) ⊆ e'.baseSet) (x : U') :
    ContDiffOn 𝕜 k (fun p : N × E ↦ e'.frameCoordinates hU' (T p.1) ((extChartAt I x).symm p.2))
      (univ ×ˢ (extChartAt I x).target) := by
  classical
  set φ := extChartAt I x
  have hφt : IsOpen φ.target := isOpen_extChartAt_target x
  -- Evaluation of the frame coefficients at the points of the chart, as linear maps.
  let L (w : E) : N →ₗ[𝕜] F :=
    { toFun := fun a ↦ e'.frameCoordinates hU' (T a) (φ.symm w)
      map_add' := fun a b ↦ by simp only [map_add, ContMDiffMap.coe_add, Pi.add_apply]
      map_smul' := fun c a ↦ by
        simp only [map_smul, ContMDiffMap.coe_smul, Pi.smul_apply, RingHom.id_apply] }
  -- Their derivatives in the chart are bounded near each point by a compact chart seminorm of
  -- `T a`, hence by a multiple of `‖a‖`.
  have hbd (m : ℕ) (hm : m ≤ k) (w₀ : E) (hw₀ : w₀ ∈ φ.target) : ∃ C, ∀ᶠ z in 𝓝 w₀,
      ∀ a : N, ‖iteratedFDeriv 𝕜 m (fun w ↦ L w a) z‖ ≤ C * ‖a‖ := by
    obtain ⟨K, hK⟩ :=
      ContMDiffMap.exists_norm_iteratedFDeriv_extChartAt_symm_le_chartCkSeminorm (F := F) x hw₀ k
        le_rfl hm
    obtain ⟨C, hC⟩ := hT e' hU' x K
    refine ⟨C, hK.mono fun z hz a ↦ (hz (e'.frameCoordinates hU' (T a))).trans ?_⟩
    exact (e'.chartCkSeminorm_apply hU' x K k le_rfl (T a)).symm.trans_le (hC a)
  -- On the chart target they are continuous; outside it, replace them by `0`.
  let Φ (w : E) : N →L[𝕜] F :=
    if hw : w ∈ φ.target then
      (L w).mkContinuousOfExistsBound <| (hbd 0 (Nat.zero_le k) w hw).imp fun C hC a ↦ by
        simpa only [norm_iteratedFDeriv_zero] using hC.self_of_nhds a
    else 0
  have hΦ (w : E) (hw : w ∈ φ.target) (a : N) : Φ w a = L w a := by
    simp only [Φ, hw, dite_true, LinearMap.mkContinuousOfExistsBound_apply]
  have hbdΦ : ∀ m ≤ k, ∀ w₀ ∈ φ.target, ∃ C, ∀ᶠ z in 𝓝 w₀, ∀ a : N,
      ‖iteratedFDeriv 𝕜 m (fun w ↦ Φ w a) z‖ ≤ C * ‖a‖ := fun m hm w₀ hw₀ ↦ by
    obtain ⟨C, hC⟩ := hbd m hm w₀ hw₀
    refine ⟨C, ?_⟩
    filter_upwards [hC, hφt.mem_nhds hw₀] with z hz hzt a
    have hΦL : (fun w ↦ Φ w a) =ᶠ[𝓝 z] fun w ↦ L w a := by
      filter_upwards [hφt.mem_nhds hzt] with w hw using hΦ w hw a
    rw [(hΦL.iteratedFDeriv 𝕜 m).self_of_nhds]
    exact hz a
  have hsmooth (a : N) : ContDiffOn 𝕜 k (fun w ↦ Φ w a) φ.target :=
    (((e'.frameCoordinates hU' (T a)).contMDiff.comp_contMDiffOn
      (contMDiffOn_extChartAt_symm x)).contDiffOn).congr fun w hw ↦ hΦ w hw a
  exact (TauCeti.contDiffOn_apply_of_forall_norm_iteratedFDeriv_le hφt hsmooth hbdΦ).congr
    fun p hp ↦ (hΦ p.2 hp.2 p.1).symm

/-- **Evaluation of a bounded linear family of sections is `C^k`.** Let `V` be a smooth vector
bundle over a boundaryless manifold `M` modelled on a locally compact space, and let
`T : N → Cₛ^k⟮I; F, V⟯` be a linear map from a normed space, bounded into every compact
chart-frame `C^k` seminorm. Then `(a, x) ↦ T a x`, with values in the total space of `V`, is
`C^k` on `N × M`. -/
theorem contMDiff_totalSpace_eval_of_chartCkSeminorm_le :
    ContMDiff (𝓘(𝕜, N).prod I) (I.prod 𝓘(𝕜, F)) k
      (fun p : N × M ↦ TotalSpace.mk' F p.2 (T p.1 p.2)) := by
  rintro ⟨a₀, x₀⟩
  rw [contMDiffAt_totalSpace_iff]
  refine ⟨contMDiffAt_snd, ?_⟩
  -- Read the fibre component in the trivialization at `x₀`, on its base set `U'`.
  set e₀ := trivializationAt F V x₀
  let U' : Opens M := ⟨e₀.baseSet, e₀.open_baseSet⟩
  let x' : U' := ⟨x₀, mem_baseSet_trivializationAt F V x₀⟩
  set φ := extChartAt I x'
  have hx₀t : extChartAt I x₀ x₀ ∈ φ.target := by
    have h := mem_extChartAt_target (I := I) x'
    rwa [TopologicalSpace.Opens.extChartAt_apply] at h
  have hG : ContMDiffAt 𝓘(𝕜, N × E) 𝓘(𝕜, F) k
      (fun p : N × E ↦ e₀.frameCoordinates subset_rfl (T p.1) (φ.symm p.2))
      (a₀, extChartAt I x₀ x₀) :=
    ((contDiffOn_frameCoordinates_extChartAt_symm_of_chartCkSeminorm_le k T hT e₀
      (U' := U') subset_rfl x').contDiffAt ((isOpen_univ.prod
        (isOpen_extChartAt_target x')).mem_nhds ⟨mem_univ a₀, hx₀t⟩)).contMDiffAt
  -- Near `(a₀, x₀)`, the fibre component is the composite of `(a, x) ↦ (a, φ x)` and `hG`.
  have hsnd : ContMDiffAt (𝓘(𝕜, N).prod I) 𝓘(𝕜, E) k
      (fun p : N × M ↦ extChartAt I x₀ p.2) (a₀, x₀) :=
    contMDiffAt_extChartAt.comp (a₀, x₀) contMDiffAt_snd
  refine (hG.comp (a₀, x₀) (contMDiffAt_fst.prodMk_space hsnd)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_univ.prod ((isOpen_extChartAt_source (I := I) x₀).inter
    e₀.open_baseSet)).mem_nhds
      ⟨mem_univ a₀, mem_extChartAt_source (I := I) x₀, mem_baseSet_trivializationAt F V x₀⟩]
    with p hp
  have hpt : extChartAt I x₀ p.2 ∈ φ.target := by
    rw [TopologicalSpace.Opens.extChartAt_target_eq]
    refine ⟨(extChartAt I x₀).map_source hp.2.1, ?_⟩
    rw [mem_preimage, (extChartAt I x₀).left_inv hp.2.1]
    exact hp.2.2
  have hsymm : (φ.symm (extChartAt I x₀ p.2) : M) = p.2 := by
    rw [TopologicalSpace.Opens.coe_extChartAt_symm_apply U' x' hpt]
    exact (extChartAt I x₀).left_inv hp.2.1
  simp only [Function.comp_apply, Trivialization.frameCoordinates_apply]
  exact congrArg (fun y ↦ (e₀ ⟨y, T p.1 y⟩).2) hsymm.symm

end Bounded

section FrameTopology

variable {ι : Type*} (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet) (hcover : ∀ y : M, ∃ i, y ∈ U i)
  {N : Type*} [NormedAddCommGroup N] [NormedSpace 𝕜 N] (T : N →ₗ[𝕜] Cₛ^k⟮I; F, V⟯)

omit [IsRCLikeNormedField 𝕜] [I.Boundaryless] in
include hcover in
/-- A linear map into the `C^k` sections that is continuous for the compact derivative topology
of a covering frame system is bounded into every compact chart-frame `C^k` seminorm. -/
private theorem exists_chartCkSeminorm_comp_le_of_continuous
    (hT : letI := frameTopology (I := I) (n := k) e U hU; Continuous T)
    (e' : Trivialization F (π F V)) [MemTrivializationAtlas e'] {U' : Opens M}
    (hU' : (U' : Set M) ⊆ e'.baseSet) (x : U') (L : Compacts (extChartAt I x).target) :
    ∃ C, ∀ a, e'.chartCkSeminorm hU' x L k le_rfl (T a) ≤ C * ‖a‖ := by
  let := frameTopology (I := I) (n := k) e U hU
  obtain ⟨C, -, hC⟩ := Seminorm.bound_of_continuous_normedSpace
    ((e'.chartCkSeminorm hU' x L k le_rfl).comp T)
    ((continuous_chartCkSeminorm_of_cover e U hU hcover e' hU' x L k le_rfl).comp hT)
  exact ⟨C, hC⟩

include hcover in
/-- **Frame coefficients of a continuous linear family are jointly `C^k` in charts.** Let
`T : N → Cₛ^k⟮I; F, V⟯` be a linear map from a normed space, continuous for the compact
derivative topology `ContMDiffSection.frameTopology` of a covering frame system. For any smooth
trivialization `e'` on an open set `U'` and any point `x` of `U'`, the frame coefficients
`(a, w) ↦ e' (T a (φ⁻¹ w))`, read in the extended chart `φ` of `U'` at `x`, are `C^k` on the
product of `N` with the chart target. -/
theorem contDiffOn_frameCoordinates_extChartAt_symm_of_continuous
    (hT : letI := frameTopology (I := I) (n := k) e U hU; Continuous T)
    (e' : Trivialization F (π F V)) [MemTrivializationAtlas e'] {U' : Opens M}
    (hU' : (U' : Set M) ⊆ e'.baseSet) (x : U') :
    ContDiffOn 𝕜 k (fun p : N × E ↦ e'.frameCoordinates hU' (T p.1) ((extChartAt I x).symm p.2))
      (univ ×ˢ (extChartAt I x).target) :=
  contDiffOn_frameCoordinates_extChartAt_symm_of_chartCkSeminorm_le k T
    (fun _ _ _ hU' x L ↦
      exists_chartCkSeminorm_comp_le_of_continuous k e U hU hcover T hT _ hU' x L) e' hU' x

include hcover in
/-- **Evaluation of a continuous linear family of sections is `C^k`.** Let `V` be a smooth vector
bundle over a boundaryless manifold `M` modelled on a locally compact space, and let
`T : N → Cₛ^k⟮I; F, V⟯` be a linear map from a normed space, continuous for the compact
derivative topology `ContMDiffSection.frameTopology` of a covering frame system. Then
`(a, x) ↦ T a x`, with values in the total space of `V`, is `C^k` on `N × M`. -/
theorem contMDiff_totalSpace_eval_of_continuous
    (hT : letI := frameTopology (I := I) (n := k) e U hU; Continuous T) :
    ContMDiff (𝓘(𝕜, N).prod I) (I.prod 𝓘(𝕜, F)) k
      (fun p : N × M ↦ TotalSpace.mk' F p.2 (T p.1 p.2)) :=
  contMDiff_totalSpace_eval_of_chartCkSeminorm_le k T
    fun _ _ _ hU' x L ↦ exists_chartCkSeminorm_comp_le_of_continuous k e U hU hcover T hT _ hU' x L

end FrameTopology

section FiniteAtlas

variable {ι : Type*} [Fintype ι]
  (e : ι → Trivialization F (π F V)) [∀ i, MemTrivializationAtlas (e i)]
  (U : ι → Opens M) (hU : ∀ i, (U i : Set M) ⊆ (e i).baseSet)
  {c : ∀ i, U i} {K : ∀ i, Compacts (extChartAt I (c i)).target}
  (hK : ∀ y : M, ∃ i, ∃ hyU : y ∈ U i,
    ∃ hy : (⟨y, hyU⟩ : U i) ∈ (extChartAt I (c i)).source,
      (⟨extChartAt I (c i) ⟨y, hyU⟩, (extChartAt I (c i)).map_source hy⟩ :
        (extChartAt I (c i)).target) ∈ interior (K i : Set (extChartAt I (c i)).target))

omit [LocallyCompactSpace E] in
include hK in
/-- **Frame coefficients are jointly `C^k` in charts.** Give the `C^k` sections of `V` the norm of
a finite chart-frame atlas whose compact pieces have relative interiors covering `M`. For any smooth
trivialization `e'` on an open set `U'` and any point `x` of `U'`, the frame coefficients
`(s, w) ↦ e' (s (φ⁻¹ w))` of sections, read in the extended chart `φ` of `U'` at `x`, are `C^k` on
the product of this normed space with the chart target. -/
theorem contDiffOn_frameCoordinates_extChartAt_symm_finiteAtlas
    (e' : Trivialization F (π F V)) [MemTrivializationAtlas e'] {U' : Opens M}
    (hU' : (U' : Set M) ⊆ e'.baseSet) (x : U') :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hK
    letI := finiteAtlasNormedSpace (𝕜 := 𝕜) k e U hU hK
    ContDiffOn 𝕜 k
      (fun p : Cₛ^k⟮I; F, V⟯ × E ↦ e'.frameCoordinates hU' p.1 ((extChartAt I x).symm p.2))
      (univ ×ˢ (extChartAt I x).target) := by
  have : Nonempty M := ⟨x⟩
  have : LocallyCompactSpace E := I.locallyCompactSpace_of_extChartAt_interior_cover hK
  let := finiteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := 𝕜) k e U hU hK
  -- The norm topology is the frame topology of the atlas, so the identity is continuous.
  exact contDiffOn_frameCoordinates_extChartAt_symm_of_continuous (N := Cₛ^k⟮I; F, V⟯) k e U hU
    (fun y ↦ (hK y).imp fun _ h ↦ h.1) (LinearMap.id : Cₛ^k⟮I; F, V⟯ →ₗ[𝕜] Cₛ^k⟮I; F, V⟯)
    (continuous_id_iff_le.2
      (topologicalSpace_finiteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hK).le) e' hU' x

omit [LocallyCompactSpace E] in
include hK in
/-- **Evaluation is `C^k`.** Let `V` be a smooth vector bundle over a boundaryless manifold `M`, and
give the `C^k` sections of `V` the norm of a finite chart-frame atlas whose compact pieces have
relative interiors covering `M`. Then the evaluation map `(s, x) ↦ s x`, with values in the total
space of `V`, is `C^k` on the product of this normed space with `M`. -/
theorem contMDiff_totalSpace_eval_finiteAtlas :
    letI := finiteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hK
    letI := finiteAtlasNormedSpace (𝕜 := 𝕜) k e U hU hK
    ContMDiff (𝓘(𝕜, Cₛ^k⟮I; F, V⟯).prod I) (I.prod 𝓘(𝕜, F)) k
      (fun p : Cₛ^k⟮I; F, V⟯ × M ↦ TotalSpace.mk' F p.2 (p.1 p.2)) := by
  cases isEmpty_or_nonempty M
  · exact fun p ↦ isEmptyElim p.2
  have : LocallyCompactSpace E := I.locallyCompactSpace_of_extChartAt_interior_cover hK
  let := finiteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hK
  let := finiteAtlasNormedSpace (𝕜 := 𝕜) k e U hU hK
  -- The norm topology is the frame topology of the atlas, so the identity is continuous.
  exact contMDiff_totalSpace_eval_of_continuous (N := Cₛ^k⟮I; F, V⟯) k e U hU
    (fun y ↦ (hK y).imp fun _ h ↦ h.1) (LinearMap.id : Cₛ^k⟮I; F, V⟯ →ₗ[𝕜] Cₛ^k⟮I; F, V⟯)
    (continuous_id_iff_le.2
      (topologicalSpace_finiteAtlasNormedAddCommGroup (𝕜 := 𝕜) k e U hU hK).le)

end FiniteAtlas

end ContMDiffSection
