/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Section.CutoffFrame
public import TauCeti.Geometry.Manifold.VectorBundle.Section.Topology
import TauCeti.Geometry.Manifold.VectorBundle.Section.ChartLocalization

/-!
# Continuity of cut-off frame coefficients in a chart

Let `M` be a manifold modelled on `ℝⁿ` and `E → M` a smooth complex vector bundle. For a cutoff `ψ`
with compact support in the target of a chart `e`, a trivialization `t` of `E`, a smooth function
`ρ` supported in its base set and a linear functional `ℓ` on the model fibre, the cut-off frame
coefficient `ψ · (ρ ℓ(t u) ∘ e⁻¹)` of a smooth section `u` is a Schwartz function on `ℝⁿ`. It
depends continuously on `u` for the `C^∞` topology `ContMDiffSection.frameTopology` of any covering
family of smooth frames
(`Bundle.Trivialization.continuous_cutoffPushforwardSchwartz_cutoffFrameCoeff`). The proof reads
sections in the restriction of `e` to the base set of `t`, through the continuous chart localization
`Bundle.Trivialization.continuous_chartLocalization`.

## Main results

* `Bundle.Trivialization.continuous_cutoffPushforwardSchwartz_cutoffFrameCoeff`: the cut-off frame
  coefficients of a section in a chart depend continuously on it, as Schwartz functions.
-/

public section

open Bundle Set TopologicalSpace ContMDiffSection TauCeti
open scoped ContDiff Manifold Distributions SchwartzMap

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]

variable [T2Space M] [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]
  {ν : Type*} (f : ν → Trivialization V (π V E)) [∀ j, MemTrivializationAtlas (f j)]
  (U : ν → Opens M) (hU : ∀ j, (U j : Set M) ⊆ (f j).baseSet)

omit [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M] in
/-- For a cutoff `ψ` in a chart `e` and a function `ρ` supported in an open set `S`, the support of
`(ψ ∘ e) ρ` is mapped by `e` into a compact subset of `e (S)`, here the target of the restriction
of `e` to `S`. -/
private theorem exists_compacts_mapsTo_restrOpen {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    {S : Set M} (hS : IsOpen S) (hρ : tsupport ρ ⊆ S) :
    ∃ L : Compacts (CoordinateSpace n), (L : Set (CoordinateSpace n)) ⊆ (e.restrOpen S hS).target ∧
      MapsTo (e.restrOpen S hS) (tsupport (e.cutoffPullback he ψ 1 * ρ)) L := by
  set θ := e.cutoffPullback he ψ 1 * ρ with hθ
  have hθψ : tsupport θ ⊆ e.symm '' tsupport ψ := by
    rw [hθ, ContMDiffMap.coe_mul]
    exact tsupport_mul_subset_left.trans (e.tsupport_cutoffPullback_subset he ψ 1)
  have hθρ : tsupport θ ⊆ S := by
    rw [hθ, ContMDiffMap.coe_mul]
    exact tsupport_mul_subset_right.trans hρ
  have hθc : tsupport θ ⊆ (e.restrOpen S hS).source := fun x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := hθψ hx
    exact ⟨e.map_target (ψ.tsupport_subset hy), hθρ hx⟩
  have hθK : IsCompact (tsupport θ) :=
    (ψ.hasCompactSupport.isCompact.image_of_continuousOn
      (e.continuousOn_symm.mono ψ.tsupport_subset)).of_isClosed_subset (isClosed_tsupport _) hθψ
  refine ⟨⟨e.restrOpen S hS '' tsupport θ,
    hθK.image_of_continuousOn ((e.restrOpen S hS).continuousOn.mono hθc)⟩, ?_, mapsTo_image _ _⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (e.restrOpen S hS).map_source (hθc hx)

/-- **Frame coefficients in a chart depend continuously on the section.** For a cutoff `ψ` with
compact support in the target of a chart `e`, a trivialization `t` of `E`, a smooth function `ρ`
supported in its base set and a linear functional `ℓ` on the model fibre, the Schwartz function
`ψ · (ρ ℓ(t u) ∘ e⁻¹)` on `ℝⁿ` depends continuously on the smooth section `u`, for the `C^∞`
topology `ContMDiffSection.frameTopology` of any covering family of smooth frames. -/
theorem Bundle.Trivialization.continuous_cutoffPushforwardSchwartz_cutoffFrameCoeff
    (hcover : ∀ x, ∃ j, x ∈ U j) (t : Trivialization V (π V E)) [MemTrivializationAtlas t]
    {e : OpenPartialHomeomorph M (CoordinateSpace n)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, CoordinateSpace n) ∞ M)
    (ψ : 𝓓(⟨e.target, e.open_target⟩, ℝ)) (ρ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯)
    (hρ : tsupport ρ ⊆ t.baseSet) (ℓ : V →L[ℂ] ℂ) :
    letI := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
    Continuous fun u : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ ↦
      e.cutoffPushforwardSchwartz he ψ (t.cutoffFrameCoeff ρ hρ ℓ u) := by
  let := frameTopology (I := 𝓘(ℝ, CoordinateSpace n)) (n := ∞) f U hU
  -- Read sections in the chart `c`, the restriction of `e` to the base set of `t`, after
  -- multiplication by the function `θ = (ψ ∘ e) ρ`, supported in a compact subset of its source.
  let c := e.restrOpen t.baseSet t.open_baseSet
  let θ : C^∞⟮𝓘(ℝ, CoordinateSpace n), M; ℝ⟯ := e.cutoffPullback he ψ 1 * ρ
  obtain ⟨L, hL, hmaps⟩ : ∃ L : Compacts (CoordinateSpace n),
      (L : Set (CoordinateSpace n)) ⊆ c.target ∧ MapsTo c (tsupport θ) L :=
    exists_compacts_mapsTo_restrOpen he ψ ρ t.open_baseSet hρ
  have hct : c.source ⊆ t.baseSet := fun x hx ↦ hx.2
  have hc : ContMDiffOn 𝓘(ℝ, CoordinateSpace n) 𝓘(ℝ, CoordinateSpace n) ∞ c.symm c.target :=
    (contMDiffOn_symm_of_mem_maximalAtlas he).mono fun y hy ↦ hy.1
  refine (((ContDiffMapSupportedIn.toSchwartzMapCLM ℝ).continuous.comp
    (ContDiffMapSupportedIn.postcompCLM (𝕜 := ℝ) (ℓ.restrictScalars ℝ)).continuous).comp
      (t.continuous_chartLocalization c hc hct θ L hL hmaps f U hU hcover)).congr
        fun u ↦ ?_
  ext y
  simp only [Function.comp_apply, ContDiffMapSupportedIn.coe_toSchwartzMapCLM,
    ContDiffMapSupportedIn.postcompCLM_apply, OpenPartialHomeomorph.cutoffPushforwardSchwartz_apply,
    Trivialization.cutoffFrameCoeff_apply]
  by_cases hy : y ∈ c.target
  · have hyt : e.symm y ∈ t.baseSet := (c.map_target hy).2
    have hθy : θ (e.symm y) = ψ y * ρ (e.symm y) := by
      rw [ContMDiffMap.coe_mul, Pi.mul_apply,
        e.cutoffPullback_one_apply_of_mem he ψ (e.map_target hy.1), e.right_inv hy.1]
    rw [t.chartLocalization_apply_of_mem _ _ _ _ _ _ _ _ hy]
    -- The inverse of the restricted chart `c` is `e⁻¹`.
    simp only [c, OpenPartialHomeomorph.coe_restrOpen_symm]
    rw [hθy, map_smul, ContinuousLinearMap.coe_restrictScalars', mul_smul,
      t.continuousLinearMapAt_apply_of_mem ℂ hyt]
  · -- Off the target of `c` either `ψ` or `ρ ∘ e⁻¹` vanishes.
    rw [t.chartLocalization_apply_of_notMem _ _ _ _ _ _ _ _ hy, map_zero]
    by_cases hye : y ∈ e.target
    · rw [image_eq_zero_of_notMem_tsupport (f := ρ) fun h ↦ hy ⟨hye, hρ h⟩, zero_smul, smul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hye (ψ.tsupport_subset h), zero_smul]
