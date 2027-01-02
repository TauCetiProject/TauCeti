/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# Bounding Riemannian integrals by coordinate integrals in a chart

Over a chart neighbourhood whose coordinates stay in a compact subset of the chart target, the
density of the Riemannian volume is bounded. Integrals of nonnegative real functions against the
Riemannian volume are therefore at most a constant multiple of the integrals of their readings in
the chart. This is the form for Bochner integrals of
`TauCeti.exists_setLIntegral_inter_preimage_le_mul_setLIntegral_comp_extChartAt_symm`.

## Main results

* `TauCeti.exists_setIntegral_inter_preimage_le_mul_setIntegral_comp_extChartAt_symm`: the bound,
  in coordinates given by any linear identification of the model space.
* `TauCeti.exists_mem_nhds_setIntegral_le_mul_setIntegral_ball_comp_extChartAt_symm`: near every
  point of a manifold without boundary, the bound by the integral over a coordinate ball.
-/

public section

open Bundle MeasureTheory Metric Set
open scoped Manifold Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- **Bochner integrals over a chart neighbourhood in coordinates.** Let `L` identify the model
space with `F`, and let `V` be an open subset of a compact set `K` of `F` that `L⁻¹` maps into the
chart target at `α`. The integral of a function `g` over the corresponding open set of `M` is at
most a constant multiple, independent of `g`, of the integral over `V` of `g` read in the chart, if
this reading is nonnegative and integrable on `V`. -/
theorem exists_setIntegral_inter_preimage_le_mul_setIntegral_comp_extChartAt_symm
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure] (L : E ≃L[ℝ] F) (α : M) {V K : Set F}
    (hV : IsOpen V) (hK : IsCompact K) (hVK : V ⊆ K)
    (hKt : MapsTo L.symm K (extChartAt I α).target) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ,
      (∀ y ∈ V, 0 ≤ g ((extChartAt I α).symm (L.symm y))) →
      IntegrableOn (fun y ↦ g ((extChartAt I α).symm (L.symm y))) V →
      ∫ x in (extChartAt I α).source ∩ extChartAt I α ⁻¹' (L.symm '' V), g x
          ∂riemannianVolume I M ≤
        C * ∫ y in V, g ((extChartAt I α).symm (L.symm y)) := by
  obtain ⟨C, hC, hle⟩ :=
    exists_setLIntegral_inter_preimage_le_mul_setLIntegral_comp_extChartAt_symm (I := I) (M := M)
      L α hV hK hVK hKt
  refine ⟨C.toReal, ENNReal.toReal_nonneg, fun g hg hgi ↦ ?_⟩
  have hg' : 0 ≤ᵐ[volume.restrict V] fun y ↦ g ((extChartAt I α).symm (L.symm y)) :=
    (ae_restrict_mem hV.measurableSet).mono hg
  by_cases hgm : AEStronglyMeasurable g ((riemannianVolume I M).restrict
    ((extChartAt I α).source ∩ extChartAt I α ⁻¹' (L.symm '' V)))
  · rw [integral_eq_lintegral_of_nonneg_ae ?_ hgm,
      integral_eq_lintegral_of_nonneg_ae (f := fun y ↦ g ((extChartAt I α).symm (L.symm y)))
        hg' hgi.aestronglyMeasurable,
      ← ENNReal.toReal_mul]
    · exact ENNReal.toReal_mono (ENNReal.mul_ne_top hC hgi.lintegral_lt_top.ne)
        (hle fun x ↦ ENNReal.ofReal (g x))
    · refine (ae_restrict_mem (isOpen_extChartAt_preimage' α
        (L.symm.toHomeomorph.isOpenMap _ hV)).measurableSet).mono fun x ⟨hxs, y, hy, hyx⟩ ↦ ?_
      have hx : (extChartAt I α).symm (L.symm y) = x := by
        rw [← (extChartAt I α).left_inv hxs]
        exact congrArg _ hyx
      exact hx ▸ hg y hy
  · rw [integral_non_aestronglyMeasurable hgm]
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg_of_ae hg')

/-- **Riemannian integrals near a point are bounded by integrals over a coordinate ball.** Let `L`
identify the model space with `F`, let `α` be a point of a manifold without boundary, and let `k` be
a real number. There are a radius `r > 0` such that `L⁻¹` maps the closed ball of radius `k * r`
about the coordinates of `α` into the chart target at `α`, and a neighbourhood `V` of `α` covered by
the coordinate ball of radius `r`, such that `∫_V g` is at most a constant multiple, independent of
`g`, of the integral over that ball of `g` read in the chart, for every `g` that is continuous and
nonnegative on the chart domain at `α`. -/
theorem exists_mem_nhds_setIntegral_le_mul_setIntegral_ball_comp_extChartAt_symm [I.Boundaryless]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddHaarMeasure] (L : E ≃L[ℝ] F) (α : M) (k : ℝ) :
    ∃ r : ℝ, 0 < r ∧
      MapsTo L.symm (closedBall (L (extChartAt I α α)) (k * r)) (extChartAt I α).target ∧
      ∃ V ∈ 𝓝 α,
        (∀ x ∈ V, ∃ y ∈ ball (L (extChartAt I α α)) r, (extChartAt I α).symm (L.symm y) = x) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ g : M → ℝ, ContinuousOn g (extChartAt I α).source →
          (∀ x ∈ (extChartAt I α).source, 0 ≤ g x) →
          ∫ x in V, g x ∂riemannianVolume I M ≤
            C * ∫ y in ball (L (extChartAt I α α)) r, g ((extChartAt I α).symm (L.symm y)) := by
  have : FiniteDimensional ℝ F := L.toLinearEquiv.finiteDimensional
  have : ProperSpace F := FiniteDimensional.proper_real F
  set y₀ := L (extChartAt I α α)
  obtain ⟨ε, hε, hεt⟩ := nhds_basis_closedBall.mem_iff.1
    (((isOpen_extChartAt_target (I := I) α).preimage L.symm.continuous).mem_nhds
      (show y₀ ∈ L.symm ⁻¹' (extChartAt I α).target by simp [y₀]))
  obtain ⟨r, hr, rfl⟩ : ∃ r : ℝ, 0 < r ∧ max k 1 * r = ε :=
    ⟨ε / max k 1, by positivity, mul_div_cancel₀ _ (by positivity)⟩
  have hball : ball y₀ r ⊆ closedBall y₀ (max k 1 * r) := ball_subset_closedBall.trans
    (closedBall_subset_closedBall (le_mul_of_one_le_left hr.le (le_max_right k 1)))
  have hK := isCompact_closedBall y₀ (max k 1 * r)
  obtain ⟨C, hC, hle⟩ := exists_setIntegral_inter_preimage_le_mul_setIntegral_comp_extChartAt_symm
    (I := I) L α isOpen_ball hK hball hεt
  refine ⟨r, hr, fun y hy ↦ hεt (closedBall_subset_closedBall
      (mul_le_mul_of_nonneg_right (le_max_left k 1) hr.le) hy), _,
    (isOpen_extChartAt_preimage' α (L.symm.toHomeomorph.isOpenMap _ isOpen_ball)).mem_nhds
      ⟨mem_extChartAt_source α, y₀, mem_ball_self hr, L.symm_apply_apply _⟩,
    fun x ⟨hxs, y, hy, hyx⟩ ↦ ⟨y, hy, ?_⟩, C, hC, fun g hg hg₀ ↦ hle g
      (fun y hy ↦ hg₀ _ ((extChartAt I α).map_target (hεt (hball hy)))) ?_⟩
  · rw [← (extChartAt I α).left_inv hxs]
    exact congrArg _ hyx
  · exact ((hg.comp ((continuousOn_extChartAt_symm α).comp L.symm.continuous.continuousOn hεt)
      fun y hy ↦ (extChartAt I α).map_target (hεt hy)).integrableOn_compact hK).mono_set hball

end TauCeti
