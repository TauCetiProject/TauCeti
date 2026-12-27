/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.Geometry.Manifold.Current.ChartPullback
public import TauCeti.Geometry.Manifold.Current.Euclidean
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Opens

/-!
# Change of charts for currents

A current `T` on a manifold `M` without boundary is read in the preferred chart at `x` as a
Euclidean current `Current.toChart x T` on the target of the chart. If two open sets `Ω₁` and `Ω₂`
of the model space lie in the targets of the charts at `x` and at `y` and correspond to the same
open subset of `M`, then on `Ω₂` the expression of `T` at `y` is the pushforward of its expression
at `x` on `Ω₁` along the transition map `ψ_y ∘ ψ_x⁻¹`
(`TauCeti.Current.toChart_comp_monoCLM_eq_comp_pullbackCLM`).

On a nonempty open subset `Ω` of a finite-dimensional normed space, all preferred charts are the
inclusion, and the expression of a current in any of them is the Euclidean current it corresponds
to under `TauCeti.Current.euclideanEquiv`
(`TauCeti.Current.toChart_comp_monoCLM_eq_euclideanEquiv`).

## Main results

* `TauCeti.contDiffOn_extChartAt_comp_symm`,
  `TauCeti.isCompact_inter_preimage_extChartAt_comp_symm`: the transition map is smooth and
  proper between corresponding open sets.
* `TauCeti.Current.toChart_comp_monoCLM_eq_comp_pullbackCLM`: the change of charts for currents.
* `TauCeti.Current.toChart_comp_monoCLM_eq_zero`: the expression of `T` in a chart vanishes on
  every open set corresponding to a set on which `T` vanishes.
* `TauCeti.Current.toChart_comp_monoCLM_eq_euclideanEquiv`: on an open subset of the model space
  the expression in a chart is the corresponding Euclidean current.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (currents on manifolds and their pushforward).
-/

public section

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

section Transition

variable {x y : M} {Ω₁ Ω₂ : Opens E}

omit [FiniteDimensional ℝ E] in
/-- If `Ω₁` and `Ω₂` correspond to the same subset of the manifold in the charts at `x` and `y`,
then `Ω₁` lies in the domain of the transition map. -/
theorem subset_extChartAt_symm_trans_source (h₁ : Ω₁ ≤ extChartTargetOpens I x)
    (h₂ : Ω₂ ≤ extChartTargetOpens I y)
    (h : (extChartAt I x).symm '' Ω₁ = (extChartAt I y).symm '' Ω₂) :
    (Ω₁ : Set E) ⊆ ((extChartAt I x).symm ≫ extChartAt I y).source := fun z hz ↦ by
  obtain ⟨w, hw, hwz⟩ := h.subset (mem_image_of_mem _ hz)
  rw [PartialEquiv.trans_source, PartialEquiv.symm_source]
  exact ⟨mem_extChartTargetOpens.1 (h₁ hz),
    mem_preimage.2 (hwz ▸ (extChartAt I y).map_target (mem_extChartTargetOpens.1 (h₂ hw)))⟩

omit [FiniteDimensional ℝ E] in
/-- The transition map between two preferred charts is smooth on every open set in its domain. -/
theorem contDiffOn_extChartAt_comp_symm [IsManifold I ∞ M]
    (h₁ : Ω₁ ≤ extChartTargetOpens I x) (h₂ : Ω₂ ≤ extChartTargetOpens I y)
    (h : (extChartAt I x).symm '' Ω₁ = (extChartAt I y).symm '' Ω₂) :
    ContDiffOn ℝ (⊤ : ℕ∞) (extChartAt I y ∘ (extChartAt I x).symm) Ω₁ :=
  (contDiffOn_ext_coord_change y x).mono (subset_extChartAt_symm_trans_source h₁ h₂ h)

omit [FiniteDimensional ℝ E] in
/-- The transition map is proper between open sets corresponding to the same subset of the
manifold. -/
theorem isCompact_inter_preimage_extChartAt_comp_symm
    (h₁ : Ω₁ ≤ extChartTargetOpens I x) (h₂ : Ω₂ ≤ extChartTargetOpens I y)
    (h : (extChartAt I x).symm '' Ω₁ = (extChartAt I y).symm '' Ω₂) {K : Set E} (hK : IsCompact K)
    (hKΩ : K ⊆ Ω₂) :
    IsCompact ((Ω₁ : Set E) ∩ (extChartAt I y ∘ (extChartAt I x).symm) ⁻¹' K) := by
  -- It is the image of `K` under the inverse transition map.
  have hsub := subset_extChartAt_symm_trans_source h₂ h₁ h.symm
  replace h₁ (z : E) (hz : z ∈ Ω₁) : z ∈ (extChartAt I x).target :=
    mem_extChartTargetOpens.1 (h₁ hz)
  replace h₂ (z : E) (hz : z ∈ Ω₂) : z ∈ (extChartAt I y).target :=
    mem_extChartTargetOpens.1 (h₂ hz)
  suffices heq : (Ω₁ : Set E) ∩ (extChartAt I y ∘ (extChartAt I x).symm) ⁻¹' K =
      (extChartAt I x ∘ (extChartAt I y).symm) '' K by
    rw [heq]
    refine hK.image_of_continuousOn ((continuousOn_extChartAt x).comp
      ((continuousOn_extChartAt_symm y).mono fun z hz ↦ h₂ z (hKΩ hz)) fun z hz ↦ ?_)
    have := hsub (hKΩ hz)
    rw [PartialEquiv.trans_source] at this
    exact this.2
  ext z
  constructor
  · rintro ⟨hz, hzK⟩
    obtain ⟨w, hw, hwz⟩ := h.subset (mem_image_of_mem _ hz)
    refine ⟨_, hzK, ?_⟩
    simp only [Function.comp_apply]
    rw [← hwz, (extChartAt I y).right_inv (h₂ w hw), hwz, (extChartAt I x).right_inv (h₁ z hz)]
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨z, hz, hzw⟩ := h.superset (mem_image_of_mem _ (hKΩ hw))
    simp only [Function.comp_apply, ← hzw, (extChartAt I x).right_inv (h₁ z hz)]
    refine ⟨hz, ?_⟩
    rwa [mem_preimage, Function.comp_apply, hzw, (extChartAt I y).right_inv (h₂ w (hKΩ hw))]

end Transition

variable [IsManifold I ∞ M] [T2Space M] {x y : M} {Ω₁ Ω₂ : Opens E}

local notation "A" => (E [⋀^Fin k]→L[ℝ] ℝ)

/-- The extension of a test supported in `Ω₁` vanishes off the subset of the manifold corresponding
to `Ω₁`. -/
theorem TestForm.formEquiv_chartExtendCLM_monoCLM_apply_of_notMem
    (h₁ : Ω₁ ≤ extChartTargetOpens I x) (φ : 𝓓(Ω₁, A)) {p : M}
    (hp : p ∉ (extChartAt I x).symm '' Ω₁) :
    formEquiv (I := I) (M := M) (chartExtendCLM x (TestFunction.monoCLM ℝ φ)) p = 0 := by
  by_cases hpx : p ∈ (extChartAt I x).source
  · have h0 : φ (extChartAt I x p) = 0 := image_eq_zero_of_notMem_tsupport fun hx ↦
      hp ⟨_, φ.tsupport_subset hx, (extChartAt I x).left_inv hpx⟩
    rw [formEquiv_chartExtendCLM_apply_of_mem x _ hpx, TestFunction.coe_monoCLM_of_le le_rfl h₁, h0]
    exact map_zero (ContinuousAlternatingMap.compContinuousLinearMapCLM _)
  · exact formEquiv_chartExtendCLM_apply_of_notMem x _ hpx

namespace Current

/-- **Change of charts for currents.** Let the open sets `Ω₁` and `Ω₂` of the model space correspond
to the same open subset of the manifold in the charts at `x` and at `y`. On `Ω₂`, the expression of
a current in the chart at `y` is the pushforward along the transition map of its expression on `Ω₁`
in the chart at `x`. -/
theorem toChart_comp_monoCLM_eq_comp_pullbackCLM (T : Current I M k)
    (h₁ : Ω₁ ≤ extChartTargetOpens I x) (h₂ : Ω₂ ≤ extChartTargetOpens I y)
    (h : (extChartAt I x).symm '' Ω₁ = (extChartAt I y).symm '' Ω₂) :
    toChart y T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω₂, A) →L[ℝ] _) =
      (toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω₁, A) →L[ℝ] _)) ∘L
        TestFunction.pullbackCLM (extChartAt I y ∘ (extChartAt I x).symm)
          (contDiffOn_extChartAt_comp_symm h₁ h₂ h)
          fun _ ↦ isCompact_inter_preimage_extChartAt_comp_symm h₁ h₂ h := by
  ext φ
  simp only [ContinuousLinearMap.comp_apply, toChart_apply]
  congr 1
  refine TestForm.formEquiv.injective (BundleTest.ext fun p ↦ ?_)
  by_cases hp : p ∈ (extChartAt I x).symm '' Ω₁
  · obtain ⟨z, hz, rfl⟩ := hp
    have hs := subset_extChartAt_symm_trans_source h₁ h₂ h hz
    have hzt := mem_extChartTargetOpens.1 (h₁ hz)
    rw [PartialEquiv.trans_source] at hs
    have hzx := (extChartAt I x).map_target hzt
    have hd := (contDiffAt_ext_coord_change (I := I) (n := ∞) y x
      (subset_extChartAt_symm_trans_source h₁ h₂ h hz)).differentiableAt (by simp)
    have hchain := mfderiv_eq_fderiv_comp_mfderiv_extChartAt (f := extChartAt I y) hzx
      (by rwa [(extChartAt I x).right_inv hzt])
    rw [TestForm.formEquiv_chartExtendCLM_apply_of_mem y _ hs.2,
      TestForm.formEquiv_chartExtendCLM_apply_of_mem x _ hzx, hchain,
      (extChartAt I x).right_inv hzt, TestFunction.coe_monoCLM_of_le le_rfl h₁,
      TestFunction.coe_monoCLM_of_le le_rfl h₂, TestFunction.pullbackCLM_apply_of_mem _ hz]
    rfl
  · rw [TestForm.formEquiv_chartExtendCLM_monoCLM_apply_of_notMem h₁ _ hp,
      TestForm.formEquiv_chartExtendCLM_monoCLM_apply_of_notMem h₂ _ (h ▸ hp)]

/-- If a current vanishes on the subset of the manifold corresponding to `Ω₁` in the chart at `x`,
its expression in this chart vanishes on `Ω₁`. -/
theorem toChart_comp_monoCLM_eq_zero {T : Current I M k} (h₁ : Ω₁ ≤ extChartTargetOpens I x)
    (hT : BundleTest.IsVanishingOn T ((extChartAt I x).symm '' Ω₁)) :
    toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω₁, A) →L[ℝ] _) = 0 := by
  ext φ
  rw [ContinuousLinearMap.comp_apply, toChart_apply]
  refine BundleTest.isVanishingOn_iff.1 hT _ ?_
  rw [TestForm.tsupport_chartExtendCLM, TestFunction.coe_monoCLM_of_le le_rfl h₁]
  exact image_mono φ.tsupport_subset

section Euclidean

variable (Ω : Opens E)

omit [FiniteDimensional ℝ E] in
/-- On an open subset of the model space the target of every preferred chart is the open subset. -/
theorem extChartTargetOpens_opens_model_space (x : Ω) : extChartTargetOpens 𝓘(ℝ, E) x = Ω :=
  Opens.ext ((coe_extChartTargetOpens x).trans (Opens.extChartAt_opens_target Ω x))

/-- On a nonempty open subset `Ω` of the model space, the expression of a current in any preferred
chart is the Euclidean current on `Ω` it corresponds to. -/
theorem toChart_comp_monoCLM_eq_euclideanEquiv [Nonempty Ω] (T : Current 𝓘(ℝ, E) Ω k) (x : Ω) :
    toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω, A) →L[ℝ] _) = euclideanEquiv Ω k T := by
  have hΩ : Ω ≤ extChartTargetOpens 𝓘(ℝ, E) x := (extChartTargetOpens_opens_model_space Ω x).ge
  ext φ
  rw [ContinuousLinearMap.comp_apply, toChart_apply, euclideanEquiv_apply]
  congr 1
  refine TestForm.formEquiv.injective ?_
  ext p v
  have hp : p ∈ (extChartAt 𝓘(ℝ, E) x).source := by
    rw [Ω.mem_extChartAt_source_iff]
    simp
  -- The derivative of the chart is the identity.
  have hd (w : E) : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) p w = w := by
    have h : mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (extChartAt 𝓘(ℝ, E) x) p (mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, E)
        (extChartAt 𝓘(ℝ, E) x).symm (range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x p) w) = w :=
      DFunLike.congr_fun (mfderiv_extChartAt_comp_mfderivWithin_extChartAt_symm' hp) w
    rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ,
      Ω.extChartAt_opens_apply, Ω.mfderiv_extChartAt_opens_model_space_symm_apply x p.property] at h
    exact h
  rw [TestForm.formEquiv_chartExtendCLM_apply_of_mem x _ hp,
    TestForm.formEquiv_testFunctionEquiv_symm_apply, Ω.extChartAt_opens_apply,
    TestFunction.coe_monoCLM_of_le le_rfl hΩ]
  -- The left-hand side is the value of `φ p` at the images of the vectors `v i`.
  exact congrArg (φ (p : E)) (funext fun i ↦ hd (v i))

end Euclidean

end Current

end TauCeti
