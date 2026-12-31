/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.Pullback
public import TauCeti.Geometry.Manifold.Current.Chart.Pullback
public import TauCeti.Geometry.Manifold.Current.Euclidean
public import TauCeti.Geometry.Manifold.ExtChartAt.ExtendCoordChange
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

* `TauCeti.Current.toChart_comp_monoCLM_eq_comp_pullbackCLM`: the change of charts for currents.
* `TauCeti.Current.toChart_comp_monoCLM_eq_zero`: the expression of `T` in a chart vanishes on
  every open set corresponding to a set on which `T` vanishes.
* `TauCeti.Current.toChart_comp_monoCLM_eq_euclideanEquiv`: on an open subset of the model space
  the expression in a chart is the corresponding Euclidean current.

## References

* H. Federer, *Geometric Measure Theory*, §4.1.7 (pushforward of currents).
-/

public section

open Bundle Filter Set TopologicalSpace
open scoped Manifold ContDiff Distributions Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] {k : ℕ}

variable [IsManifold I ∞ M] [T2Space M] {x y : M} {Ω₁ Ω₂ : Opens E}

local notation "A" => (E [⋀^Fin k]→L[ℝ] ℝ)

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
          ((contDiffOn_ext_coord_change y x).mono
            (OpenPartialHomeomorph.subset_extend_symm_trans_extend_source
              (le_extChartTargetOpens_iff.1 h₁) (le_extChartTargetOpens_iff.1 h₂) h :
              (Ω₁ : Set E) ⊆ ((extChartAt I x).symm ≫ extChartAt I y).source))
          (fun _ ↦ OpenPartialHomeomorph.isCompact_inter_preimage_extend_comp_extend_symm
            (le_extChartTargetOpens_iff.1 h₁) (le_extChartTargetOpens_iff.1 h₂) h) := by
  ext φ
  simp only [ContinuousLinearMap.comp_apply, toChart_apply]
  congr 1
  refine TestForm.formEquiv.injective (BundleTest.ext fun p ↦ ?_)
  by_cases hp : p ∈ (extChartAt I x).symm '' Ω₁
  · obtain ⟨z, hz, rfl⟩ := hp
    have hs : z ∈ ((extChartAt I x).symm ≫ extChartAt I y).source :=
      OpenPartialHomeomorph.subset_extend_symm_trans_extend_source
        (le_extChartTargetOpens_iff.1 h₁) (le_extChartTargetOpens_iff.1 h₂) h hz
    have hd := (contDiffAt_ext_coord_change (I := I) (n := ∞) y x hs).differentiableAt (by simp)
    have hzt := mem_extChartTargetOpens.1 (h₁ hz)
    rw [PartialEquiv.trans_source] at hs
    have hzx := (extChartAt I x).map_target hzt
    have hchain := mfderiv_eq_fderiv_comp_mfderiv_extChartAt (f := extChartAt I y) hzx
      (by rwa [(extChartAt I x).right_inv hzt])
    rw [TestForm.formEquiv_chartExtendCLM_apply_of_mem y _ hs.2,
      TestForm.formEquiv_chartExtendCLM_apply_of_mem x _ hzx, hchain,
      (extChartAt I x).right_inv hzt, TestFunction.coe_monoCLM_of_le le_rfl h₁,
      TestFunction.coe_monoCLM_of_le le_rfl h₂]
    -- The tangent spaces, which are `E` only by unfolding, prevent rewriting with this lemma.
    refine .trans ?_ (congrArg (fun a : A ↦ a.compContinuousLinearMap _)
      (TestFunction.pullbackCLM_apply_of_mem _ hz).symm)
    -- Both sides are `φ` at the image of `z`, pulled back along the derivative of the chart at `x`
    -- followed by that of the transition map: once in one step, once in two. These agree
    -- definitionally, as do `(extChartAt I y ∘ (extChartAt I x).symm) z` and
    -- `extChartAt I y ((extChartAt I x).symm z)`. For the same reason as above, rewriting with
    -- `ContinuousAlternatingMap.compContinuousLinearMap_apply` is not possible.
    rfl
  · rw [TestForm.formEquiv_chartExtendCLM_monoCLM_apply_of_notMem x h₁ _ hp,
      TestForm.formEquiv_chartExtendCLM_monoCLM_apply_of_notMem y h₂ _ (h ▸ hp)]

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

/-- On a nonempty open subset `Ω` of the model space, the expression of a current in any preferred
chart is the Euclidean current on `Ω` it corresponds to. -/
theorem toChart_comp_monoCLM_eq_euclideanEquiv [Nonempty Ω] (T : Current 𝓘(ℝ, E) Ω k) (x : Ω) :
    toChart x T ∘L (TestFunction.monoCLM ℝ : 𝓓(Ω, A) →L[ℝ] _) = euclideanEquiv Ω k T := by
  have hΩ : Ω ≤ extChartTargetOpens 𝓘(ℝ, E) x := (Ω.extChartTargetOpens_opens_model_space x).ge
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
