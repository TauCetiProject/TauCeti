/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Sobolev.Map.WeakDifferential
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.ExtChartAt.Prod
import TauCeti.Geometry.Manifold.Sobolev.Map.ChainRule

/-!
# Pairs of Sobolev maps between manifolds

Let `M`, `N₁` and `N₂` be manifolds modelled on real normed spaces `E`, `E₁` and `E₂`, and give
`N₁ × N₂` the product model `J₁.prod J₂`. For maps `f₁ : M → N₁` and `f₂ : M → N₂`, the pair
`x ↦ (f₁ x, f₂ x)` is in `W^{1,p}_loc(M, N₁ × N₂)` (`TauCeti.IsSobolevMap`) exactly when `f₁` and
`f₂` are in their classes, and its weak differentials (`TauCeti.HasWeakMFDerivMap`) are the pairs
`x ↦ (Df₁ x, Df₂ x)` of weak differentials of `f₁` and `f₂`.

* `TauCeti.chartDomain_prodMk`: the open set on which the chart representative of the pair is read
  is the intersection of those of `f₁` and `f₂`, and on it that representative is the pair of the
  representatives of `f₁` and `f₂` (`TauCeti.writtenInExtChartAt_prodMk`).
* `TauCeti.IsSobolevMap.prodMk`, `TauCeti.HasWeakMFDerivMap.prodMk`: the pair of two members of
  the class is a member, with the pair of their weak differentials as weak differential. These
  hold for every source model whose open sets are measurable, also with boundary; the second
  needs `C¹` atlases on `N₁` and `N₂`, so that their charts are differentiable.
* `TauCeti.isSobolevMap_prodMk_iff`, `TauCeti.hasWeakMFDerivMap_prodMk_iff`: the converses, for
  boundaryless `C¹` manifolds with `M` finite-dimensional. A component is the composite of the
  pair with a projection, which is smooth, so the chain rule for postcomposition
  (`TauCeti.IsSobolevMap.contMDiff_comp`, `TauCeti.HasWeakMFDerivMap.contMDiff_comp`) applies; the
  weak differential of a component is the corresponding component of a weak differential of the
  pair.

No completeness of `E₁` or `E₂` is assumed: as for every Sobolev map, it follows from membership
whenever `M` is nonempty.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal Manifold

namespace TauCeti

variable {E H M E₁ H₁ N₁ E₂ H₂ N₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {J₁ : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N₁] [ChartedSpace H₁ N₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
  {J₂ : ModelWithCorners ℝ E₂ H₂} [TopologicalSpace N₂] [ChartedSpace H₂ N₂]
  {f₁ : M → N₁} {f₂ : M → N₂}

/-- The open set on which the chart representative of a pair of maps is read is the intersection
of those of the two maps. -/
@[simp]
theorem chartDomain_prodMk (x : M) :
    chartDomain I (J₁.prod J₂) (fun x ↦ (f₁ x, f₂ x)) x =
      chartDomain I J₁ f₁ x ⊓ chartDomain I J₂ f₂ x := by
  refine Opens.ext ?_
  rw [Opens.coe_inf, coe_chartDomain, coe_chartDomain, coe_chartDomain, ← interior_inter]
  congr 1
  ext y
  simp only [extChartAt_prod, PartialEquiv.prod_source, mem_inter_iff, mem_preimage, mem_prod]
  tauto

variable [MeasureSpace E] {p : ℝ≥0∞}

/-- **Pairs of Sobolev maps.** If `f₁` is in `W^{1,p}_loc(M, N₁)` and `f₂` in
`W^{1,p}_loc(M, N₂)`, then `x ↦ (f₁ x, f₂ x)` is in `W^{1,p}_loc(M, N₁ × N₂)`. -/
theorem IsSobolevMap.prodMk [OpensMeasurableSpace E] (h₁ : IsSobolevMap I J₁ p f₁)
    (h₂ : IsSobolevMap I J₂ p f₂) : IsSobolevMap I (J₁.prod J₂) p fun x ↦ (f₁ x, f₂ x) := by
  refine isSobolevMap_iff.2 ⟨h₁.continuous.prodMk h₂.continuous, fun x ↦ ?_⟩
  rw [chartDomain_prodMk, writtenInExtChartAt_prodMk]
  exact ((h₁.memW1pLoc x).mono inf_le_left).prodMk ((h₂.memW1pLoc x).mono inf_le_right)

/-- **Weak differentials of pairs.** If `Df₁` is a weak differential of `f₁` and `Df₂` one of `f₂`,
then `x ↦ (Df₁ x, Df₂ x)` is a weak differential of `x ↦ (f₁ x, f₂ x)`. -/
theorem HasWeakMFDerivMap.prodMk [OpensMeasurableSpace E] [IsManifold J₁ 1 N₁]
    [IsManifold J₂ 1 N₂] {Df₁ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J₁ (f₁ x)}
    {Df₂ : (x : M) → TangentSpace I x →L[ℝ] TangentSpace J₂ (f₂ x)}
    (h₁ : HasWeakMFDerivMap I J₁ f₁ Df₁) (h₂ : HasWeakMFDerivMap I J₂ f₂ Df₂) :
    HasWeakMFDerivMap I (J₁.prod J₂) (fun x ↦ (f₁ x, f₂ x)) fun x ↦ (Df₁ x).prod (Df₂ x) := by
  refine hasWeakMFDerivMap_iff.2 fun x ↦ ?_
  rw [chartDomain_prodMk, writtenInExtChartAt_prodMk]
  refine (((hasWeakMFDerivMap_iff.1 h₁ x).mono inf_le_left).prodMk
    ((hasWeakMFDerivMap_iff.1 h₂ x).mono inf_le_right)).congr_ae_deriv
    ((ae_restrict_iff' (Opens.isOpen _).measurableSet).2 (.of_forall fun z hz ↦ ?_))
  -- On the common domain, the chart expression of the pair is the pair of the chart expressions.
  have h₁z := (chartDomain_subset hz.1).2
  have h₂z := (chartDomain_subset hz.2).2
  rw [mem_preimage, mem_preimage, extChartAt_source] at h₁z h₂z
  exact (chartTangentHom_prodMk (I := J₁) (I' := J₂) (y := (f₁ x, f₂ x)) ⟨h₁z, h₂z⟩).symm

variable [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
  [I.Boundaryless] [IsManifold I 1 M] [J₁.Boundaryless] [IsManifold J₁ 1 N₁] [J₂.Boundaryless]
  [IsManifold J₂ 1 N₂]

/-- **Pairs of Sobolev maps.** The map `x ↦ (f₁ x, f₂ x)` is in `W^{1,p}_loc(M, N₁ × N₂)` exactly
when `f₁` is in `W^{1,p}_loc(M, N₁)` and `f₂` in `W^{1,p}_loc(M, N₂)`. -/
@[simp]
theorem isSobolevMap_prodMk_iff :
    IsSobolevMap I (J₁.prod J₂) p (fun x ↦ (f₁ x, f₂ x)) ↔
      IsSobolevMap I J₁ p f₁ ∧ IsSobolevMap I J₂ p f₂ := by
  refine ⟨fun h ↦ ⟨isSobolevMap_iff.2 ⟨continuous_fst.comp h.continuous, fun x ↦ ?_⟩,
    isSobolevMap_iff.2 ⟨continuous_snd.comp h.continuous, fun x ↦ ?_⟩⟩, fun h ↦ h.1.prodMk h.2⟩
  · have : CompleteSpace (E₁ × E₂) := (h.memW1pLoc x).completeSpace
    have : CompleteSpace E₁ := .fst_of_prod (X := E₂)
    exact (h.contMDiff_comp contMDiff_fst le_rfl).memW1pLoc x
  · have : CompleteSpace (E₁ × E₂) := (h.memW1pLoc x).completeSpace
    have : CompleteSpace E₂ := .snd_of_prod (α := E₁)
    exact (h.contMDiff_comp contMDiff_snd le_rfl).memW1pLoc x

/-- **Weak differentials of pairs.** For continuous `f₁` and `f₂`, a family `Df` is a weak
differential of `x ↦ (f₁ x, f₂ x)` exactly when its first components form a weak differential of
`f₁` and its second components one of `f₂`. -/
theorem hasWeakMFDerivMap_prodMk_iff (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    {Df : (x : M) → TangentSpace I x →L[ℝ] TangentSpace (J₁.prod J₂) (f₁ x, f₂ x)} :
    HasWeakMFDerivMap I (J₁.prod J₂) (fun x ↦ (f₁ x, f₂ x)) Df ↔
      HasWeakMFDerivMap I J₁ f₁ (fun x ↦ (ContinuousLinearMap.fst ℝ E₁ E₂).comp (Df x)) ∧
        HasWeakMFDerivMap I J₂ f₂ (fun x ↦ (ContinuousLinearMap.snd ℝ E₁ E₂).comp (Df x)) := by
  refine ⟨fun h ↦ ⟨hasWeakMFDerivMap_iff.2 fun x ↦ ?_, hasWeakMFDerivMap_iff.2 fun x ↦ ?_⟩,
    fun h ↦ ?_⟩
  · have : CompleteSpace (E₁ × E₂) := (hasWeakMFDerivMap_iff.1 h x).completeSpace
    have : CompleteSpace E₁ := .fst_of_prod (X := E₂)
    have h₁ := h.contMDiff_comp (hf₁.prodMk hf₂) contMDiff_fst le_rfl
    simp only [mfderiv_fst] at h₁
    exact hasWeakMFDerivMap_iff.1 h₁ x
  · have : CompleteSpace (E₁ × E₂) := (hasWeakMFDerivMap_iff.1 h x).completeSpace
    have : CompleteSpace E₂ := .snd_of_prod (α := E₁)
    have h₂ := h.contMDiff_comp (hf₁.prodMk hf₂) contMDiff_snd le_rfl
    simp only [mfderiv_snd] at h₂
    exact hasWeakMFDerivMap_iff.1 h₂ x
  · -- `Df x` is the pair of its two components. The tangent space of `N₁ × N₂` is `E₁ × E₂` only
    -- up to unfolding `TangentSpace`, so the simp lemmas for `ContinuousLinearMap.prod` do not
    -- fire; each component holds by `rfl`.
    have hDf : (fun x ↦ ((ContinuousLinearMap.fst ℝ E₁ E₂).comp (Df x)).prod
        ((ContinuousLinearMap.snd ℝ E₁ E₂).comp (Df x))) = Df := by
      ext x v <;> rfl
    exact hDf ▸ h.1.prodMk h.2

end TauCeti
