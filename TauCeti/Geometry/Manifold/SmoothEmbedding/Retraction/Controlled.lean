/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Topology.MetricSpace.Thickening
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Retraction.Basic
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Globally defined projections with bounded derivative

Let `e : M → F` be a smooth retractive embedding into a normed space, with retraction `r : U → M`.
A map `Q : F → F` *controls* `e` with width `δ > 0` when the `δ`-neighbourhood of the image of `e`
is contained in `U`, `Q` is `C¹` on all of `F` with bounded derivative, and `Q = e ∘ r` on the
`δ / 2`-neighbourhood of the image. This is `TauCeti.SmoothRetractiveEmbedding.IsControlledBy`.
Such a `Q` is Lipschitz, so composition with it is controlled by global constants, and it sends the
`δ / 2`-neighbourhood of the image into the image.

If `M` is compact and `F` is finite-dimensional, every smooth retractive embedding of class `C^n`,
`1 ≤ n`, is controlled with every width `δ > 0` for which the `δ`-neighbourhood of the image lies in
`U`, by a compactly supported `C^m` map, for any `1 ≤ m ≤ n` with `m` finite or `∞`: multiply
`e ∘ r` by a cutoff. A bounded linear projection onto a closed subspace controls the inclusion of
the subspace, with any width.

## Main definitions

* `TauCeti.SmoothRetractiveEmbedding.IsControlledBy`: `Q` is a `C¹` map with bounded derivative
  which agrees with `e ∘ r` near the image of `e`.

## Main results

* `TauCeti.SmoothRetractiveEmbedding.IsControlledBy.exists_lipschitzWith`,
  `exists_lipschitzOnWith_projection`: `Q` is Lipschitz, and hence so is `e ∘ r` on the
  `δ / 2`-neighbourhood of the image.
* `TauCeti.SmoothRetractiveEmbedding.exists_isControlledBy_of_thickening_subset`: existence for
  compact `M` and finite-dimensional `F`, with bounds on the derivatives. A suitable width exists by
  `exists_thickening_subset_nhd`.
* `Submodule.isControlledBy_smoothRetractiveEmbedding`: a complemented closed subspace is controlled
  by its bounded projection.
-/

public section

open Function Manifold Metric Set Topology TopologicalSpace
open scoped ContDiff Manifold NNReal

namespace TauCeti.SmoothRetractiveEmbedding

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The map `Q : F → F` **controls** the smooth retractive embedding `e : M → F` with width `δ`: the
`δ`-neighbourhood of the image of `e` lies in the domain of the retraction `r`, and `Q` is a `C¹`
map on all of `F` with bounded derivative which agrees with `e ∘ r` on the `δ / 2`-neighbourhood
of the image. -/
structure IsControlledBy (e : SmoothRetractiveEmbedding I 𝓘(ℝ, F) n M F) (δ : ℝ) (Q : F → F) :
    Prop where
  /-- The width is positive. -/
  pos : 0 < δ
  /-- The `δ`-neighbourhood of the image lies in the domain of the retraction. -/
  thickening_subset : thickening δ (range e) ⊆ e.nhd
  /-- The map `Q` is `C¹`. -/
  contDiff : ContDiff ℝ 1 Q
  /-- The derivative of `Q` is bounded. -/
  exists_norm_fderiv_le : ∃ C, ∀ z, ‖fderiv ℝ Q z‖ ≤ C
  /-- Near the image of `e`, the map `Q` is the retraction followed by `e`. -/
  eqOn : EqOn Q e.projection (thickening (δ / 2) (range e))

variable {e : SmoothRetractiveEmbedding I 𝓘(ℝ, F) n M F} {δ : ℝ} {Q : F → F}

namespace IsControlledBy

/-- The image of the embedding lies in its `δ / 2`-neighbourhood. -/
private theorem apply_mem_thickening (h : e.IsControlledBy δ Q) (x : M) :
    e x ∈ thickening (δ / 2) (range e) :=
  self_subset_thickening (half_pos h.pos) _ (mem_range_self x)

/-- A map controlling `e` fixes the points of the image. -/
theorem apply_coe (h : e.IsControlledBy δ Q) (x : M) : Q (e x) = e x :=
  (h.eqOn (h.apply_mem_thickening x)).trans (e.projection_apply x)

/-- A map controlling `e` sends the `δ / 2`-neighbourhood of the image into the image. -/
theorem mapsTo (h : e.IsControlledBy δ Q) : MapsTo Q (thickening (δ / 2) (range e)) (range e) :=
  fun _ hz ↦ h.eqOn hz ▸ e.projection_mem_range
    (h.thickening_subset (thickening_mono (half_le_self h.pos.le) _ hz))

/-- A map controlling `e` with width `δ` controls it with every smaller width. -/
theorem mono (h : e.IsControlledBy δ Q) {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    e.IsControlledBy δ' Q where
  pos := hδ'
  thickening_subset := (thickening_mono hle _).trans h.thickening_subset
  contDiff := h.contDiff
  exists_norm_fderiv_le := h.exists_norm_fderiv_le
  eqOn := h.eqOn.mono (thickening_mono (by linarith) _)

/-- Near a point of the image, a map controlling `e` agrees with the retraction followed by `e`. -/
theorem eventuallyEq (h : e.IsControlledBy δ Q) (x : M) : Q =ᶠ[𝓝 (e x)] e.projection :=
  h.eqOn.eventuallyEq_of_mem (isOpen_thickening.mem_nhds (h.apply_mem_thickening x))

/-- At a point of the image, a map controlling `e` has the derivative of the retraction followed
by `e`. -/
theorem fderiv_eq (h : e.IsControlledBy δ Q) (x : M) :
    fderiv ℝ Q (e x) = fderiv ℝ e.projection (e x) :=
  (h.eventuallyEq x).fderiv_eq

/-- A map controlling `e` is Lipschitz. -/
theorem exists_lipschitzWith (h : e.IsControlledBy δ Q) : ∃ C, LipschitzWith C Q := by
  obtain ⟨C, hC⟩ := h.exists_norm_fderiv_le
  exact ⟨C.toNNReal, lipschitzWith_of_nnNorm_fderiv_le (h.contDiff.differentiable one_ne_zero)
    fun z ↦ NNReal.coe_le_coe.1 ((hC z).trans (Real.le_coe_toNNReal C))⟩

/-- The retraction followed by `e` is Lipschitz on the `δ / 2`-neighbourhood of the image, for
the distance of `F`. -/
theorem exists_lipschitzOnWith_projection (h : e.IsControlledBy δ Q) :
    ∃ C, LipschitzOnWith C e.projection (thickening (δ / 2) (range e)) := by
  obtain ⟨C, hC⟩ := h.exists_lipschitzWith
  exact ⟨C, fun x hx y hy ↦ by rw [← h.eqOn hx, ← h.eqOn hy]; exact hC x y⟩

end IsControlledBy

/-- If the retraction is defined on all of `F` and `e ∘ r` has bounded derivative, then `e ∘ r`
controls `e`, with any width. -/
theorem isControlledBy_projection (hn : 1 ≤ n) (hnhd : e.nhd = ⊤)
    (hbound : ∃ C, ∀ z, ‖fderiv ℝ e.projection z‖ ≤ C) (hδ : 0 < δ) :
    e.IsControlledBy δ e.projection where
  pos := hδ
  thickening_subset := by simp [hnhd]
  contDiff := by
    have h := e.contMDiffOn_projection
    rw [hnhd, Opens.coe_top, contMDiffOn_univ, contMDiff_iff_contDiff] at h
    exact h.of_le hn
  exists_norm_fderiv_le := hbound
  eqOn := eqOn_refl _ _

section Compact

variable [CompactSpace M]

/-- The domain of the retraction of a compact manifold contains a uniform neighbourhood of the
image. -/
theorem exists_thickening_subset_nhd (e : SmoothRetractiveEmbedding I 𝓘(ℝ, F) n M F) :
    ∃ δ > 0, thickening δ (range e) ⊆ e.nhd :=
  (isCompact_range e.contMDiff.continuous).exists_thickening_subset_open e.nhd.isOpen
    e.range_subset_nhd

/-- **Controlled projections of compact manifolds.** Let `e` be a smooth retractive embedding of
class `C^n` of a compact manifold into a finite-dimensional space, the `δ`-neighbourhood of whose
image lies in the domain of the retraction. Then `e` is controlled with width `δ` by a map which is
`C^m`, for a given `1 ≤ m ≤ n`, and has compact support. All its derivatives of order at most `m`
are bounded. -/
theorem exists_isControlledBy_of_thickening_subset [FiniteDimensional ℝ F]
    (e : SmoothRetractiveEmbedding I 𝓘(ℝ, F) n M F) (hδ : 0 < δ)
    (hsub : thickening δ (range e) ⊆ e.nhd) {m : ℕ∞} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∃ Q : F → F, e.IsControlledBy δ Q ∧ ContDiff ℝ m Q ∧ HasCompactSupport Q ∧
      ∀ k : ℕ, k ≤ m → ∃ C, ∀ z, ‖iteratedFDeriv ℝ k Q z‖ ≤ C := by
  have hK : IsCompact (cthickening (δ / 2) (range e)) :=
    (isCompact_range e.contMDiff.continuous).cthickening
  obtain ⟨ψ, hψ, -, hψ1, hψc, hψU⟩ := hK.exists_contDiff_cutoff isOpen_thickening
    (cthickening_subset_thickening' hδ (half_lt_self hδ) (range e))
  have hQ : ContDiff ℝ m fun z ↦ ψ z • e.projection z :=
    ((contMDiffOn_iff_contDiffOn.1 e.contMDiffOn_projection).of_le
      hmn).contDiff_smul_of_tsupport_subset e.nhd.isOpen
      (hψ.of_le (by exact_mod_cast le_top)).contDiffOn (hψU.trans hsub)
  have hQc : HasCompactSupport fun z ↦ ψ z • e.projection z := hψc.smul_right
  have hbound : ∀ k : ℕ, k ≤ m → ∃ C, ∀ z,
      ‖iteratedFDeriv ℝ k (fun z ↦ ψ z • e.projection z) z‖ ≤ C := fun k hk ↦
    (hQc.iteratedFDeriv k).exists_bound_of_continuous
      (hQ.continuous_iteratedFDeriv (by exact_mod_cast hk))
  have hm' : (1 : ℕ∞ω) ≤ m := by exact_mod_cast hm
  refine ⟨_, ⟨hδ, hsub, hQ.of_le hm', ?_, fun z hz ↦ ?_⟩, hQ, hQc, hbound⟩
  · exact (hQc.fderiv ℝ).exists_bound_of_continuous ((hQ.of_le hm').continuous_fderiv one_ne_zero)
  · have hz1 : ψ z = 1 := interior_subset (hψ1 (thickening_subset_cthickening _ _ hz))
    simp [hz1]

end Compact

end TauCeti.SmoothRetractiveEmbedding

namespace Submodule

open TauCeti

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (p : Submodule ℝ F) {n : ℕ∞ω}

/-- The inclusion of a complemented closed subspace is controlled, with any width, by the given
bounded projection. -/
theorem isControlledBy_smoothRetractiveEmbedding (hn : 1 ≤ n) (P : F →L[ℝ] p)
    (hP : ∀ x : p, P x = x) {δ : ℝ} (hδ : 0 < δ) :
    (p.smoothRetractiveEmbedding n P hP).IsControlledBy δ fun z ↦ P z := by
  have hcoe : ⇑(p.subtypeL.comp P) = fun z ↦ (P z : F) := by
    ext z
    simp
  have hproj : (p.smoothRetractiveEmbedding n P hP).projection = p.subtypeL.comp P := by
    rw [hcoe]
    exact funext (p.projection_smoothRetractiveEmbedding P hP)
  have h := SmoothRetractiveEmbedding.isControlledBy_projection hn
    (p.nhd_smoothRetractiveEmbedding P hP) (δ := δ) (e := p.smoothRetractiveEmbedding n P hP)
    ⟨‖p.subtypeL.comp P‖, fun z ↦ by rw [hproj, ContinuousLinearMap.fderiv]⟩ hδ
  rwa [hproj, hcoe] at h

end Submodule
