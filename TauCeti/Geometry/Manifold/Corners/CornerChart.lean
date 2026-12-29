/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Basic
public import TauCeti.Geometry.Manifold.Corners.CornerBall

/-!
# Corner charts in which a map is `C¹`

Let `L` be a space locally modelled on corner balls `[0, δ)^ι × B(0, δ)` (`TauCeti.cornerBall`),
with a map `g` to a manifold `B`. The space `L` carries no smooth structure: the examples are
compactified moduli spaces, charted by gluing parameters. This file defines what it means for `g`
to be of class `C¹` at the centre of such a chart (`TauCeti.IsCornerChartAt`): in the chart `g` is
the restriction of a map to `B` which is defined near the centre `0` in `(ι → ℝ) × F`, also at
negative depth coordinates, and is of class `C¹` at `0`.

The stratum of the centre consists of the points whose depth coordinates all vanish, so the
derivative of `g` along the stratum is that of the extension in the directions of `F`. Its range is
the datum that transversality along the strata refers to, as in the fibre products of
`TauCeti.Geometry.Manifold.Corners.FiberProduct`.

## Main definitions

* `TauCeti.IsCornerChartAt`: a corner-ball chart centred at a point, in which a map to a manifold
  extends to a map of class `C¹` at the centre.

## Main results

* `TauCeti.IsCornerChartAt.continuousAt`: the map is continuous at the centre.
* `TauCeti.IsCornerChartAt.exists_radius_eq`: a corner chart restricts to one of any smaller radius.
* `TauCeti.IsCornerChartAt.trans_cornerBallCongr`, `TauCeti.IsCornerChartAt.comp`: the depth
  coordinates of a corner chart may be reindexed, and the map composed with a `C¹` map of manifolds.
* `TauCeti.IsCornerChartAt.range_mfderiv_reindex_comp_inr`,
  `TauCeti.IsCornerChartAt.range_mfderiv_comp_comp_inr`: the range of the derivative along the
  stratum under these two operations.

## References

* D. Joyce, *On manifolds with corners*, in Advances in Geometric Analysis, Adv. Lect. Math. 21,
  International Press, 2012, 225–258 (manifolds with corners and their smooth maps).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]

variable {L ι F : Type*} [TopologicalSpace L] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]

variable (I) in
/-- **A corner chart in which a map is `C¹`.** The homeomorphism `χ` from the open neighbourhood `O`
of `w` onto the corner ball `[0, δ)^ι × B(0, δ)` takes `w` to `0`, and in this chart the map
`g : L → B` to a manifold is the restriction of a map `G`, defined on all of `(ι → ℝ) × F` and of
class `C¹` at `0`. -/
structure IsCornerChartAt {O : Set L} {δ : ℝ} (χ : O ≃ₜ cornerBall ι F δ) (w : L) (g : L → B)
    (G : (ι → ℝ) × F → B) : Prop where
  /-- The chart is defined on an open set. -/
  isOpen : IsOpen O
  /-- The chart is defined at `w`. -/
  mem : w ∈ O
  /-- The chart is centred at `w`. -/
  apply_self : (χ ⟨w, mem⟩ : (ι → ℝ) × F) = 0
  /-- The extension of the map is `C¹` at the centre. -/
  contMDiffAt : ContMDiffAt 𝓘(ℝ, (ι → ℝ) × F) I 1 G 0
  /-- In the chart the map is the restriction of its extension. -/
  apply_eq : ∀ w' : O, g w' = G (χ w')

namespace IsCornerChartAt

variable {O : Set L} {δ : ℝ} {χ : O ≃ₜ cornerBall ι F δ} {w : L} {g : L → B}
  {G : (ι → ℝ) × F → B}

/-- The extension takes the centre to the value at `w`. -/
theorem extension_zero (h : IsCornerChartAt I χ w g G) : G 0 = g w := by
  rw [← h.apply_self]
  exact (h.apply_eq ⟨w, h.mem⟩).symm

/-- The map is continuous at `w`, since its extension is continuous at the centre. -/
theorem continuousAt (h : IsCornerChartAt I χ w g G) : ContinuousAt g w := by
  refine (h.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨w, h.mem⟩)).1 ?_
  refine ContinuousAt.congr (f := fun w' ↦ G (χ w')) ?_ (.of_forall fun w' ↦ (h.apply_eq w').symm)
  exact ContinuousAt.comp (g := G) (h.apply_self ▸ h.contMDiffAt.continuousAt)
    (continuous_subtypeVal.comp χ.continuous).continuousAt

/-- The radius of the corner ball is positive. -/
theorem radius_pos (h : IsCornerChartAt I χ w g G) : 0 < δ :=
  dist_nonneg.trans_lt (mem_cornerBall.1 (χ ⟨w, h.mem⟩).property).2

/-- **Restricting a corner chart to a smaller radius.** For `0 < δ' ≤ δ`, the points of a corner
chart of radius `δ` whose coordinates lie in the corner ball of radius `δ'` form a corner chart of
radius `δ'`, with the same coordinates and the same extension of the map. -/
theorem exists_radius_eq (h : IsCornerChartAt I χ w g G) {δ' : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    ∃ (O' : Set L) (χ' : O' ≃ₜ cornerBall ι F δ'), IsCornerChartAt I χ' w g G ∧
      ∀ w' : O', ∃ hw' : w'.val ∈ O, (χ' w').val = (χ ⟨w', hw'⟩).val := by
  have hsub {s : (ι → ℝ) × F} (hs : s ∈ cornerBall ι F δ') : s ∈ cornerBall ι F δ := by
    rw [mem_cornerBall] at hs ⊢
    exact ⟨fun i ↦ ⟨(hs.1 i).1, (hs.1 i).2.trans_le hle⟩, hs.2.trans_le hle⟩
  -- The corner ball of radius `δ'` is open in that of radius `δ`.
  have hopen : IsOpen {w' : O | (χ w').val ∈ cornerBall ι F δ'} := by
    have hU : IsOpen {s : (ι → ℝ) × F | (∀ i, s.1 i < δ') ∧ dist s.2 0 < δ'} := by
      simp only [ofPred_and, ofPred_forall]
      exact (isOpen_iInter_of_finite fun i ↦ isOpen_lt (by fun_prop) continuous_const).inter
        (isOpen_lt (by fun_prop) continuous_const)
    convert hU.preimage (continuous_subtypeVal.comp χ.continuous) using 1
    ext w'
    have := (mem_cornerBall.1 (χ w').property).1
    simp only [mem_ofPred_eq, mem_cornerBall, mem_preimage, Function.comp_apply]
    exact and_congr_left fun _ ↦ forall_congr' fun i ↦ and_iff_right (this i).1
  let O' : Set L := Subtype.val '' {w' : O | (χ w').val ∈ cornerBall ι F δ'}
  have hO (w' : O') : w'.val ∈ O := let ⟨v, _, hv⟩ := w'.property; hv ▸ v.property
  have hχ (w' : O') : (χ ⟨w', hO w'⟩).val ∈ cornerBall ι F δ' := by
    obtain ⟨_, v, hv, rfl⟩ := w'
    exact hv
  let χ' : O' ≃ₜ cornerBall ι F δ' :=
    { toFun w' := ⟨(χ ⟨w', hO w'⟩).val, hχ w'⟩
      invFun s := ⟨(χ.symm ⟨s, hsub s.property⟩).val, _, by
        rw [mem_ofPred_eq, χ.apply_symm_apply]
        exact s.property, rfl⟩
      left_inv w' := Subtype.ext (congrArg Subtype.val (χ.symm_apply_apply ⟨w', hO w'⟩) :)
      right_inv s := Subtype.ext
        (congrArg Subtype.val (χ.apply_symm_apply ⟨s, hsub s.property⟩) :)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have h0 : (0 : (ι → ℝ) × F) ∈ cornerBall ι F δ' := by
    simp [hδ']
  exact ⟨O', χ', ⟨h.isOpen.isOpenMap_subtypeVal _ hopen,
    ⟨⟨w, h.mem⟩, by rwa [mem_ofPred_eq, h.apply_self], rfl⟩, h.apply_self, h.contMDiffAt,
    fun w' ↦ h.apply_eq ⟨w', hO w'⟩⟩, fun w' ↦ ⟨hO w', rfl⟩⟩

/-- **Reindexing the depth coordinates** of a corner chart in which a map is `C¹`. -/
theorem trans_cornerBallCongr {κ : Type*} [Fintype κ] (h : IsCornerChartAt I χ w g G) (e : ι ≃ κ) :
    IsCornerChartAt I (χ.trans (cornerBallCongr e δ)) w g
      fun s : (κ → ℝ) × F ↦ G (s.1 ∘ e, s.2) where
  isOpen := h.isOpen
  mem := h.mem
  apply_self := by
    rw [Homeomorph.trans_apply, coe_cornerBallCongr_apply, h.apply_self]
    rfl
  contMDiffAt := ContMDiffAt.comp (g := G) (f := fun s : (κ → ℝ) × F ↦ (s.1 ∘ e, s.2)) 0
    h.contMDiffAt ((ContinuousLinearMap.pi fun i ↦ .proj (e i)).prodMap (.id ℝ F) :
      (κ → ℝ) × F →L[ℝ] (ι → ℝ) × F).contDiff.contMDiff.contMDiffAt
  apply_eq w' := by
    rw [h.apply_eq, Homeomorph.trans_apply, coe_cornerBallCongr_apply]
    exact congrArg G (Prod.ext (funext fun i ↦ (congrArg _ (e.symm_apply_apply i)).symm) rfl)

/-- Reindexing the depth coordinates does not change the range of the derivative along the
stratum. -/
theorem range_mfderiv_reindex_comp_inr {κ : Type*} [Fintype κ] (h : IsCornerChartAt I χ w g G)
    (e : ι ≃ κ) :
    LinearMap.range (((mfderiv 𝓘(ℝ, (κ → ℝ) × F) I
        (fun s : (κ → ℝ) × F ↦ G (s.1 ∘ e, s.2)) 0).toLinearMap :
          (κ → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (κ → ℝ) F)) =
      LinearMap.range (((mfderiv 𝓘(ℝ, (ι → ℝ) × F) I G 0).toLinearMap :
        (ι → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (ι → ℝ) F)) := by
  let r : (κ → ℝ) × F →L[ℝ] (ι → ℝ) × F :=
    (ContinuousLinearMap.pi fun i ↦ .proj (e i)).prodMap (.id ℝ F)
  have hG : HasMFDerivAt 𝓘(ℝ, (ι → ℝ) × F) I G (r 0) (mfderiv 𝓘(ℝ, (ι → ℝ) × F) I G 0) :=
    (h.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hr := (hG.comp 0 r.hasMFDerivAt).mfderiv
  refine congrArg LinearMap.range (LinearMap.ext fun v ↦ ?_)
  exact congrArg (fun A : (κ → ℝ) × F →L[ℝ] E ↦ A (0, v)) hr

section Comp

variable {E' H' B' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace B'] [ChartedSpace H' B'] {φ : B → B'}

/-- Composing the map with a `C¹` map of manifolds. -/
theorem comp (h : IsCornerChartAt I χ w g G) (hφ : ContMDiffAt I I' 1 φ (g w)) :
    IsCornerChartAt I' χ w (φ ∘ g) (φ ∘ G) where
  isOpen := h.isOpen
  mem := h.mem
  apply_self := h.apply_self
  contMDiffAt := ContMDiffAt.comp 0 (h.extension_zero ▸ hφ) h.contMDiffAt
  apply_eq w' := congrArg φ (h.apply_eq w')

/-- The derivative of a composite along the stratum reaches the image under the derivative of the
second map of what that of the first reaches. -/
theorem range_mfderiv_comp_comp_inr (h : IsCornerChartAt I χ w g G)
    (hφ : MDifferentiableAt I I' φ (g w)) :
    LinearMap.range (((mfderiv 𝓘(ℝ, (ι → ℝ) × F) I' (φ ∘ G) 0).toLinearMap :
        (ι → ℝ) × F →ₗ[ℝ] E').comp (.inr ℝ (ι → ℝ) F)) =
      (LinearMap.range (((mfderiv 𝓘(ℝ, (ι → ℝ) × F) I G 0).toLinearMap :
        (ι → ℝ) × F →ₗ[ℝ] E).comp (.inr ℝ (ι → ℝ) F))).map
          ((mfderiv I I' φ (g w)).toLinearMap : E →ₗ[ℝ] E') := by
  have hG := (h.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  rw [← h.extension_zero] at hφ ⊢
  rw [← LinearMap.range_comp]
  refine congrArg LinearMap.range (LinearMap.ext fun v ↦ ?_)
  exact congrArg (fun A : (ι → ℝ) × F →L[ℝ] E' ↦ A (0, v)) (hφ.hasMFDerivAt.comp 0 hG).mfderiv

end Comp

end IsCornerChartAt

end TauCeti
