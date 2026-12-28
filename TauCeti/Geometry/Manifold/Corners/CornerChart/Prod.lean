/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
public import TauCeti.Geometry.Manifold.Corners.CornerChart

/-!
# Products of corner charts

Let `L₀` and `L₁` be spaces with corner charts at `w₀` and `w₁`, in which maps `g₀ : L₀ → B₀` and
`g₁ : L₁ → B₁` to manifolds are of class `C¹` (`TauCeti.IsCornerChartAt`). The pairs of points of
the two charts form a corner chart of `L₀ × L₁` at `(w₀, w₁)`, in which the product map
`g₀ × g₁ : L₀ × L₁ → B₀ × B₁` is of class `C¹`. The depth coordinates of a pair are those of its
components, so the codimension of a corner of the product is the sum of the codimensions, and the
stratum of `(w₀, w₁)` is the product of the strata of `w₀` and `w₁`.

The corner balls `[0, δ)^ι × B(0, δ)` of the two charts may have different radii, while a corner
ball of the product has a single one. So the charts are first restricted to a common radius
(`TauCeti.IsCornerChartAt.exists_radius_eq`). For the maximum norm on `F₀ × F₁`, the product of two
corner balls of the same radius is a corner ball in `(ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)`, after the
coordinates are regrouped (`TauCeti.cornerCoordProdEquiv`).

## Main definitions

* `TauCeti.cornerCoordProdEquiv`: the coordinates of a pair, regrouped into those of its components.

## Main results

* `TauCeti.IsCornerChartAt.exists_radius_eq`: a corner chart restricts to one of any smaller radius.
* `TauCeti.IsCornerChartAt.exists_prod`: the product of two corner charts is a corner chart.
* `TauCeti.IsCornerChartAt.range_mfderiv_prodMap_comp_inr`: along the stratum, the range of the
  derivative of the product map is the product of the ranges.

## References

* D. Joyce, *On manifolds with corners*, in Advances in Geometric Analysis, Adv. Lect. Math. 21,
  International Press, 2012, 225–258 (manifolds with corners, their products and smooth maps).
-/

public section

open Set Topology
open scoped ContDiff Manifold

namespace TauCeti

/-! ### Regrouping the coordinates of a pair -/

section Coordinates

variable (ι₀ ι₁ F₀ F₁ : Type*) [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup F₁]
  [NormedSpace ℝ F₁]

/-- The coordinates of a pair, regrouped into those of the first component and those of the
second. -/
noncomputable def cornerCoordProdEquiv :
    ((ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)) ≃L[ℝ] ((ι₀ → ℝ) × F₀) × ((ι₁ → ℝ) × F₁) :=
  ((ContinuousLinearEquiv.sumPiEquivProdPi ℝ ι₀ ι₁ fun _ ↦ ℝ).prodCongr (.refl ℝ (F₀ × F₁))).trans
    (.prodProdProdComm ℝ _ _ _ _)

variable {ι₀ ι₁ F₀ F₁}

/-- The two groups of coordinates of a pair. -/
@[simp]
theorem cornerCoordProdEquiv_apply (q : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)) :
    cornerCoordProdEquiv ι₀ ι₁ F₀ F₁ q =
      ((fun i ↦ q.1 (Sum.inl i), q.2.1), (fun i ↦ q.1 (Sum.inr i), q.2.2)) :=
  (rfl)

/-- The depth coordinates of a pair at the indices of the first component. -/
@[simp]
theorem cornerCoordProdEquiv_symm_apply_fst_inl (p : ((ι₀ → ℝ) × F₀) × ((ι₁ → ℝ) × F₁)) (i : ι₀) :
    ((cornerCoordProdEquiv ι₀ ι₁ F₀ F₁).symm p).1 (Sum.inl i) = p.1.1 i := by
  obtain ⟨q, rfl⟩ := (cornerCoordProdEquiv ι₀ ι₁ F₀ F₁).surjective p
  rw [ContinuousLinearEquiv.symm_apply_apply, cornerCoordProdEquiv_apply]

/-- The depth coordinates of a pair at the indices of the second component. -/
@[simp]
theorem cornerCoordProdEquiv_symm_apply_fst_inr (p : ((ι₀ → ℝ) × F₀) × ((ι₁ → ℝ) × F₁)) (i : ι₁) :
    ((cornerCoordProdEquiv ι₀ ι₁ F₀ F₁).symm p).1 (Sum.inr i) = p.2.1 i := by
  obtain ⟨q, rfl⟩ := (cornerCoordProdEquiv ι₀ ι₁ F₀ F₁).surjective p
  rw [ContinuousLinearEquiv.symm_apply_apply, cornerCoordProdEquiv_apply]

/-- **The product of two corner balls of the same radius is a corner ball**, for the maximum norm on
the product of the transverse directions. -/
theorem cornerCoordProdEquiv_mem_prod_cornerBall {δ : ℝ} {q : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)} :
    cornerCoordProdEquiv ι₀ ι₁ F₀ F₁ q ∈ cornerBall ι₀ F₀ δ ×ˢ cornerBall ι₁ F₁ δ ↔
      q ∈ cornerBall (ι₀ ⊕ ι₁) (F₀ × F₁) δ := by
  simp only [cornerCoordProdEquiv_apply, mem_prod, mem_cornerBall, Sum.forall, Prod.dist_eq,
    Prod.fst_zero, Prod.snd_zero, sup_lt_iff]
  exact and_and_and_comm

end Coordinates

namespace IsCornerChartAt

/-! ### Restricting the radius -/

section Radius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {B : Type*} [TopologicalSpace B] [ChartedSpace H B]
  {L ι F : Type*} [TopologicalSpace L] [Fintype ι] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {O : Set L} {δ : ℝ} {χ : O ≃ₜ cornerBall ι F δ} {w : L} {g : L → B} {G : (ι → ℝ) × F → B}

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

end Radius

/-! ### The product -/

variable {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] {H₀ H₁ : Type*} [TopologicalSpace H₀] [TopologicalSpace H₁]
  {I₀ : ModelWithCorners ℝ E₀ H₀} {I₁ : ModelWithCorners ℝ E₁ H₁}
  {B₀ B₁ : Type*} [TopologicalSpace B₀] [ChartedSpace H₀ B₀] [TopologicalSpace B₁]
  [ChartedSpace H₁ B₁]
  {L₀ L₁ ι₀ ι₁ F₀ F₁ : Type*} [TopologicalSpace L₀] [TopologicalSpace L₁] [Fintype ι₀] [Fintype ι₁]
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {O₀ : Set L₀} {O₁ : Set L₁} {δ₀ δ₁ : ℝ} {χ₀ : O₀ ≃ₜ cornerBall ι₀ F₀ δ₀}
  {χ₁ : O₁ ≃ₜ cornerBall ι₁ F₁ δ₁} {w₀ : L₀} {w₁ : L₁} {g₀ : L₀ → B₀} {g₁ : L₁ → B₁}
  {G₀ : (ι₀ → ℝ) × F₀ → B₀} {G₁ : (ι₁ → ℝ) × F₁ → B₁}

/-- **The product of two corner charts is a corner chart.** If the maps `g₀` and `g₁` are of class
`C¹` in corner charts at `w₀` and `w₁`, then the product map is of class `C¹` in a corner chart of
the product at `(w₀, w₁)`, in which the coordinates of a pair are those of its components. -/
theorem exists_prod (h₀ : IsCornerChartAt I₀ χ₀ w₀ g₀ G₀) (h₁ : IsCornerChartAt I₁ χ₁ w₁ g₁ G₁) :
    ∃ (O : Set (L₀ × L₁)) (δ : ℝ) (χ : O ≃ₜ cornerBall (ι₀ ⊕ ι₁) (F₀ × F₁) δ),
      IsCornerChartAt (I₀.prod I₁) χ (w₀, w₁) (Prod.map g₀ g₁)
        (Prod.map G₀ G₁ ∘ cornerCoordProdEquiv ι₀ ι₁ F₀ F₁) ∧
      ∀ p : O, ∃ (hp₀ : p.val.1 ∈ O₀) (hp₁ : p.val.2 ∈ O₁),
        cornerCoordProdEquiv ι₀ ι₁ F₀ F₁ (χ p) = ((χ₀ ⟨_, hp₀⟩).val, (χ₁ ⟨_, hp₁⟩).val) := by
  have hδ : 0 < min δ₀ δ₁ := lt_min h₀.radius_pos h₁.radius_pos
  obtain ⟨O₀', χ₀', h₀', hχ₀⟩ := h₀.exists_radius_eq hδ (min_le_left _ _)
  obtain ⟨O₁', χ₁', h₁', hχ₁⟩ := h₁.exists_radius_eq hδ (min_le_right _ _)
  let e := cornerCoordProdEquiv ι₀ ι₁ F₀ F₁
  let χ : ↥(O₀' ×ˢ O₁') ≃ₜ cornerBall (ι₀ ⊕ ι₁) (F₀ × F₁) (min δ₀ δ₁) :=
    ((Homeomorph.Set.prod O₀' O₁').trans (χ₀'.prodCongr χ₁')).trans
      ((Homeomorph.Set.prod _ _).symm.trans (e.toHomeomorph.subtype fun _ ↦
        cornerCoordProdEquiv_mem_prod_cornerBall.symm).symm)
  have hχ (p : ↥(O₀' ×ˢ O₁')) :
      e (χ p) = ((χ₀' ⟨_, p.property.1⟩).val, (χ₁' ⟨_, p.property.2⟩).val) :=
    e.apply_symm_apply _
  refine ⟨_, _, χ, ⟨h₀'.isOpen.prod h₁'.isOpen, ⟨h₀'.mem, h₁'.mem⟩, ?_, ?_, fun p ↦ ?_⟩,
    fun p ↦ ?_⟩
  · refine e.injective ((hχ _).trans ?_)
    rw [h₀'.apply_self, h₁'.apply_self, map_zero]
    rfl
  · have he := e.contDiff.contMDiff (n := 1)
    exact (ContMDiffAt.comp 0 (g := G₀) (f := fun q ↦ (e q).1) (by simpa using h₀.contMDiffAt)
      ((ContinuousLinearMap.fst ℝ _ _).contMDiff.comp he).contMDiffAt).prodMk
      (ContMDiffAt.comp 0 (g := G₁) (f := fun q ↦ (e q).2) (by simpa using h₁.contMDiffAt)
        ((ContinuousLinearMap.snd ℝ _ _).contMDiff.comp he).contMDiffAt)
  · exact Prod.ext ((h₀'.apply_eq ⟨_, p.property.1⟩).trans (congrArg (G₀ ·.1) (hχ p)).symm)
      ((h₁'.apply_eq ⟨_, p.property.2⟩).trans (congrArg (G₁ ·.2) (hχ p)).symm)
  · obtain ⟨hp₀, hp₀'⟩ := hχ₀ ⟨_, p.property.1⟩
    obtain ⟨hp₁, hp₁'⟩ := hχ₁ ⟨_, p.property.2⟩
    exact ⟨hp₀, hp₁, (hχ p).trans (Prod.ext hp₀' hp₁')⟩

/-- **The derivative of a product map along the stratum.** Its range is the product of the ranges of
the derivatives of the two maps along their strata. -/
theorem range_mfderiv_prodMap_comp_inr (h₀ : IsCornerChartAt I₀ χ₀ w₀ g₀ G₀)
    (h₁ : IsCornerChartAt I₁ χ₁ w₁ g₁ G₁) :
    LinearMap.range (((mfderiv 𝓘(ℝ, (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁)) (I₀.prod I₁)
        (Prod.map G₀ G₁ ∘ cornerCoordProdEquiv ι₀ ι₁ F₀ F₁) 0).toLinearMap :
          (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁) →ₗ[ℝ] E₀ × E₁).comp (.inr ℝ (ι₀ ⊕ ι₁ → ℝ) (F₀ × F₁))) =
      (LinearMap.range (((mfderiv 𝓘(ℝ, (ι₀ → ℝ) × F₀) I₀ G₀ 0).toLinearMap :
        (ι₀ → ℝ) × F₀ →ₗ[ℝ] E₀).comp (.inr ℝ (ι₀ → ℝ) F₀))).prod
      (LinearMap.range (((mfderiv 𝓘(ℝ, (ι₁ → ℝ) × F₁) I₁ G₁ 0).toLinearMap :
        (ι₁ → ℝ) × F₁ →ₗ[ℝ] E₁).comp (.inr ℝ (ι₁ → ℝ) F₁))) := by
  let A₀ := (ContinuousLinearMap.fst ℝ _ _).comp
    (cornerCoordProdEquiv ι₀ ι₁ F₀ F₁).toContinuousLinearMap
  let A₁ := (ContinuousLinearMap.snd ℝ _ _).comp
    (cornerCoordProdEquiv ι₀ ι₁ F₀ F₁).toContinuousLinearMap
  have hd₀ : HasMFDerivAt 𝓘(ℝ, (ι₀ → ℝ) × F₀) I₀ G₀ (A₀ 0) (mfderiv 𝓘(ℝ, (ι₀ → ℝ) × F₀) I₀ G₀ 0) :=
    (h₀.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd₁ : HasMFDerivAt 𝓘(ℝ, (ι₁ → ℝ) × F₁) I₁ G₁ (A₁ 0) (mfderiv 𝓘(ℝ, (ι₁ → ℝ) × F₁) I₁ G₁ 0) :=
    (h₁.contMDiffAt.mdifferentiableAt one_ne_zero).hasMFDerivAt
  have hd := ((hd₀.comp 0 A₀.hasMFDerivAt).prodMk (hd₁.comp 0 A₁.hasMFDerivAt)).mfderiv
  rw [← LinearMap.range_prodMap]
  refine congrArg LinearMap.range (LinearMap.ext fun v ↦ ?_)
  exact congrArg (fun A : (ι₀ ⊕ ι₁ → ℝ) × (F₀ × F₁) →L[ℝ] E₀ × E₁ ↦ A (0, v)) hd

end IsCornerChartAt

end TauCeti
