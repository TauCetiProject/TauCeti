/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global

/-!
# Half-ball charts and local collars

Let `F` be a normed group. The *half-ball* of radius `δ` is `[0, δ) × B(0, δ) ⊆ ℝ × F`, and its
points of first coordinate `0` form its *face* `{0} × B(0, δ)`. This file proves two facts about
spaces locally modelled on a half-ball.

* **Charts from compactness.** Let `L` be a compact Hausdorff space, `w ∈ L` and `Ξ : L → ℝ × F`
  a map that is continuous and injective on an open neighbourhood of `w`, with nonnegative first
  coordinate there and `Ξ w = 0`. Suppose that the points `s` of positive first coordinate near
  `0` are hit, `Ξ (Λ s) = s`, by points `Λ s` that converge to `w` as `s` tends to `0`. Then `Ξ`
  restricts to a homeomorphism from an open neighbourhood of `w` onto a half-ball
  (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`). Compactness turns the continuous injection
  into an embedding, and the convergence of `Λ` shows that its image fills a neighbourhood of `0`
  in the closed half-space: the points of positive first coordinate are hit, and those on the face
  are limits of them.
* **Collars from charts.** If a subset `B` of a space corresponds, under a homeomorphism `χ` from an
  open set `O` onto a half-ball, to the face of the half-ball, then the points of `B` in `O` have a
  collar, in the sense of `TauCeti.IsCollar`, whose points of positive depth lie outside `B`: push
  the face into the half-ball along the first coordinate
  (`TauCeti.exists_isCollar_of_homeomorph_Ico_prod_ball`). This is the local collar of M. Brown's
  collaring theorem (`TauCeti.IsLocallyCollared`).

Together they produce local collars of a boundary from an injective reading of a compact space by
coordinates near a point of the boundary, which is how compactified spaces of trajectories are
shown to be collared along their once-broken trajectories.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

variable {L F : Type*} [TopologicalSpace L] [NormedAddCommGroup F]

/-- Near `0`, the points of the closed half-space `[0, ∞) × F` lie in the closure of the points of
positive first coordinate that are near `0`. -/
private theorem mem_closure_setOf_pos_of_norm_lt {η : ℝ} {s : ℝ × F} (hs : 0 ≤ s.1)
    (hsη : ‖s‖ < η) : s ∈ closure {s' : ℝ × F | 0 < s'.1 ∧ ‖s'‖ < η} := by
  -- Approach `s` from the right in the first coordinate.
  have ht : Tendsto (fun t : ℝ ↦ (s.1 + t, s.2)) (𝓝[>] 0) (𝓝 s) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun t : ℝ ↦ (s.1 + t, s.2) := by fun_prop
    simpa using this.tendsto 0
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hsη))] with t ht₀ htη
  exact ⟨add_pos_of_nonneg_of_pos hs ht₀, mem_ball_zero_iff.1 htη⟩

/-- **A local collar from a half-ball chart.** Let `χ` be a homeomorphism from an open set `O` of
`L` onto the half-ball `[0, δ) × B(0, δ)` that carries the points of `B` in `O` onto its face
`{0} × B(0, δ)`. Then the points of `B` in `O` have a collar in `L`, pushing the face into the
half-ball along the first coordinate, whose points of positive depth lie outside `B`. -/
theorem exists_isCollar_of_homeomorph_Ico_prod_ball {B O : Set L} (hO : IsOpen O) {δ : ℝ}
    (hδ : 0 < δ) (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)))
    (hB : ∀ ρ : O, (ρ : L) ∈ B ↔ (χ ρ : ℝ × F).1 = 0) :
    ∃ col : (Subtype.val ⁻¹' O : Set B) × Ico (0 : ℝ) 1 → L,
      IsCollar ((Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  set U := (Subtype.val ⁻¹' O : Set B)
  let ι : U → O := fun u ↦ ⟨u.val.val, u.property⟩
  have hι : Continuous ι := (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _
  have hιB (u : U) : (χ (ι u) : ℝ × F).1 = 0 := (hB _).1 u.val.property
  -- The face point over `s`, and the point of `B` it comes from.
  let face (s : (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F))) :
      (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)) := ⟨(0, (s : ℝ × F).2), ⟨le_rfl, hδ⟩, s.property.2⟩
  have hface : Continuous face :=
    (continuous_const.prodMk (continuous_snd.comp continuous_subtypeVal)).subtype_mk _
  have hfaceB (s) : ((χ.symm (face s) : O) : L) ∈ B := (hB _).2 (by simp [face])
  have hsymm (u : U) (s : (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)))
      (hs : (s : ℝ × F).2 = (χ (ι u) : ℝ × F).2) : χ.symm (face s) = ι u :=
    χ.symm_apply_eq.2 (Subtype.ext (Prod.ext (hιB u).symm hs))
  -- The half-ball is the product of the face with the depth `[0, 1)`, rescaled by `δ`.
  let G : U × Ico (0 : ℝ) 1 ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)) :=
    { toFun q := ⟨(q.2 * δ, (χ (ι q.1) : ℝ × F).2),
        ⟨mul_nonneg q.2.property.1 hδ.le, mul_lt_of_lt_one_left hδ q.2.property.2⟩,
          (χ (ι q.1)).property.2⟩
      invFun s := (⟨⟨_, hfaceB s⟩, (χ.symm (face s)).property⟩,
        ⟨(s : ℝ × F).1 / δ, div_nonneg s.property.1.1 hδ.le, (div_lt_one hδ).2 s.property.1.2⟩)
      left_inv q := by
        have key := hsymm q.1 ⟨(q.2 * δ, (χ (ι q.1) : ℝ × F).2),
          ⟨mul_nonneg q.2.property.1 hδ.le, mul_lt_of_lt_one_left hδ q.2.property.2⟩,
          (χ (ι q.1)).property.2⟩ rfl
        exact Prod.ext (Subtype.ext (Subtype.ext (congrArg (Subtype.val : O → L) key)))
          (Subtype.ext (mul_div_cancel_right₀ _ hδ.ne'))
      right_inv s := Subtype.ext (Prod.ext (div_mul_cancel₀ _ hδ.ne') (by simp [ι, face]))
      continuous_toFun := ((continuous_subtypeVal.comp continuous_snd).mul continuous_const
        |>.prodMk (continuous_snd.comp (continuous_subtypeVal.comp
          (χ.continuous.comp (hι.comp continuous_fst))))).subtype_mk _
      continuous_invFun := (((continuous_subtypeVal.comp (χ.symm.continuous.comp
        hface)).subtype_mk _).subtype_mk _).prodMk
          (((continuous_fst.comp continuous_subtypeVal).div_const δ).subtype_mk _) }
  refine ⟨fun q ↦ (χ.symm (G q) : L),
    ⟨(hO.isOpenEmbedding_subtypeVal.comp χ.symm.isOpenEmbedding).comp G.isOpenEmbedding,
      fun u ↦ ?_⟩, fun q hq ↦ ?_⟩
  · -- At depth `0` the collar is the inclusion.
    have : G (u, ⟨0, by norm_num⟩) = χ (ι u) := Subtype.ext (Prod.ext (by simp [G, hιB]) rfl)
    simp only [comp_apply, this, Homeomorph.symm_apply_apply, ι]
  · -- A point of positive depth is read in `χ` off the face.
    obtain ⟨b, hb⟩ := hq
    have h0 := (hB (χ.symm (G q))).1
      (by rw [← show (b : L) = (χ.symm (G q) : L) from hb]; exact b.property)
    rw [Homeomorph.apply_symm_apply] at h0
    exact (mul_eq_zero.1 h0).resolve_right hδ.ne'

variable [CompactSpace L] [T2Space L]

omit [T2Space L] in
/-- The image of a closed neighbourhood fills a neighbourhood of `0` in the closed half-space,
when its points of positive first coordinate near `0` are hit by points of the neighbourhood. -/
private theorem exists_pos_forall_mem_image {Ξ : L → ℝ × F} {N : Set L} (hN : IsClosed N)
    (hcont : ContinuousOn Ξ N) {η : ℝ}
    (hη : ∀ s : ℝ × F, 0 < s.1 → ‖s‖ < η → s ∈ Ξ '' N) :
    ∀ s : ℝ × F, 0 ≤ s.1 → ‖s‖ < η → s ∈ Ξ '' N := fun s hs hsη ↦ by
  have hsub : {s' : ℝ × F | 0 < s'.1 ∧ ‖s'‖ < η} ⊆ Ξ '' N := fun s' h ↦ hη s' h.1 h.2
  exact (hN.isCompact.image_of_continuousOn hcont).isClosed.closure_subset_iff.2 hsub
    (mem_closure_setOf_pos_of_norm_lt hs hsη)

/-- **A half-ball chart from a locally injective map of a compact space.** Let `L` be compact
Hausdorff and `Ξ : L → ℝ × F` continuous and injective on an open neighbourhood `O₁` of `w`, with
nonnegative first coordinate on `O₁` and `Ξ w = 0`. If the points `s` of positive first coordinate
near `0` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0`, then `Ξ` maps an
open neighbourhood of `w` inside `O₁` homeomorphically onto a half-ball `[0, δ) × B(0, δ)`. -/
theorem exists_homeomorph_Ico_prod_ball_of_injOn {Ξ : L → ℝ × F} {w : L} {O₁ : Set L}
    (hO₁ : IsOpen O₁) (hw : w ∈ O₁) (hcont : ContinuousOn Ξ O₁) (hinj : InjOn Ξ O₁)
    (hnonneg : ∀ ρ ∈ O₁, 0 ≤ (Ξ ρ).1) (hw0 : Ξ w = 0) {Λ : ℝ × F → L}
    (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ O₁ ∧ 0 < δ ∧ ∀ ρ, (χ ρ : ℝ × F) = Ξ ρ := by
  -- A compact neighbourhood `N` of `w` inside `O₁`, on which `Ξ` is a closed embedding.
  obtain ⟨N, hNw, hNc, hNO⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds hw)
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  have hemb : IsEmbedding (N.domRestrict Ξ) :=
    ((hcont.mono hNO).domRestrict).isClosedEmbedding (hinj.mono hNO).injective |>.isEmbedding
  -- The points of positive first coordinate near `0` are hit from the interior of `N`.
  obtain ⟨η, hη, hηN⟩ : ∃ η > 0, ∀ s : ℝ × F, 0 < s.1 → ‖s‖ < η →
      Λ s ∈ interior N ∧ Ξ (Λ s) = s := by
    have := (hΛ.eventually (interior_mem_nhds.2 hNw)).and hΞΛ
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 this)
    exact ⟨η, hη, fun s hs hsη ↦ h (by rwa [dist_zero_right]) hs⟩
  have hfill := exists_pos_forall_mem_image hNc (hcont.mono hNO) (η := η)
    fun s hs hsη ↦ ⟨Λ s, interior_subset (hηN s hs hsη).1, (hηN s hs hsη).2⟩
  -- The points of `N` off its interior stay away from `0`.
  obtain ⟨η₂, hη₂, hη₂N⟩ : ∃ η₂ > 0, ∀ ρ ∈ N, ‖Ξ ρ‖ < η₂ → ρ ∈ interior N := by
    have hK := ((hNc.sdiff (isOpen_interior (s := N))).isCompact.image_of_continuousOn
      ((hcont.mono hNO).mono sdiff_subset)).isClosed
    have h0 : (0 : ℝ × F) ∉ Ξ '' (N \ interior N) := by
      rintro ⟨ρ, hρ, hρ0⟩
      exact hρ.2 (hinj (hNO hρ.1) hw (hρ0.trans hw0.symm) ▸ mem_interior_iff_mem_nhds.2 hNw)
    obtain ⟨η₂, hη₂, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0
    exact ⟨η₂, hη₂, fun ρ hρ hρη ↦ by_contra fun h' ↦
      h (mem_ball_zero_iff.2 hρη) ⟨ρ, ⟨hρ, h'⟩, rfl⟩⟩
  set δ := min η η₂
  have hδ : 0 < δ := lt_min hη hη₂
  have hnorm {s : ℝ × F} (hs : s ∈ Ico 0 δ ×ˢ ball (0 : F) δ) : ‖s‖ < δ := by
    rw [Prod.norm_def, max_lt_iff, Real.norm_of_nonneg hs.1.1]
    exact ⟨hs.1.2, mem_ball_zero_iff.1 hs.2⟩
  -- The chart: the points of the interior of `N` whose image lies in the half-ball.
  set O := interior N ∩ Ξ ⁻¹' (Iio δ ×ˢ ball (0 : F) δ)
  have hOopen : IsOpen O := (hcont.mono (interior_subset.trans hNO)).isOpen_inter_preimage
    isOpen_interior (isOpen_Iio.prod isOpen_ball)
  have hmaps (ρ : O) : Ξ ρ ∈ Ico 0 δ ×ˢ ball (0 : F) δ :=
    ⟨⟨hnonneg _ (hNO (interior_subset ρ.property.1)), ρ.property.2.1⟩, ρ.property.2.2⟩
  have hsurj : Surjective fun ρ : O ↦ (⟨Ξ ρ, hmaps ρ⟩ : (Ico 0 δ ×ˢ ball (0 : F) δ : Set _)) := by
    rintro ⟨s, hs⟩
    obtain ⟨ρ, hρN, rfl⟩ := hfill s hs.1.1 ((hnorm hs).trans_le (min_le_left _ _))
    exact ⟨⟨ρ, hη₂N ρ hρN ((hnorm hs).trans_le (min_le_right _ _)), hs.1.2, hs.2⟩, rfl⟩
  have hembO : IsEmbedding fun ρ : O ↦ (⟨Ξ ρ, hmaps ρ⟩ : (Ico 0 δ ×ˢ ball (0 : F) δ : Set _)) :=
    (hemb.comp (IsEmbedding.inclusion (s := O) (t := N) fun _ h ↦ interior_subset h.1)).codRestrict
      _ hmaps
  exact ⟨O, δ, hembO.toHomeomorphOfSurjective hsurj, hOopen,
    ⟨mem_interior_iff_mem_nhds.2 hNw, by simp [hw0, hδ]⟩, fun _ h ↦ hNO (interior_subset h.1), hδ,
    fun ρ ↦ congrArg Subtype.val (IsEmbedding.toHomeomorphOfSurjective_apply _ _ ρ)⟩

end TauCeti
