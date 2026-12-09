/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Group.Real
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global

/-!
# Half-ball charts and local collars

Let `F` be a normed group. The *half-ball* of radius `δ` is `[0, δ) × B(0, δ) ⊆ ℝ × F`, and its
points of first coordinate `0` form its *face* `{0} × B(0, δ)`. This file proves two facts about
spaces locally modelled on a half-ball, each as a special case of a statement for more general
models.

* **Charts from compactness.** Let `L` be a compact Hausdorff space, `w ∈ L` and `Ξ : L → W × F`
  a map that is continuous and injective on an open neighbourhood of `w`, whose first coordinate
  lies on that neighbourhood in a set `C` of a real normed space `W`, with `Ξ w = 0`. Suppose that
  pushing a point of `C` along a fixed vector `e` for a positive time lands in a set `C'`, and
  that the points `s` near `0` with first coordinate in `C'` are hit, `Ξ (Λ s) = s`, by points
  `Λ s` that converge to `w` as `s` tends to `0`. Then `Ξ` restricts to a homeomorphism from an open
  neighbourhood of `w` onto `(C ∩ B(0, δ)) × B(0, δ)`
  (`TauCeti.exists_homeomorph_inter_ball_prod_ball_of_injOn`). Compactness turns the continuous
  injection into an embedding, and the convergence of `Λ` shows that its image fills a
  neighbourhood of `0` in `C × F`: the points over `C'` are hit, and the others are limits of
  them. For `C = [0, ∞)`, `C' = (0, ∞)` and `e = 1` this is the half-ball chart
  (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`).
* **Collars from charts.** If a subset `B` of a space corresponds, under a homeomorphism `χ` from
  an open set `O` onto a space `Q`, to a subset `A` of `Q` with a collar in `Q`, then the points
  of `B` in `O` have a collar, in the sense of `TauCeti.IsCollar`, whose points of positive depth
  lie outside `B` (`TauCeti.exists_isCollar_of_homeomorph`). For the half-ball and its face, push
  the face into the half-ball along the first coordinate
  (`TauCeti.exists_isCollar_of_homeomorph_Ico_prod_ball`). This is the local collar of M. Brown's
  collaring theorem (`TauCeti.IsLocallyCollared`).

Together they produce local collars of a boundary from an injective reading of a compact space by
coordinates near a point of the boundary, which is how compactified spaces of trajectories are
shown to be collared along their once-broken trajectories. The corner models
`[0, δ) × [0, δ) × B(0, δ)` are treated in `TauCeti.Geometry.Manifold.Boundary.Collar.CornerBall`.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

variable {L F : Type*} [TopologicalSpace L] [NormedAddCommGroup F]

/-- **A local collar from a chart onto a collared model.** Let `χ` be a homeomorphism from an open
set `O` of `L` onto a space `Q`, carrying the points of `B` in `O` onto a subset `A` of `Q`, and
let `c` be a collar of `A` in `Q`. Then the points of `B` in `O` have a collar in `L`, the image of
`c` under `χ⁻¹`, whose points of positive depth lie outside `B`. -/
theorem exists_isCollar_of_homeomorph {Q : Type*} [TopologicalSpace Q] {B O : Set L}
    (hO : IsOpen O) (χ : O ≃ₜ Q) {A : Set Q} (hB : ∀ ρ : O, (ρ : L) ∈ B ↔ χ ρ ∈ A)
    {c : A × Ico (0 : ℝ) 1 → Q} (hc : IsCollar (Subtype.val : A → Q) c) :
    ∃ col : (Subtype.val ⁻¹' O : Set B) × Ico (0 : ℝ) 1 → L,
      IsCollar ((Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  -- The points of `B` in `O` are those of `A`, read in `χ`.
  let e : (Subtype.val ⁻¹' O : Set B) ≃ₜ A :=
    { toFun u := ⟨χ ⟨u, u.property⟩, (hB _).1 u.val.property⟩
      invFun a := ⟨⟨χ.symm a, (hB _).2 (by simp)⟩, (χ.symm a).property⟩
      left_inv u := by simp
      right_inv a := by simp
      continuous_toFun := (χ.continuous.comp ((continuous_subtypeVal.comp
        continuous_subtypeVal).subtype_mk _)).subtype_mk _
      continuous_invFun := ((continuous_subtypeVal.comp (χ.symm.continuous.comp
        continuous_subtypeVal)).subtype_mk _).subtype_mk _ }
  have hg : IsOpenEmbedding ((↑) ∘ χ.symm : Q → L) :=
    hO.isOpenEmbedding_subtypeVal.comp χ.symm.isOpenEmbedding
  have hcol := (hc.isOpenEmbedding_comp hg).comp_homeomorph e
  have hf : ((↑) ∘ χ.symm : Q → L) ∘ Subtype.val ∘ e =
      (Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B) := by
    funext u
    simp [e]
  refine ⟨_, hf ▸ hcol, fun q hq ↦ ?_⟩
  -- A point of the collar on `B` is read in `χ` on `A`, so it has depth `0`.
  obtain ⟨b, hb⟩ := hq
  have hbB : ((χ.symm (c (e q.1, q.2)) : O) : L) ∈ B := by
    have : ((χ.symm (c (e q.1, q.2)) : O) : L) = b := hb.symm
    exact this ▸ b.property
  have hA := (hB (χ.symm (c (e q.1, q.2)))).1 hbB
  rw [Homeomorph.apply_symm_apply] at hA
  exact hc.apply_mem_range_iff.1 ⟨⟨_, hA⟩, rfl⟩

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
  -- The half-ball is the product of its face with the depth `[0, 1)`, rescaled by `δ`.
  let A : Set (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)) := {s | (s : ℝ × F).1 = 0}
  let G : A × Ico (0 : ℝ) 1 ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)) :=
    { toFun q := ⟨(q.2 * δ, ((q.1 : Ico 0 δ ×ˢ ball (0 : F) δ) : ℝ × F).2),
        ⟨mul_nonneg q.2.property.1 hδ.le, mul_lt_of_lt_one_left hδ q.2.property.2⟩,
          (q.1 : Ico 0 δ ×ˢ ball (0 : F) δ).property.2⟩
      invFun s := (⟨⟨(0, (s : ℝ × F).2), ⟨le_rfl, hδ⟩, s.property.2⟩, rfl⟩,
        ⟨(s : ℝ × F).1 / δ, div_nonneg s.property.1.1 hδ.le, (div_lt_one hδ).2 s.property.1.2⟩)
      left_inv q := by
        refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext ?_ rfl)))
          (Subtype.ext (mul_div_cancel_right₀ _ hδ.ne'))
        exact q.1.property.symm
      right_inv s := Subtype.ext (Prod.ext (div_mul_cancel₀ _ hδ.ne') rfl)
      continuous_toFun := ((continuous_subtypeVal.comp continuous_snd).mul continuous_const
        |>.prodMk (continuous_snd.comp (continuous_subtypeVal.comp
          (continuous_subtypeVal.comp continuous_fst)))).subtype_mk _
      continuous_invFun := ((((continuous_const.prodMk (continuous_snd.comp
        continuous_subtypeVal)).subtype_mk _).subtype_mk _).prodMk
          (((continuous_fst.comp continuous_subtypeVal).div_const δ).subtype_mk _)) }
  refine exists_isCollar_of_homeomorph hO χ hB (A := A) (c := G) ⟨G.isOpenEmbedding, fun a ↦ ?_⟩
  refine Subtype.ext (Prod.ext ?_ rfl)
  simpa [G] using a.property.symm

variable [CompactSpace L] [T2Space L]

/-- **A chart onto `(C ∩ B(0, δ)) × B(0, δ)` from a locally injective map of a compact space.**
Let `L` be compact Hausdorff, `C` and `C'` sets of a real normed space `W` such that
`s + t • e ∈ C'` for `s ∈ C` and `t > 0`, and `Ξ : L → W × F` continuous and injective on an open
neighbourhood `O₁` of `w`, with first coordinate in `C` on `O₁` and `Ξ w = 0`. If the points `s`
near `0` with first coordinate in `C'` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s`
tends to `0`, then `Ξ` maps an open neighbourhood of `w` inside `O₁` homeomorphically onto
`(C ∩ B(0, δ)) × B(0, δ)` for some `δ > 0`. -/
theorem exists_homeomorph_inter_ball_prod_ball_of_injOn {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {C C' : Set W} {e : W} (hC : ∀ s ∈ C, ∀ t : ℝ, 0 < t → s + t • e ∈ C')
    {Ξ : L → W × F} {w : L} {O₁ : Set L} (hO₁ : IsOpen O₁) (hw : w ∈ O₁)
    (hcont : ContinuousOn Ξ O₁) (hinj : InjOn Ξ O₁) (hmem : ∀ ρ ∈ O₁, (Ξ ρ).1 ∈ C)
    (hw0 : Ξ w = 0) {Λ : W × F → L} (hΛ : Tendsto Λ (𝓝[Prod.fst ⁻¹' C'] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[Prod.fst ⁻¹' C'] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ ((C ∩ ball 0 δ) ×ˢ ball (0 : F) δ : Set (W × F))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ O₁ ∧ 0 < δ ∧ ∀ ρ, (χ ρ : W × F) = Ξ ρ := by
  -- A compact neighbourhood `N` of `w` inside `O₁`, on which `Ξ` is a closed embedding.
  obtain ⟨N, hNw, hNc, hNO⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds hw)
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  have hemb : IsEmbedding (N.domRestrict Ξ) :=
    ((hcont.mono hNO).domRestrict).isClosedEmbedding (hinj.mono hNO).injective |>.isEmbedding
  -- The points over `C'` near `0` are hit from the interior of `N`.
  obtain ⟨η, hη, hηN⟩ : ∃ η > 0, ∀ s : W × F, s.1 ∈ C' → ‖s‖ < η →
      Λ s ∈ interior N ∧ Ξ (Λ s) = s := by
    have := (hΛ.eventually (interior_mem_nhds.2 hNw)).and hΞΛ
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 this)
    exact ⟨η, hη, fun s hs hsη ↦ h (by rwa [dist_zero_right]) hs⟩
  -- So are those over `C` near `0`: they are limits of points over `C'` pushed along `e`, and the
  -- image of `N` is compact.
  have hfill : ∀ s : W × F, s.1 ∈ C → ‖s‖ < η → s ∈ Ξ '' N := by
    intro s hs hsη
    have ht : Tendsto (fun t : ℝ ↦ (s.1 + t • e, s.2)) (𝓝[>] 0) (𝓝 s) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      have : Continuous fun t : ℝ ↦ (s.1 + t • e, s.2) := by fun_prop
      simpa using this.tendsto 0
    refine (hNc.isCompact.image_of_continuousOn (hcont.mono hNO)).isClosed.mem_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin, ht.eventually (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 hsη))] with t ht₀ htη
    have h := hηN _ (hC s.1 hs t ht₀) (mem_ball_zero_iff.1 htη)
    exact ⟨_, interior_subset h.1, h.2⟩
  -- The points of `N` off its interior stay away from `0`.
  obtain ⟨η₂, hη₂, hη₂N⟩ : ∃ η₂ > 0, ∀ ρ ∈ N, ‖Ξ ρ‖ < η₂ → ρ ∈ interior N := by
    have hK := ((hNc.sdiff (isOpen_interior (s := N))).isCompact.image_of_continuousOn
      ((hcont.mono hNO).mono sdiff_subset)).isClosed
    have h0 : (0 : W × F) ∉ Ξ '' (N \ interior N) := by
      rintro ⟨ρ, hρ, hρ0⟩
      exact hρ.2 (hinj (hNO hρ.1) hw (hρ0.trans hw0.symm) ▸ mem_interior_iff_mem_nhds.2 hNw)
    obtain ⟨η₂, hη₂, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0
    exact ⟨η₂, hη₂, fun ρ hρ hρη ↦ by_contra fun h' ↦
      h (mem_ball_zero_iff.2 hρη) ⟨ρ, ⟨hρ, h'⟩, rfl⟩⟩
  set δ := min η η₂
  have hδ : 0 < δ := lt_min hη hη₂
  have hball (s : W × F) : s ∈ (C ∩ ball 0 δ) ×ˢ ball (0 : F) δ ↔ s.1 ∈ C ∧ ‖s‖ < δ := by
    rw [← mem_ball_zero_iff, show (0 : W × F) = (0, 0) from rfl, ← ball_prod_same]
    exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  -- The chart: the points of the interior of `N` whose image lies in `B(0, δ)`.
  set O := interior N ∩ Ξ ⁻¹' ball 0 δ
  have hOopen : IsOpen O := (hcont.mono (interior_subset.trans hNO)).isOpen_inter_preimage
    isOpen_interior isOpen_ball
  have hmaps (ρ : O) : Ξ ρ ∈ (C ∩ ball 0 δ) ×ˢ ball (0 : F) δ :=
    (hball _).2 ⟨hmem _ (hNO (interior_subset ρ.property.1)), mem_ball_zero_iff.1 ρ.property.2⟩
  have hsurj : Surjective fun ρ : O ↦
      (⟨Ξ ρ, hmaps ρ⟩ : ((C ∩ ball 0 δ) ×ˢ ball (0 : F) δ : Set (W × F))) := by
    rintro ⟨s, hs⟩
    obtain ⟨hsC, hsδ⟩ := (hball s).1 hs
    obtain ⟨ρ, hρN, rfl⟩ := hfill s hsC (hsδ.trans_le (min_le_left _ _))
    exact ⟨⟨ρ, hη₂N ρ hρN (hsδ.trans_le (min_le_right _ _)), mem_ball_zero_iff.2 hsδ⟩, rfl⟩
  have hembO : IsEmbedding fun ρ : O ↦
      (⟨Ξ ρ, hmaps ρ⟩ : ((C ∩ ball 0 δ) ×ˢ ball (0 : F) δ : Set (W × F))) :=
    (hemb.comp (IsEmbedding.inclusion (s := O) (t := N) fun _ h ↦ interior_subset h.1)).codRestrict
      _ hmaps
  exact ⟨O, δ, hembO.toHomeomorphOfSurjective hsurj, hOopen,
    ⟨mem_interior_iff_mem_nhds.2 hNw, by simp [hw0, hδ]⟩, fun _ h ↦ hNO (interior_subset h.1), hδ,
    fun ρ ↦ congrArg Subtype.val (IsEmbedding.toHomeomorphOfSurjective_apply _ _ ρ)⟩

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
  have hC (s : ℝ) (hs : s ∈ Ici 0) (t : ℝ) (ht : 0 < t) : s + t • (1 : ℝ) ∈ Ioi 0 := by
    simpa using add_pos_of_nonneg_of_pos (mem_Ici.1 hs) ht
  obtain ⟨O, δ, χ, hO, hwO, hOO₁, hδ, hχ⟩ :=
    exists_homeomorph_inter_ball_prod_ball_of_injOn hC hO₁ hw hcont hinj hnonneg hw0 hΛ hΞΛ
  -- On the nonnegative reals, the ball `B(0, δ)` is `[0, δ)`.
  have hIco : Ici (0 : ℝ) ∩ ball 0 δ = Ico 0 δ := by
    ext t
    simp only [mem_inter_iff, mem_Ici, mem_ball_zero_iff, Real.norm_eq_abs, mem_Ico]
    exact ⟨fun h ↦ ⟨h.1, (abs_of_nonneg h.1).symm.trans_lt h.2⟩,
      fun h ↦ ⟨h.1, (abs_of_nonneg h.1).trans_lt h.2⟩⟩
  exact ⟨O, δ, χ.trans (Homeomorph.setCongr (by rw [hIco])), hO, hwO, hOO₁, hδ, hχ⟩

end TauCeti
