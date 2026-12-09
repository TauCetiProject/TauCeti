/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall

/-!
# Corner-ball charts and local collars at corners

Let `F` be a normed group. The *corner ball* of radius `δ` is
`[0, δ) × [0, δ) × B(0, δ) ⊆ (ℝ × ℝ) × F`, and its points with a vanishing first or second
coordinate form its *faces*. It is the local model of a space with corners of codimension two
along a stratum modelled on `F`, such as a compactified space of trajectories at a trajectory
broken twice, where the two coordinates are the gluing parameters at the two breaks. This file
proves the two facts about the half-ball of `TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall`
for the corner ball.

* **Charts from compactness.** Let `L` be a compact Hausdorff space and `Ξ : L → (ℝ × ℝ) × F` a
  map that is continuous and injective on an open neighbourhood of `w`, with nonnegative first
  two coordinates there and `Ξ w = 0`. If the points near `0` with positive first two coordinates
  are hit, `Ξ (Λ s) = s`, by points `Λ s` that converge to `w` as `s` tends to `0`, then `Ξ`
  restricts to a homeomorphism from an open neighbourhood of `w` onto a corner ball
  (`TauCeti.exists_homeomorph_Ico_prod_Ico_prod_ball_of_injOn`). This is the case
  `C = [0, ∞)²`, `C' = (0, ∞)²`, `e = (1, 1)` of
  `TauCeti.exists_homeomorph_inter_ball_prod_ball_of_injOn`.
* **Collars from charts.** The union of the two faces of the corner ball is collared in it: a face
  point `(a, b, v)`, with `min a b = 0`, is pushed into the corner ball along the diagonal,
  `(a + τ, b + τ, v)` with `τ = t (δ - max a b)` at depth `t ∈ [0, 1)`; conversely a point
  `(a', b', v)` has depth `m / (δ - max a' b' + m)` over the face point `(a' - m, b' - m, v)`, where
  `m = min a' b'`. This is the bounded form of the diagonal collar of the quadrant
  (`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`). So if a subset `B` of a space corresponds,
  under a homeomorphism `χ` from an open set `O` onto the corner ball, to the union of its faces,
  then the points of `B` in `O` have a collar, in the sense of `TauCeti.IsCollar`, whose points of
  positive depth lie outside `B` (`TauCeti.exists_isCollar_of_homeomorph_Ico_prod_Ico_prod_ball`).
  This is the local collar of M. Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at a
  corner.

Together they produce local collars of a boundary at its corners from an injective reading of a
compact space by two depth coordinates and a transverse coordinate.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

variable {L F : Type*} [TopologicalSpace L] [NormedAddCommGroup F]

/-- The two nonnegative coordinates of a point of `B(0, δ)` in `ℝ × ℝ` with nonnegative
coordinates lie in `[0, δ)`. -/
private theorem inter_ball_eq_Ico_prod_Ico (δ : ℝ) :
    {s : ℝ × ℝ | 0 ≤ s.1 ∧ 0 ≤ s.2} ∩ ball 0 δ = Ico 0 δ ×ˢ Ico 0 δ := by
  rw [show (0 : ℝ × ℝ) = (0, 0) from rfl, ← ball_prod_same]
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, mem_prod, mem_ball_zero_iff, Real.norm_eq_abs, mem_Ico]
  constructor
  · rintro ⟨⟨h₁, h₂⟩, h₁δ, h₂δ⟩
    exact ⟨⟨h₁, (abs_of_nonneg h₁).symm.trans_lt h₁δ⟩, h₂, (abs_of_nonneg h₂).symm.trans_lt h₂δ⟩
  · rintro ⟨⟨h₁, h₁δ⟩, h₂, h₂δ⟩
    exact ⟨⟨h₁, h₂⟩, (abs_of_nonneg h₁).trans_lt h₁δ, (abs_of_nonneg h₂).trans_lt h₂δ⟩

variable (F) in
/-- The faces of the corner ball `[0, δ) × [0, δ) × B(0, δ)`: its points with a vanishing first or
second coordinate. -/
private def cornerBallFaces (δ : ℝ) :
    Set ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F)) :=
  {s | (s : (ℝ × ℝ) × F).1.1 = 0 ∨ (s : (ℝ × ℝ) × F).1.2 = 0}

/-- On the faces of the corner ball the smaller of the first two coordinates vanishes. -/
private theorem min_eq_zero_of_mem_cornerBallFaces {δ : ℝ}
    {s : ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F))}
    (hs : s ∈ cornerBallFaces F δ) :
    min (s : (ℝ × ℝ) × F).1.1 (s : (ℝ × ℝ) × F).1.2 = 0 := by
  have h₁ := s.property.1.1.1
  have h₂ := s.property.1.2.1
  rcases hs with h | h <;> simp [h, h₁, h₂]

/-- The first two coordinates of a point of the corner ball stay below `δ`. -/
private theorem sub_max_pos {δ : ℝ}
    (s : ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F))) :
    0 < δ - max (s : (ℝ × ℝ) × F).1.1 (s : (ℝ × ℝ) × F).1.2 :=
  sub_pos.2 (max_lt s.property.1.1.2 s.property.1.2.2)

/-- The first two coordinates of a point of the corner ball are nonnegative. -/
private theorem min_nonneg {δ : ℝ}
    (s : ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F))) :
    0 ≤ min (s : (ℝ × ℝ) × F).1.1 (s : (ℝ × ℝ) × F).1.2 :=
  le_min s.property.1.1.1 s.property.1.2.1

variable (F) in
/-- **The diagonal collar of the faces of the corner ball.** A face point `(a, b, v)` at depth
`t ∈ [0, 1)` goes to `(a + τ, b + τ, v)` with `τ = t (δ - max a b)`; a point `(a', b', v)` comes
from the face point `(a' - m, b' - m, v)` at depth `m / (δ - max a' b' + m)`, where
`m = min a' b'`. -/
private noncomputable def cornerBallFacesCollar (δ : ℝ) :
    cornerBallFaces F δ × Ico (0 : ℝ) 1 ≃ₜ
      ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F)) where
  toFun q :=
    let p : (ℝ × ℝ) × F := q.1.val
    let τ : ℝ := q.2 * (δ - max p.1.1 p.1.2)
    have hτ : 0 ≤ τ ∧ τ < δ - max p.1.1 p.1.2 :=
      ⟨mul_nonneg q.2.property.1 (sub_max_pos _).le,
        mul_lt_of_lt_one_left (sub_max_pos _) q.2.property.2⟩
    ⟨((p.1.1 + τ, p.1.2 + τ), p.2),
      ⟨⟨add_nonneg q.1.val.property.1.1.1 hτ.1, by linarith [le_max_left p.1.1 p.1.2]⟩,
        ⟨add_nonneg q.1.val.property.1.2.1 hτ.1, by linarith [le_max_right p.1.1 p.1.2]⟩⟩,
        q.1.val.property.2⟩
  invFun s :=
    let p : (ℝ × ℝ) × F := s
    let m : ℝ := min p.1.1 p.1.2
    have hm : m < δ - max p.1.1 p.1.2 + m := lt_add_of_pos_left _ (sub_max_pos s)
    (⟨⟨((p.1.1 - m, p.1.2 - m), p.2),
        ⟨⟨sub_nonneg.2 (min_le_left _ _), by linarith [min_nonneg s, s.property.1.1.2]⟩,
          ⟨sub_nonneg.2 (min_le_right _ _), by linarith [min_nonneg s, s.property.1.2.2]⟩⟩,
          s.property.2⟩, by
        rcases min_choice p.1.1 p.1.2 with h | h
        · exact Or.inl (by simp only [m, h, sub_self])
        · exact Or.inr (by simp only [m, h, sub_self])⟩,
      ⟨m / (δ - max p.1.1 p.1.2 + m), div_nonneg (min_nonneg s) ((min_nonneg s).trans hm.le),
        (div_lt_one ((min_nonneg s).trans_lt hm)).2 hm⟩)
  left_inv q := by
    obtain ⟨⟨⟨⟨⟨a, b⟩, v⟩, hs⟩, ha⟩, t⟩ := q
    have h0 : min a b = 0 := min_eq_zero_of_mem_cornerBallFaces ha
    have hg : 0 < δ - max a b := sub_max_pos ⟨((a, b), v), hs⟩
    -- Pushing both coordinates by `τ` adds `τ` to their minimum and to their maximum.
    have hmin (τ : ℝ) : min (a + τ) (b + τ) = τ := by rw [min_add_add_right, h0, zero_add]
    have hmax (τ : ℝ) : max (a + τ) (b + τ) = max a b + τ := max_add_add_right a b τ
    refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
    · simp [hmin]
    · simp only [hmin, hmax]
      rw [show ∀ x : ℝ, δ - (max a b + x) + x = δ - max a b from fun x ↦ by ring]
      exact mul_div_cancel_right₀ _ hg.ne'
  right_inv s := by
    obtain ⟨⟨⟨a, b⟩, v⟩, hs⟩ := s
    have hd : min a b < δ - max a b + min a b :=
      lt_add_of_pos_left _ (sub_max_pos ⟨((a, b), v), hs⟩)
    have h0 : 0 ≤ min a b := min_nonneg ⟨((a, b), v), hs⟩
    -- The face point has maximum `max a b - min a b`, so the push recovers `min a b`.
    have hτ : min a b / (δ - max a b + min a b) *
        (δ - max (a - min a b) (b - min a b)) = min a b := by
      rw [max_sub_sub_right, show δ - (max a b - min a b) = δ - max a b + min a b by ring]
      exact div_mul_cancel₀ _ (h0.trans_lt hd).ne'
    exact Subtype.ext (Prod.ext (Prod.ext (by simp [hτ]) (by simp [hτ])) rfl)
  continuous_toFun := by
    have h : Continuous fun q : cornerBallFaces F δ × Ico (0 : ℝ) 1 ↦ (q.1.val : (ℝ × ℝ) × F) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
    have h₁ := continuous_fst.comp (continuous_fst.comp h)
    have h₂ := continuous_snd.comp (continuous_fst.comp h)
    have hτ : Continuous fun q : cornerBallFaces F δ × Ico (0 : ℝ) 1 ↦
        (q.2 : ℝ) * (δ - max (q.1.val : (ℝ × ℝ) × F).1.1 (q.1.val : (ℝ × ℝ) × F).1.2) :=
      (continuous_subtypeVal.comp continuous_snd).mul (continuous_const.sub (h₁.max h₂))
    exact (((h₁.add hτ).prodMk (h₂.add hτ)).prodMk (continuous_snd.comp h)).subtype_mk _
  continuous_invFun := by
    have h₁ : Continuous fun s : ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F)) ↦
        (s : (ℝ × ℝ) × F).1.1 :=
      continuous_fst.comp (continuous_fst.comp continuous_subtypeVal)
    have h₂ : Continuous fun s : ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F)) ↦
        (s : (ℝ × ℝ) × F).1.2 :=
      continuous_snd.comp (continuous_fst.comp continuous_subtypeVal)
    refine Continuous.prodMk ((((h₁.sub (h₁.min h₂)).prodMk (h₂.sub (h₁.min h₂))).prodMk
      (continuous_snd.comp continuous_subtypeVal)).subtype_mk _ |>.subtype_mk _) ?_
    exact ((h₁.min h₂).div ((continuous_const.sub (h₁.max h₂)).add (h₁.min h₂))
      fun s ↦ ((min_nonneg s).trans_lt (lt_add_of_pos_left _ (sub_max_pos s))).ne').subtype_mk _

/-- **A local collar from a corner-ball chart.** Let `χ` be a homeomorphism from an open set `O` of
`L` onto the corner ball `[0, δ) × [0, δ) × B(0, δ)` that carries the points of `B` in `O` onto the
union of its two faces, the points with a vanishing first or second coordinate. Then the points of
`B` in `O` have a collar in `L`, pushing the faces into the corner ball along the diagonal of the
first two coordinates, whose points of positive depth lie outside `B`. -/
theorem exists_isCollar_of_homeomorph_Ico_prod_Ico_prod_ball {B O : Set L} (hO : IsOpen O)
    {δ : ℝ} (χ : O ≃ₜ ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F)))
    (hB : ∀ ρ : O, (ρ : L) ∈ B ↔
      (χ ρ : (ℝ × ℝ) × F).1.1 = 0 ∨ (χ ρ : (ℝ × ℝ) × F).1.2 = 0) :
    ∃ col : (Subtype.val ⁻¹' O : Set B) × Ico (0 : ℝ) 1 → L,
      IsCollar ((Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 :=
  -- At depth `0` the diagonal push is trivial.
  exists_isCollar_of_homeomorph hO χ hB ⟨(cornerBallFacesCollar F δ).isOpenEmbedding,
    fun a ↦ Subtype.ext (by simp [cornerBallFacesCollar])⟩

variable [CompactSpace L] [T2Space L]

/-- **A corner-ball chart from a locally injective map of a compact space.** Let `L` be compact
Hausdorff and `Ξ : L → (ℝ × ℝ) × F` continuous and injective on an open neighbourhood `O₁` of
`w`, with nonnegative first two coordinates on `O₁` and `Ξ w = 0`. If the points `s` near `0` with
positive first two coordinates are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to
`0`, then `Ξ` maps an open neighbourhood of `w` inside `O₁` homeomorphically onto a corner ball
`[0, δ) × [0, δ) × B(0, δ)`. -/
theorem exists_homeomorph_Ico_prod_Ico_prod_ball_of_injOn {Ξ : L → (ℝ × ℝ) × F} {w : L}
    {O₁ : Set L} (hO₁ : IsOpen O₁) (hw : w ∈ O₁) (hcont : ContinuousOn Ξ O₁)
    (hinj : InjOn Ξ O₁) (hnonneg : ∀ ρ ∈ O₁, 0 ≤ (Ξ ρ).1.1 ∧ 0 ≤ (Ξ ρ).1.2) (hw0 : Ξ w = 0)
    {Λ : (ℝ × ℝ) × F → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1.1 ∧ 0 < s.1.2}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1.1 ∧ 0 < s.1.2}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ)
      (χ : O ≃ₜ ((Ico 0 δ ×ˢ Ico 0 δ) ×ˢ ball (0 : F) δ : Set ((ℝ × ℝ) × F))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ O₁ ∧ 0 < δ ∧ ∀ ρ, (χ ρ : (ℝ × ℝ) × F) = Ξ ρ := by
  -- Pushing along the diagonal `(1, 1)` makes both coordinates positive.
  have hC (s : ℝ × ℝ) (hs : s ∈ {s : ℝ × ℝ | 0 ≤ s.1 ∧ 0 ≤ s.2}) (t : ℝ) (ht : 0 < t) :
      s + t • ((1, 1) : ℝ × ℝ) ∈ {s : ℝ × ℝ | 0 < s.1 ∧ 0 < s.2} :=
    ⟨by simpa using add_pos_of_nonneg_of_pos hs.1 ht,
      by simpa using add_pos_of_nonneg_of_pos hs.2 ht⟩
  obtain ⟨O, δ, χ, hO, hwO, hOO₁, hδ, hχ⟩ :=
    exists_homeomorph_inter_ball_prod_ball_of_injOn hC hO₁ hw hcont hinj hnonneg hw0 hΛ hΞΛ
  exact ⟨O, δ, χ.trans (Homeomorph.setCongr (by rw [inter_ball_eq_Ico_prod_Ico])), hO, hwO, hOO₁,
    hδ, hχ⟩

end TauCeti
