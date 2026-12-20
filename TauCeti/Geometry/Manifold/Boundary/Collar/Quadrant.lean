/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall

/-!
# Quadrant charts and local collars at corners

Let `F` be a metric space with a point `0`. A space locally modelled on the *quadrant*
`[0, ∞) × [0, ∞) × F` near a point has a *corner* there: its boundary, the points where one of the
two first coordinates vanishes, is the union of the two faces `{0} × [0, ∞) × F` and
`[0, ∞) × {0} × F`, which meet in `{0} × {0} × F`. Topologically a corner is no different from a
point of a face. The map

`(a, b, z) ↦ (min a b, a - b, z)`

is a homeomorphism of `ℝ × ℝ × F`, with inverse `(u, v, z) ↦ (u + max v 0, u + max (-v) 0, z)`,
which carries the closed quadrant onto the closed half-space `[0, ∞) × ℝ × F`, its boundary onto
the face `{0} × ℝ × F`, and the open quadrant onto the open half-space
(`TauCeti.quadrantFoldHomeomorph`). This file uses it to transfer the two facts of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` from half-balls to quadrants.

* **Charts from compactness at a corner.** Let `L` be a topological space, `w ∈ L` and
  `Ξ : L → ℝ × ℝ × F` a map that is continuous and injective on a compact neighbourhood of `w`,
  with both of its first two coordinates nonnegative there. Suppose that the points `s` of the open
  quadrant near `0` are hit, `Ξ (Λ s) = s`, by points `Λ s` that converge to `w` as `s` tends to
  `0`. Then an open neighbourhood of `w` is homeomorphic to a half-ball
  `[0, δ) × B(0, δ)` of `ℝ × (ℝ × F)`, by the folded map
  `ρ ↦ (min (Ξ ρ)₁ (Ξ ρ)₂, (Ξ ρ)₁ - (Ξ ρ)₂, (Ξ ρ)₃)`, whose first coordinate vanishes exactly where
  one of the first two coordinates of `Ξ` does
  (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn_quadrant`).
* **Collars at a corner.** If moreover a subset `B` of `L` is cut out near `w` by the vanishing of
  one of the first two coordinates of `Ξ`, as the boundary of a compactified space of trajectories
  is near a trajectory broken twice, then the points of `B` near `w` have a collar in `L` whose
  points of positive depth lie outside `B` (`TauCeti.exists_isCollar_of_injOn_quadrant`). This is
  the local collar of M. Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at a corner.

The two nonnegative coordinates are meant to be gluing parameters: near a trajectory broken twice,
a compactified space of Morse trajectories is read by the gluing parameters at the two breaks and
by coordinates on the twice-broken trajectories nearby.

The same corners occur in products without any chart.

* **Products of two collars.** In `(N₁ × [0, 1)) × (N₂ × [0, 1))`, the points at which one of the
  two depths vanishes are collared, for arbitrary topological spaces `N₁` and `N₂`
  (`TauCeti.isCollared_subtypeVal_setOf_eq_zero_or_eq_zero`): pushing a point of this boundary up
  the diagonal of the two depths is a homeomorphism from the boundary times `[0, 1)` onto the
  whole product.
* **Corners of products.** If `A ⊆ X` and `B ⊆ Y` are locally collared at `a` and `b`, then the
  boundary `A × Y ∪ X × B` of `X × Y` is locally collared at the corner `(a, b)`
  (`TauCeti.IsLocallyCollaredAt.subtypeVal_prod_univ_union_univ_prod`), since through the two
  local collars a neighbourhood of `(a, b)` is a product of two collars. This gives the local
  collars at corners that are products of a collared space with an interval, as near the
  half-trajectories of a Latour cell that stop at a sink.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

/-- **Folding the quadrant onto the half-space.** The homeomorphism
`(a, b, z) ↦ (min a b, a - b, z)` of `ℝ × (ℝ × E)`, with inverse
`(u, v, z) ↦ (u + max v 0, u + max (-v) 0, z)`. It carries the open quadrant `0 < a, 0 < b` onto
the open half-space `0 < u` (`TauCeti.preimage_quadrantFoldHomeomorph_setOf_pos`). -/
def quadrantFoldHomeomorph (E : Type*) [TopologicalSpace E] : ℝ × (ℝ × E) ≃ₜ ℝ × (ℝ × E) where
  toFun s := (min s.1 s.2.1, s.1 - s.2.1, s.2.2)
  invFun s := (s.1 + max s.2.1 0, s.1 + max (-s.2.1) 0, s.2.2)
  left_inv s := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rcases le_total s.1 s.2.1 with h | h <;> simp [h]
  right_inv s := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rcases le_total s.2.1 0 with h | h <;> simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `TauCeti.quadrantFoldHomeomorph` sends `(a, b, z)` to `(min a b, a - b, z)`. -/
@[simp]
theorem quadrantFoldHomeomorph_apply {E : Type*} [TopologicalSpace E] (s : ℝ × (ℝ × E)) :
    quadrantFoldHomeomorph E s = (min s.1 s.2.1, s.1 - s.2.1, s.2.2) :=
  (rfl)

/-- The inverse of `TauCeti.quadrantFoldHomeomorph` sends `(u, v, z)` to
`(u + max v 0, u + max (-v) 0, z)`. -/
@[simp]
theorem quadrantFoldHomeomorph_symm_apply {E : Type*} [TopologicalSpace E] (s : ℝ × (ℝ × E)) :
    (quadrantFoldHomeomorph E).symm s = (s.1 + max s.2.1 0, s.1 + max (-s.2.1) 0, s.2.2) :=
  (rfl)

/-- `TauCeti.quadrantFoldHomeomorph` carries the open quadrant `0 < a, 0 < b` onto the open
half-space `0 < u`. -/
theorem preimage_quadrantFoldHomeomorph_setOf_pos {E : Type*} [TopologicalSpace E] :
    quadrantFoldHomeomorph E ⁻¹' {s | 0 < s.1} = {s | 0 < s.1 ∧ 0 < s.2.1} := by
  ext s
  simp [lt_min_iff]

variable {L F : Type*} [TopologicalSpace L] [MetricSpace F] [Zero F]

/-- **A half-ball chart at a corner, from a locally injective map.** Let `Ξ : L → ℝ × (ℝ × F)` be
continuous and injective on a compact neighbourhood `N` of `w`, with nonnegative first two
coordinates on `N`. If the points `s` of
the open quadrant `0 < s₁, 0 < s₂` near `0` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as
`s` tends to `0` (so that `Ξ w = 0`), then the folded map

`ρ ↦ (min (Ξ ρ)₁ (Ξ ρ)₂, (Ξ ρ)₁ - (Ξ ρ)₂, (Ξ ρ)₃)`

maps an open neighbourhood of `w` inside `N` homeomorphically onto a half-ball
`[0, δ) × B(0, δ)`, and its first coordinate vanishes exactly where one of the first two
coordinates of `Ξ` does. -/
theorem exists_homeomorph_Ico_prod_ball_of_injOn_quadrant {Ξ : L → ℝ × (ℝ × F)} {w : L}
    {N : Set L} (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hnonneg : ∀ ρ ∈ N, 0 ≤ (Ξ ρ).1 ∧ 0 ≤ (Ξ ρ).2.1)
    {Λ : ℝ × (ℝ × F) → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : ℝ × F) δ : Set (ℝ × (ℝ × F)))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧
      (∀ ρ, (χ ρ : ℝ × (ℝ × F)) = (min (Ξ ρ).1 (Ξ ρ).2.1, (Ξ ρ).1 - (Ξ ρ).2.1, (Ξ ρ).2.2)) ∧
      ∀ ρ, (χ ρ : ℝ × (ℝ × F)).1 = 0 ↔ (Ξ ρ).1 = 0 ∨ (Ξ ρ).2.1 = 0 := by
  -- Fold the quadrant onto the half-space, and read `Ξ` through the fold. The unfolding carries
  -- the open half-space near `0` into the open quadrant near `0`.
  have hU : Tendsto (quadrantFoldHomeomorph F).symm (𝓝[{s | 0 < s.1}] 0)
      (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((quadrantFoldHomeomorph F).symm.continuous.tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
    rw [← preimage_quadrantFoldHomeomorph_setOf_pos, mem_preimage, Homeomorph.apply_symm_apply]
    exact hs
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ := exists_homeomorph_Ico_prod_ball_of_injOn
    (Ξ := quadrantFoldHomeomorph F ∘ Ξ) hNw hNc
    ((quadrantFoldHomeomorph F).continuous.comp_continuousOn hcont)
    ((quadrantFoldHomeomorph F).injective.comp_injOn hinj)
    (fun ρ hρ ↦ le_min (hnonneg ρ hρ).1 (hnonneg ρ hρ).2)
    (Λ := Λ ∘ (quadrantFoldHomeomorph F).symm) (hΛ.comp hU)
    ((hU.eventually hΞΛ).mono fun s hs ↦ by simp only [comp_apply, hs, Homeomorph.apply_symm_apply])
  refine ⟨O, δ, χ, hO, hwO, hON, hδ, hχ, fun ρ ↦ ?_⟩
  -- On the closed quadrant, `min a b` vanishes exactly on the two faces.
  obtain ⟨ha, hb⟩ := hnonneg ρ (hON ρ.property)
  rw [hχ]
  exact min_eq_iff.trans ⟨Or.imp And.left And.left,
    Or.imp (fun h ↦ ⟨h, h ▸ hb⟩) (fun h ↦ ⟨h, h ▸ ha⟩)⟩

/-- **Local collars at a corner.** Let `B ⊆ L`, `w` a point of `B`, and `Ξ : L → ℝ × (ℝ × F)`
continuous and injective on a compact neighbourhood `N` of `w`, with nonnegative first two
coordinates on `N`, such that a point of `N` lies in `B` exactly when one
of the first two coordinates of `Ξ` vanishes there. If the points `s` of the open
quadrant near `0` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0`, then `w`
has an open neighbourhood `U` in `B` with a collar `U × [0, 1) → L`, in the sense of
`TauCeti.IsCollar`, whose points of positive depth lie outside `B`. This is the condition of
M. Brown's local collars (`TauCeti.IsLocallyCollared`) at `w`. -/
theorem exists_isCollar_of_injOn_quadrant {B : Set L} {Ξ : L → ℝ × (ℝ × F)} {w : B}
    {N : Set L} (hNw : N ∈ 𝓝 (w : L)) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N)
    (hinj : InjOn Ξ N) (hnonneg : ∀ ρ ∈ N, 0 ≤ (Ξ ρ).1 ∧ 0 ≤ (Ξ ρ).2.1)
    (hB : ∀ ρ ∈ N, ρ ∈ B ↔ (Ξ ρ).1 = 0 ∨ (Ξ ρ).2.1 = 0)
    {Λ : ℝ × (ℝ × F) → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0, Ξ (Λ s) = s) :
    ∃ U : Set B, IsOpen U ∧ w ∈ U ∧
      ∃ col : U × Ico (0 : ℝ) 1 → L, IsCollar (Subtype.val ∘ ((↑) : U → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  obtain ⟨O, δ, χ, hO, hwO, hON, -, -, hface⟩ :=
    exists_homeomorph_Ico_prod_ball_of_injOn_quadrant hNw hNc hcont hinj hnonneg hΛ hΞΛ
  obtain ⟨col, hcol, hpos⟩ := hO.exists_isCollar_of_homeomorph_Ico_prod_ball χ
    fun ρ ↦ (hB ρ (hON ρ.property)).trans (hface ρ).symm
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO, col, hcol, hpos⟩

/-! ### The boundary of a product of two collars -/

section ProdCollar

/-- Pushing two depths `t₁, t₂ ∈ [0, 1)`, one of which vanishes, up the diagonal by
`r (1 - t₁ - t₂)` for `r ∈ [0, 1)` keeps them in `[0, 1)`. -/
private theorem add_mul_sub_sub_mem_Ico {t₁ t₂ r : ℝ} (h₁ : t₁ ∈ Ico (0 : ℝ) 1)
    (h₂ : t₂ ∈ Ico (0 : ℝ) 1) (h : t₁ = 0 ∨ t₂ = 0) (hr : r ∈ Ico (0 : ℝ) 1) :
    t₁ + r * (1 - t₁ - t₂) ∈ Ico (0 : ℝ) 1 := by
  have hlt : t₁ + t₂ < 1 := by
    rcases h with h | h <;> rw [h] <;> linarith [h₁.2, h₂.2]
  exact ⟨by nlinarith [h₁.1, hr.1], by nlinarith [h₂.1, hr.2]⟩

/-- For two depths `t₁, t₂ ∈ [0, 1)`, the denominator `1 - max t₁ t₂ + min t₁ t₂` is positive. -/
private theorem sub_max_add_min_pos {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Ico (0 : ℝ) 1)
    (h₂ : t₂ ∈ Ico (0 : ℝ) 1) : 0 < 1 - max t₁ t₂ + min t₁ t₂ := by
  linarith [max_lt h₁.2 h₂.2, le_min h₁.1 h₂.1]

/-- For two depths `t₁, t₂ ∈ [0, 1)`, the ratio `min t₁ t₂ / (1 - max t₁ t₂ + min t₁ t₂)` lies in
`[0, 1)`. -/
private theorem min_div_sub_max_add_min_mem_Ico {t₁ t₂ : ℝ} (h₁ : t₁ ∈ Ico (0 : ℝ) 1)
    (h₂ : t₂ ∈ Ico (0 : ℝ) 1) :
    min t₁ t₂ / (1 - max t₁ t₂ + min t₁ t₂) ∈ Ico (0 : ℝ) 1 := by
  have hd := sub_max_add_min_pos h₁ h₂
  refine ⟨div_nonneg (le_min h₁.1 h₂.1) hd.le, (div_lt_one hd).2 ?_⟩
  linarith [max_lt h₁.2 h₂.2]

variable (N₁ N₂ : Type*) [TopologicalSpace N₁] [TopologicalSpace N₂]

/-- **The corner of a product of two collars.** In `(N₁ × [0, 1)) × (N₂ × [0, 1))`, the boundary
`B` of the points at which one of the two depths `t₁`, `t₂` vanishes has `B × [0, 1)` as a
neighbourhood: the map `((n₁, t₁), (n₂, t₂)), r ↦ ((n₁, t₁ + δ), (n₂, t₂ + δ))`, with
`δ = r (1 - t₁ - t₂)`, which pushes a point of `B` up the diagonal, is a homeomorphism
`B × [0, 1) ≃ₜ (N₁ × [0, 1)) × (N₂ × [0, 1))`. Its inverse subtracts `m = min t₁ t₂` from both
depths and reads `r = m / (1 - max t₁ t₂ + m)`. This is the analogue, for the bounded depths of two
collars and arbitrary factors `N₁` and `N₂`, of the diagonal homeomorphism of the quadrant
`[0, ∞)ⁿ` (`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`). -/
private noncomputable def prodCollarCornerHomeomorph :
    {p : (N₁ × Ico (0 : ℝ) 1) × (N₂ × Ico (0 : ℝ) 1) | (p.1.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 0} ×
      Ico (0 : ℝ) 1 ≃ₜ (N₁ × Ico (0 : ℝ) 1) × (N₂ × Ico (0 : ℝ) 1) where
  toFun q := ((q.1.val.1.1, ⟨q.1.val.1.2 + q.2 * (1 - q.1.val.1.2 - q.1.val.2.2),
      add_mul_sub_sub_mem_Ico q.1.val.1.2.property q.1.val.2.2.property q.1.property
        q.2.property⟩),
    (q.1.val.2.1, ⟨q.1.val.2.2 + q.2 * (1 - q.1.val.1.2 - q.1.val.2.2), by
      have := add_mul_sub_sub_mem_Ico q.1.val.2.2.property q.1.val.1.2.property
        q.1.property.symm q.2.property
      rwa [sub_right_comm] at this⟩))
  invFun p := (⟨((p.1.1, ⟨p.1.2 - min (p.1.2 : ℝ) p.2.2,
        sub_nonneg.2 (min_le_left _ _), by
          linarith [p.1.2.property.2, le_min p.1.2.property.1 p.2.2.property.1]⟩),
      (p.2.1, ⟨p.2.2 - min (p.1.2 : ℝ) p.2.2,
        sub_nonneg.2 (min_le_right _ _), by
          linarith [p.2.2.property.2, le_min p.1.2.property.1 p.2.2.property.1]⟩)), by
        rcases le_total (p.1.2 : ℝ) p.2.2 with h | h
        · exact Or.inl (by simp [min_eq_left h])
        · exact Or.inr (by simp [min_eq_right h])⟩,
    ⟨min (p.1.2 : ℝ) p.2.2 / (1 - max (p.1.2 : ℝ) p.2.2 + min (p.1.2 : ℝ) p.2.2),
      min_div_sub_max_add_min_mem_Ico p.1.2.property p.2.2.property⟩)
  left_inv q := by
    obtain ⟨⟨⟨⟨n₁, ⟨t₁, ht₁⟩⟩, ⟨n₂, ⟨t₂, ht₂⟩⟩⟩, h⟩, ⟨r, hr⟩⟩ := q
    replace h : t₁ = 0 ∨ t₂ = 0 := h
    -- One depth vanishes, so the pushed depths have minimum `δ` and maximum `t₁ + t₂ + δ`.
    have hd : 0 < 1 - t₁ - t₂ := by
      rcases h with rfl | rfl <;> linarith [ht₁.2, ht₂.2]
    have hmin : min (t₁ + r * (1 - t₁ - t₂)) (t₂ + r * (1 - t₁ - t₂)) = r * (1 - t₁ - t₂) := by
      rcases h with rfl | rfl <;> simp [ht₁.1, ht₂.1]
    have hmax : max (t₁ + r * (1 - t₁ - t₂)) (t₂ + r * (1 - t₁ - t₂)) =
        t₁ + t₂ + r * (1 - t₁ - t₂) := by
      rcases h with rfl | rfl <;> simp [ht₁.1, ht₂.1]
    refine Prod.ext (Subtype.ext (Prod.ext (Prod.ext rfl (Subtype.ext ?_))
      (Prod.ext rfl (Subtype.ext ?_)))) (Subtype.ext ?_)
    · simp only [hmin]
      ring
    · simp only [hmin]
      ring
    · simp only [hmin, hmax]
      rw [show 1 - (t₁ + t₂ + r * (1 - t₁ - t₂)) + r * (1 - t₁ - t₂) = 1 - t₁ - t₂ by ring,
        mul_div_assoc, div_self hd.ne', mul_one]
  right_inv p := by
    obtain ⟨⟨n₁, ⟨t₁, ht₁⟩⟩, ⟨n₂, ⟨t₂, ht₂⟩⟩⟩ := p
    have hd := sub_max_add_min_pos ht₁ ht₂
    -- The two reduced depths add up to `max t₁ t₂ - min t₁ t₂`.
    have hsum : t₁ - min t₁ t₂ + (t₂ - min t₁ t₂) = max t₁ t₂ - min t₁ t₂ := by
      rcases le_total t₁ t₂ with h | h <;> simp [h]
    have hδ : min t₁ t₂ / (1 - max t₁ t₂ + min t₁ t₂) *
        (1 - (t₁ - min t₁ t₂) - (t₂ - min t₁ t₂)) = min t₁ t₂ := by
      rw [sub_sub, hsum, show 1 - (max t₁ t₂ - min t₁ t₂) = 1 - max t₁ t₂ + min t₁ t₂ by ring]
      field_simp
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Prod.ext rfl (Subtype.ext ?_)) <;>
      simp only [hδ, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.prodMk (Continuous.subtype_mk (by fun_prop) _)
      (Continuous.subtype_mk (Continuous.div (by fun_prop) (by fun_prop) fun p ↦
        (sub_max_add_min_pos p.1.2.property p.2.2.property).ne') _)

/-- **The boundary of a product of two collars is collared.** In
`(N₁ × [0, 1)) × (N₂ × [0, 1))`, the points at which one of the two depths vanishes, the union of
the faces `(N₁ × {0}) × (N₂ × [0, 1))` and `(N₁ × [0, 1)) × (N₂ × {0})` meeting in the corner
`(N₁ × {0}) × (N₂ × {0})`, have a collar. Near the corner this is the collar of the boundary of
the quadrant `[0, 1)²` pushed up the diagonal. -/
theorem isCollared_subtypeVal_setOf_eq_zero_or_eq_zero :
    IsCollared (Subtype.val :
      {p : (N₁ × Ico (0 : ℝ) 1) × (N₂ × Ico (0 : ℝ) 1) | (p.1.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 0} →
        (N₁ × Ico (0 : ℝ) 1) × (N₂ × Ico (0 : ℝ) 1)) :=
  isCollared_iff.2 ⟨prodCollarCornerHomeomorph N₁ N₂,
    (prodCollarCornerHomeomorph N₁ N₂).isOpenEmbedding,
    fun _ ↦ Prod.ext (Prod.ext rfl (Subtype.ext (by simp [prodCollarCornerHomeomorph])))
      (Prod.ext rfl (Subtype.ext (by simp [prodCollarCornerHomeomorph])))⟩

variable {N₁ N₂} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Local collars at the corners of a product.** Let `A ⊆ X` and `B ⊆ Y` be locally collared at
`a` and at `b`, in the sense of M. Brown (`TauCeti.IsLocallyCollaredAt`). Then the boundary
`A × Y ∪ X × B` of the product is locally collared at the corner `(a, b)`. Through the two local
collars, a neighbourhood of `(a, b)` in `X × Y` is a product of two collars, whose boundary is
collared (`TauCeti.isCollared_subtypeVal_setOf_eq_zero_or_eq_zero`). -/
theorem IsLocallyCollaredAt.subtypeVal_prod_univ_union_univ_prod {A : Set X} {B : Set Y}
    {a : A} {b : B} (hA : IsLocallyCollaredAt (Subtype.val : A → X) a)
    (hB : IsLocallyCollaredAt (Subtype.val : B → Y) b) :
    IsLocallyCollaredAt (Subtype.val : ↥(A ×ˢ (univ : Set Y) ∪ (univ : Set X) ×ˢ B) → X × Y)
      ⟨((a : X), (b : Y)), Or.inl ⟨a.property, mem_univ _⟩⟩ := by
  obtain ⟨U₁, -, ha, c₁, hc₁, hc₁0⟩ := isLocallyCollaredAt_iff.1 hA
  obtain ⟨U₂, -, hb, c₂, hc₂, hc₂0⟩ := isLocallyCollaredAt_iff.1 hB
  -- The product of the two local collars is an open embedding, through which the boundary of the
  -- product is the boundary of the product of the two collars.
  have hκ := hc₁.isOpenEmbedding.prodMap hc₂.isOpenEmbedding
  have hS : Prod.map c₁ c₂ ⁻¹' (A ×ˢ univ ∪ univ ×ˢ B) =
      {p : (U₁ × Ico (0 : ℝ) 1) × (U₂ × Ico (0 : ℝ) 1) | (p.1.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 0} := by
    ext ⟨⟨u₁, t₁⟩, ⟨u₂, t₂⟩⟩
    simp only [mem_preimage, Prod.map_apply, mem_union, mem_prod, mem_univ, and_true, true_and,
      mem_ofPred_eq]
    refine or_congr ⟨fun h ↦ hc₁0 (u₁, t₁) ⟨⟨_, h⟩, rfl⟩, fun h ↦ ?_⟩
      ⟨fun h ↦ hc₂0 (u₂, t₂) ⟨⟨_, h⟩, rfl⟩, fun h ↦ ?_⟩
    · obtain rfl : t₁ = ⟨0, by norm_num⟩ := Subtype.ext h
      rw [hc₁.apply_zero]
      exact u₁.val.property
    · obtain rfl : t₂ = ⟨0, by norm_num⟩ := Subtype.ext h
      rw [hc₂.apply_zero]
      exact u₂.val.property
  have hcorner : ∀ (D : Set ((U₁ × Ico (0 : ℝ) 1) × (U₂ × Ico (0 : ℝ) 1))), D =
      {p : (U₁ × Ico (0 : ℝ) 1) × (U₂ × Ico (0 : ℝ) 1) | (p.1.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 0} →
      ∀ (p : (U₁ × Ico (0 : ℝ) 1) × (U₂ × Ico (0 : ℝ) 1)) (hp : p ∈ D),
        IsLocallyCollaredAt (Subtype.val : D → _) ⟨p, hp⟩ := by
    rintro D rfl p hp
    have h := (isCollared_subtypeVal_setOf_eq_zero_or_eq_zero U₁ U₂).isLocallyCollared
    exact isLocallyCollaredAt_iff.2 (isLocallyCollared_iff.1 h ⟨p, hp⟩)
  have hp : Prod.map c₁ c₂ ((⟨a, ha⟩, ⟨0, by norm_num⟩), (⟨b, hb⟩, ⟨0, by norm_num⟩)) =
      ((a : X), (b : Y)) := by
    simp only [Prod.map_apply, hc₁.apply_zero, hc₂.apply_zero, Function.comp_apply]
  have h := (hcorner _ hS _ (by rw [mem_preimage, hp]; exact Or.inl ⟨a.property, mem_univ _⟩))
    |>.subtypeVal_of_preimage hκ
  convert h using 2
  exact Subtype.ext hp.symm

end ProdCollar

end TauCeti
