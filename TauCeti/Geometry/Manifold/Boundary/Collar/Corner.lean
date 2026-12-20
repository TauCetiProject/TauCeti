/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global

/-!
# Collars at the corners of products

A product of two spaces with boundary has corners, where the two boundaries meet. This file shows,
without any chart, that the boundary of a product is collared near its corners.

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

## Main results

* `TauCeti.isCollared_subtypeVal_setOf_eq_zero_or_eq_zero`: the boundary of a product of two
  collars is collared.
* `TauCeti.IsLocallyCollaredAt.subtypeVal_prod_univ_union_univ_prod`: local collars at the
  corners of a product.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. (2) **75** (1962),
  331–341 (local collars).
-/

public section

open Set

namespace TauCeti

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
  have hp : Prod.map c₁ c₂ ((⟨a, ha⟩, ⟨0, by norm_num⟩), (⟨b, hb⟩, ⟨0, by norm_num⟩)) =
      ((a : X), (b : Y)) := by
    simp only [Prod.map_apply, hc₁.apply_zero, hc₂.apply_zero, Function.comp_apply]
  -- The boundary of the product of the two collars is collared, in particular at the corner.
  have h := (isCollared_subtypeVal_setOf_eq_zero_or_eq_zero U₁ U₂).isLocallyCollared
  have hcorner := isLocallyCollaredAt_iff.2 (isLocallyCollared_iff.1 h
    ⟨((⟨a, ha⟩, ⟨0, by norm_num⟩), (⟨b, hb⟩, ⟨0, by norm_num⟩)), Or.inl rfl⟩)
  exact hcorner.subtypeVal_of_preimage hS hp hκ

end TauCeti
