/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Cluster.BFZ.Quiver.Basic

import Mathlib.Tactic.FinCases

/-!
# Concatenation and subword mutation localization for BFZ quivers

Amalgamating the BFZ quivers `Q(w₁)` and `Q(w₂)` along the shared boundary `w₁.bfzRightBoundary i`
and `w₂.bfzLeftBoundary i` and defrosting the internal boundary vertices yields `Q(w₁ ++ w₂)`.

Decomposing a word as `u ++ v ++ t` identifies `Q(u ++ v ++ t)` with the defrosting of the
triple amalgamation of `Q(u)`, `Q(v)`, and `Q(t)`. By `WeightedIceQuiver.defrost_mutation` and
`WeightedIceQuiver.mutation_amalgamate`, any sequence of mutations at exchangeable vertices of
the subword `v` commutes with this amalgamation and leaves the remaining factors `Q(u)` and
`Q(t)` unchanged.

## References

* A. Berenstein, S. Fomin and A. Zelevinsky, *Cluster algebras III: Upper bounds and double
  Bruhat cells*, Duke Mathematical Journal 126 (2005), §§2.2–2.3.
* V. Fock and A. Goncharov, *Cluster X-varieties, amalgamation, and Poisson–Lie groups*,
  Algebra, Arithmetic, and Geometry (2009), §3.2.
* A. Goncharov and L. Shen, *Quantum geometry of moduli spaces of local systems and
  representation theory*, §11.2.1 and §11.3.
-/

public section

namespace List

open TauCeti

variable {I : Type*} [DecidableEq I]

/-! ### Concatenation embeddings and amalgamation -/

/-- Embed vertices of `w₁` into vertices of `w₁ ++ w₂` by preserving colour and level. -/
def bfzAppendLeftEmb (w₁ w₂ : List (I ⊕ I)) : w₁.BfzVertex ↪ (w₁ ++ w₂).BfzVertex where
  toFun v := ⟨v.color, v.level, by
    simpa only [bfzColorCount_append] using Nat.le_add_right_of_le v.level_le⟩
  inj' u v h := by
    rw [BfzVertex.ext_iff] at h ⊢
    exact h

@[simp]
theorem color_bfzAppendLeftEmb (w₁ w₂ : List (I ⊕ I)) (v : w₁.BfzVertex) :
    (w₁.bfzAppendLeftEmb w₂ v).color = v.color := (rfl)

@[simp]
theorem level_bfzAppendLeftEmb (w₁ w₂ : List (I ⊕ I)) (v : w₁.BfzVertex) :
    (w₁.bfzAppendLeftEmb w₂ v).level = v.level := (rfl)

/-- The left factor covers levels at or below its final level for each colour. -/
theorem mem_range_bfzAppendLeftEmb_iff (w₁ w₂ : List (I ⊕ I)) (v : (w₁ ++ w₂).BfzVertex) :
    v ∈ Set.range (w₁.bfzAppendLeftEmb w₂) ↔ v.level ≤ w₁.bfzColorCount v.color := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [color_bfzAppendLeftEmb, level_bfzAppendLeftEmb] using x.level_le
  · intro h
    exact ⟨⟨v.color, v.level, h⟩, BfzVertex.ext rfl rfl⟩

@[simp]
theorem bfzAppendLeftEmb_leftBoundary (w₁ w₂ : List (I ⊕ I)) (i : I) :
    w₁.bfzAppendLeftEmb w₂ (w₁.bfzLeftBoundary i) = (w₁ ++ w₂).bfzLeftBoundary i := by
  rw [BfzVertex.ext_iff]
  simp

/-- Embed vertices of `w₂` into vertices of `w₁ ++ w₂` by shifting each colour's level by
its count in `w₁`. -/
def bfzAppendRightEmb (w₁ w₂ : List (I ⊕ I)) : w₂.BfzVertex ↪ (w₁ ++ w₂).BfzVertex where
  toFun v := ⟨v.color, w₁.bfzColorCount v.color + v.level, by
    simpa only [bfzColorCount_append] using Nat.add_le_add_left v.level_le _⟩
  inj' u v h := by
    rw [BfzVertex.ext_iff] at h ⊢
    obtain ⟨hc, hl⟩ := h
    dsimp only at hc hl
    rw [hc] at hl
    exact ⟨hc, Nat.add_left_cancel hl⟩

@[simp]
theorem color_bfzAppendRightEmb (w₁ w₂ : List (I ⊕ I)) (v : w₂.BfzVertex) :
    (w₁.bfzAppendRightEmb w₂ v).color = v.color := (rfl)

@[simp]
theorem level_bfzAppendRightEmb (w₁ w₂ : List (I ⊕ I)) (v : w₂.BfzVertex) :
    (w₁.bfzAppendRightEmb w₂ v).level = w₁.bfzColorCount v.color + v.level := (rfl)

/-- The right factor covers levels at or above the final level of the left factor. -/
theorem mem_range_bfzAppendRightEmb_iff (w₁ w₂ : List (I ⊕ I)) (v : (w₁ ++ w₂).BfzVertex) :
    v ∈ Set.range (w₁.bfzAppendRightEmb w₂) ↔ w₁.bfzColorCount v.color ≤ v.level := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [color_bfzAppendRightEmb, level_bfzAppendRightEmb, Nat.le_add_right]
  · intro h
    have hv := v.level_le
    rw [bfzColorCount_append] at hv
    refine ⟨⟨v.color, v.level - w₁.bfzColorCount v.color, by omega⟩, BfzVertex.ext rfl ?_⟩
    rw [level_bfzAppendRightEmb]
    exact Nat.add_sub_of_le h

@[simp]
theorem bfzAppendRightEmb_rightBoundary (w₁ w₂ : List (I ⊕ I)) (i : I) :
    w₁.bfzAppendRightEmb w₂ (w₂.bfzRightBoundary i) = (w₁ ++ w₂).bfzRightBoundary i := by
  rw [BfzVertex.ext_iff]
  simp [bfzColorCount_append]

/-- Concatenation identifies the right boundary of `w₁` with the left boundary of `w₂` at every
colour. -/
theorem bfzAppendLeftEmb_rightBoundary_eq_appendRightEmb_leftBoundary
    (w₁ w₂ : List (I ⊕ I)) (i : I) :
    w₁.bfzAppendLeftEmb w₂ (w₁.bfzRightBoundary i) =
      w₁.bfzAppendRightEmb w₂ (w₂.bfzLeftBoundary i) := by
  rw [BfzVertex.ext_iff]
  simp

/-- Embed exchangeable vertices of `w₁` into exchangeable vertices of `w₁ ++ w₂`. -/
def bfzAppendLeftExchangeableEmb (w₁ w₂ : List (I ⊕ I)) :
    w₁.BfzExchangeable ↪ (w₁ ++ w₂).BfzExchangeable :=
  (w₁.bfzAppendLeftEmb w₂).subtypeMap fun {v} hv ↦ by
    rw [BfzVertex.isExchangeable_iff] at hv
    rw [BfzVertex.isExchangeable_iff, color_bfzAppendLeftEmb, level_bfzAppendLeftEmb,
      bfzColorCount_append]
    exact ⟨hv.1, Nat.lt_add_right _ hv.2⟩

@[simp]
theorem bfzAppendLeftExchangeableEmb_val (w₁ w₂ : List (I ⊕ I)) (v : w₁.BfzExchangeable) :
    (w₁.bfzAppendLeftExchangeableEmb w₂ v).val = w₁.bfzAppendLeftEmb w₂ v.val := (rfl)

/-- The exchangeable vertices from the left factor lie strictly below the shared boundary. -/
theorem mem_range_bfzAppendLeftExchangeableEmb_iff (w₁ w₂ : List (I ⊕ I))
    (v : (w₁ ++ w₂).BfzExchangeable) :
    v ∈ Set.range (w₁.bfzAppendLeftExchangeableEmb w₂) ↔
      v.val.level < w₁.bfzColorCount v.val.color := by
  constructor
  · rintro ⟨x, rfl⟩
    simpa only [bfzAppendLeftExchangeableEmb_val, color_bfzAppendLeftEmb, level_bfzAppendLeftEmb]
      using ((BfzVertex.isExchangeable_iff x.val).mp x.property).2
  · intro h
    obtain ⟨x, hx⟩ := (mem_range_bfzAppendLeftEmb_iff w₁ w₂ v.val).2 h.le
    have hv := v.property.level_pos
    rw [← hx, level_bfzAppendLeftEmb] at hv h
    rw [color_bfzAppendLeftEmb] at h
    exact ⟨⟨x, (BfzVertex.isExchangeable_iff x).2 ⟨hv, h⟩⟩, Subtype.ext hx⟩

/-- Embed exchangeable vertices of `w₂` into exchangeable vertices of `w₁ ++ w₂`. -/
def bfzAppendRightExchangeableEmb (w₁ w₂ : List (I ⊕ I)) :
    w₂.BfzExchangeable ↪ (w₁ ++ w₂).BfzExchangeable :=
  (w₁.bfzAppendRightEmb w₂).subtypeMap fun {v} hv ↦ by
    rw [BfzVertex.isExchangeable_iff] at hv
    rw [BfzVertex.isExchangeable_iff, color_bfzAppendRightEmb, level_bfzAppendRightEmb,
      bfzColorCount_append]
    exact ⟨Nat.add_pos_right _ hv.1, Nat.add_lt_add_left hv.2 _⟩

@[simp]
theorem bfzAppendRightExchangeableEmb_val (w₁ w₂ : List (I ⊕ I)) (v : w₂.BfzExchangeable) :
    (w₁.bfzAppendRightExchangeableEmb w₂ v).val = w₁.bfzAppendRightEmb w₂ v.val := (rfl)

/-- The exchangeable vertices from the right factor lie strictly above the shared boundary. -/
theorem mem_range_bfzAppendRightExchangeableEmb_iff (w₁ w₂ : List (I ⊕ I))
    (v : (w₁ ++ w₂).BfzExchangeable) :
    v ∈ Set.range (w₁.bfzAppendRightExchangeableEmb w₂) ↔
      w₁.bfzColorCount v.val.color < v.val.level := by
  constructor
  · rintro ⟨x, rfl⟩
    simp only [bfzAppendRightExchangeableEmb_val, color_bfzAppendRightEmb, level_bfzAppendRightEmb]
    exact Nat.lt_add_of_pos_right x.property.level_pos
  · intro h
    obtain ⟨x, hx⟩ := (mem_range_bfzAppendRightEmb_iff w₁ w₂ v.val).2 h.le
    have hv := ((BfzVertex.isExchangeable_iff v.val).mp v.property).2
    rw [← hx, color_bfzAppendRightEmb, level_bfzAppendRightEmb] at h hv
    rw [bfzColorCount_append] at hv
    exact ⟨⟨x, (BfzVertex.isExchangeable_iff x).2 ⟨by omega, by omega⟩⟩, Subtype.ext hx⟩

/-- The left and right vertex embeddings for `w₁ ++ w₂`, indexed by `Bool` (`false` for `w₁`,
`true` for `w₂`). -/
def bfzAppendVertexEmb (w₁ w₂ : List (I ⊕ I)) :
    (b : Bool) → (cond b w₂ w₁).BfzVertex ↪ (w₁ ++ w₂).BfzVertex
  | false => w₁.bfzAppendLeftEmb w₂
  | true => w₁.bfzAppendRightEmb w₂

/-- At `false`, the combined vertex embedding is the left factor embedding. -/
@[simp]
theorem bfzAppendVertexEmb_false (w₁ w₂ : List (I ⊕ I)) :
    w₁.bfzAppendVertexEmb w₂ false = w₁.bfzAppendLeftEmb w₂ := (rfl)

/-- At `true`, the combined vertex embedding is the right factor embedding. -/
@[simp]
theorem bfzAppendVertexEmb_true (w₁ w₂ : List (I ⊕ I)) :
    w₁.bfzAppendVertexEmb w₂ true = w₁.bfzAppendRightEmb w₂ := (rfl)

/-- Exchangeable vertices of `w₁` never collide with vertices of `w₂` under `bfzAppendVertexEmb`,
and vice versa. -/
theorem bfzAppendVertexEmb_exchangeable_ne (w₁ w₂ : List (I ⊕ I)) :
    ∀ (a b : Bool), a ≠ b →
      ∀ (k : (cond a w₂ w₁).BfzExchangeable) (x : (cond b w₂ w₁).BfzVertex),
        w₁.bfzAppendVertexEmb w₂ a ((cond a w₂ w₁).bfzExchangeableEmb k) ≠
          w₁.bfzAppendVertexEmb w₂ b x := by
  intro a b hab k x
  rw [bfzExchangeableEmb_apply]
  have hk := (BfzVertex.isExchangeable_iff k.val).mp k.property
  cases a <;> cases b
  · exact (hab rfl).elim
  · intro h
    rw [BfzVertex.ext_iff] at h
    simp only [bfzAppendVertexEmb_false, bfzAppendVertexEmb_true, color_bfzAppendLeftEmb,
      color_bfzAppendRightEmb, level_bfzAppendLeftEmb, level_bfzAppendRightEmb] at h
    have hk2 := hk.2
    simp only [Bool.cond_false] at hk2
    rw [h.1] at hk2
    omega
  · intro h
    rw [BfzVertex.ext_iff] at h
    simp only [bfzAppendVertexEmb_false, bfzAppendVertexEmb_true, color_bfzAppendLeftEmb,
      color_bfzAppendRightEmb, level_bfzAppendLeftEmb, level_bfzAppendRightEmb] at h
    have hx := x.level_le
    simp only [Bool.cond_false] at hx
    rw [← h.1] at hx
    omega
  · exact (hab rfl).elim

/-- The disjoint embedding of exchangeable vertices of `w₁` and `w₂` into
`(w₁ ++ w₂).BfzExchangeable`. -/
def bfzAppendExchangeableEmb (w₁ w₂ : List (I ⊕ I)) :
    (Σ b : Bool, (cond b w₂ w₁).BfzExchangeable) ↪ (w₁ ++ w₂).BfzExchangeable :=
  Function.Embedding.codRestrict {x | x.IsExchangeable}
    (WeightedIceQuiver.amalgamateRow (fun b : Bool ↦ (cond b w₂ w₁).bfzExchangeableEmb)
      (w₁.bfzAppendVertexEmb w₂) (w₁.bfzAppendVertexEmb_exchangeable_ne w₂)) <| by
    rintro ⟨b, k⟩
    rw [Set.mem_ofPred_eq, WeightedIceQuiver.amalgamateRow_apply, bfzExchangeableEmb_apply]
    cases b
    · exact (w₁.bfzAppendLeftExchangeableEmb w₂ k).property
    · exact (w₁.bfzAppendRightExchangeableEmb w₂ k).property

/-- `bfzAppendExchangeableEmb` commutes with `bfzExchangeableEmb`. -/
theorem bfzExchangeableEmb_bfzAppendExchangeableEmb (w₁ w₂ : List (I ⊕ I))
    (k : Σ b : Bool, (cond b w₂ w₁).BfzExchangeable) :
    (w₁ ++ w₂).bfzExchangeableEmb (w₁.bfzAppendExchangeableEmb w₂ k) =
      WeightedIceQuiver.amalgamateRow (fun b : Bool ↦ (cond b w₂ w₁).bfzExchangeableEmb)
        (w₁.bfzAppendVertexEmb w₂) (w₁.bfzAppendVertexEmb_exchangeable_ne w₂) k := by
  rw [bfzExchangeableEmb_apply, bfzAppendExchangeableEmb, Function.Embedding.codRestrict_apply]

/-- At `false`, the combined exchangeable embedding is the left factor embedding. -/
@[simp]
theorem bfzAppendExchangeableEmb_false (w₁ w₂ : List (I ⊕ I))
    (k : w₁.BfzExchangeable) :
    w₁.bfzAppendExchangeableEmb w₂ ⟨false, k⟩ = w₁.bfzAppendLeftExchangeableEmb w₂ k := by
  apply (w₁ ++ w₂).bfzExchangeableEmb.injective
  rw [bfzExchangeableEmb_bfzAppendExchangeableEmb, WeightedIceQuiver.amalgamateRow_apply]
  simp only [bfzAppendVertexEmb_false, bfzExchangeableEmb_apply, bfzAppendLeftExchangeableEmb_val]

/-- At `true`, the combined exchangeable embedding is the right factor embedding. -/
@[simp]
theorem bfzAppendExchangeableEmb_true (w₁ w₂ : List (I ⊕ I))
    (k : w₂.BfzExchangeable) :
    w₁.bfzAppendExchangeableEmb w₂ ⟨true, k⟩ = w₁.bfzAppendRightExchangeableEmb w₂ k := by
  apply (w₁ ++ w₂).bfzExchangeableEmb.injective
  rw [bfzExchangeableEmb_bfzAppendExchangeableEmb, WeightedIceQuiver.amalgamateRow_apply]
  simp only [bfzAppendVertexEmb_true, bfzExchangeableEmb_apply, bfzAppendRightExchangeableEmb_val]

/-- The combined embedding covers exchangeable vertices strictly to either side of the
shared boundary. -/
theorem mem_range_bfzAppendExchangeableEmb_iff (w₁ w₂ : List (I ⊕ I))
    (v : (w₁ ++ w₂).BfzExchangeable) :
    v ∈ Set.range (w₁.bfzAppendExchangeableEmb w₂) ↔
      v.val.level ≠ w₁.bfzColorCount v.val.color := by
  rw [ne_iff_lt_or_gt, ← mem_range_bfzAppendLeftExchangeableEmb_iff w₁ w₂ v,
    ← mem_range_bfzAppendRightExchangeableEmb_iff w₁ w₂ v]
  constructor
  · rintro ⟨⟨b, k⟩, hk⟩
    cases b
    · exact Or.inl ⟨k, (bfzAppendExchangeableEmb_false w₁ w₂ k).symm.trans hk⟩
    · exact Or.inr ⟨k, (bfzAppendExchangeableEmb_true w₁ w₂ k).symm.trans hk⟩
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨⟨false, k⟩, (bfzAppendExchangeableEmb_false w₁ w₂ k).trans hk⟩
    · exact ⟨⟨true, k⟩, (bfzAppendExchangeableEmb_true w₁ w₂ k).trans hk⟩

/-- Amalgamate weighted ice quivers on `w₁` and `w₂` along the shared boundary, keeping the
colour-determined weights `fun v ↦ s v.color`. -/
noncomputable def bfzAppendAmalgamate (w₁ w₂ : List (I ⊕ I)) {s : I → ℤ} (hs : ∀ i, 0 < s i)
    (q₁ : WeightedIceQuiver w₁.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver w₂.bfzExchangeableEmb)
    (hq₁ : q₁.weight = fun v ↦ s v.color) (hq₂ : q₂.weight = fun v ↦ s v.color) :
    WeightedIceQuiver (WeightedIceQuiver.amalgamateRow
      (fun b : Bool ↦ (cond b w₂ w₁).bfzExchangeableEmb)
      (w₁.bfzAppendVertexEmb w₂) (w₁.bfzAppendVertexEmb_exchangeable_ne w₂)) :=
  WeightedIceQuiver.amalgamate
    (fun b : Bool ↦ (cond b w₂ w₁).bfzExchangeableEmb)
    (w₁.bfzAppendVertexEmb w₂) (w₁.bfzAppendVertexEmb_exchangeable_ne w₂)
    (fun b ↦ Bool.rec q₁ q₂ b) (fun v ↦ s v.color) (fun v ↦ hs v.color)
    (fun b v ↦ by cases b <;> [rw [hq₁]; rw [hq₂]] <;> rfl)

/-- Binary amalgamation assigns each vertex the shared weight of its colour. -/
@[simp]
theorem weight_bfzAppendAmalgamate (w₁ w₂ : List (I ⊕ I)) {s : I → ℤ} (hs : ∀ i, 0 < s i)
    (q₁ : WeightedIceQuiver w₁.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver w₂.bfzExchangeableEmb)
    (hq₁ : q₁.weight = fun v ↦ s v.color) (hq₂ : q₂.weight = fun v ↦ s v.color) :
    (w₁.bfzAppendAmalgamate w₂ hs q₁ q₂ hq₁ hq₂).weight = fun v ↦ s v.color :=
  WeightedIceQuiver.weight_amalgamate _ _ _ _ _ _ _

/-- The full matrix of a binary amalgamation sums the two factor matrices extended by zero. -/
theorem fullMatrix_bfzAppendAmalgamate (w₁ w₂ : List (I ⊕ I)) {s : I → ℤ} (hs : ∀ i, 0 < s i)
    (q₁ : WeightedIceQuiver w₁.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver w₂.bfzExchangeableEmb)
    (hq₁ : q₁.weight = fun v ↦ s v.color) (hq₂ : q₂.weight = fun v ↦ s v.color) :
    (w₁.bfzAppendAmalgamate w₂ hs q₁ q₂ hq₁ hq₂).fullMatrix =
      q₁.fullMatrix.extendByZero (w₁.bfzAppendLeftEmb w₂) (w₁.bfzAppendLeftEmb w₂) +
        q₂.fullMatrix.extendByZero (w₁.bfzAppendRightEmb w₂) (w₁.bfzAppendRightEmb w₂) := by
  rw [bfzAppendAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate, Fintype.sum_bool]
  exact add_comm _ _

private theorem extendByZero_bfzElementaryFullMatrix_congr {w : List (I ⊕ I)} {l₁ l₂ : I ⊕ I}
    (hl : l₁ = l₂) (A : Matrix I I ℤ)
    (e₁ : [l₁].BfzVertex ↪ w.BfzVertex) (e₂ : [l₂].BfzVertex ↪ w.BfzVertex)
    (he : ∀ u : [l₁].BfzVertex, e₁ u = e₂ ⟨u.color, u.level, hl ▸ u.level_le⟩) :
    (A.bfzElementaryFullMatrix l₁).extendByZero e₁ e₁ =
      (A.bfzElementaryFullMatrix l₂).extendByZero e₂ e₂ := by
  subst hl
  have hee : e₁ = e₂ := Function.Embedding.ext he
  subst hee
  rfl

/-- The full matrix of the amalgamation of `Q(w₁)` and `Q(w₂)` equals the full matrix of
`Q(w₁ ++ w₂)`. -/
theorem fullMatrix_bfzAppendAmalgamate_bfzQuiver (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w₁.bfzAppendAmalgamate w₂ hs (w₁.bfzQuiver A s hs hAs) (w₂.bfzQuiver A s hs hAs)
      (w₁.weight_bfzQuiver A s hs hAs) (w₂.weight_bfzQuiver A s hs hAs)).fullMatrix =
      ((w₁ ++ w₂).bfzQuiver A s hs hAs).fullMatrix := by
  rw [fullMatrix_bfzAppendAmalgamate, fullMatrix_bfzQuiver_eq_sum, fullMatrix_bfzQuiver_eq_sum,
    fullMatrix_bfzQuiver_eq_sum, Matrix.extendByZero_sum, Matrix.extendByZero_sum]
  simp only [Matrix.extendByZero_extendByZero]
  have heq : w₁.length + w₂.length = (w₁ ++ w₂).length := length_append.symm
  rw [← (finCongr heq).sum_comp, Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro a _
    have hl : w₁[a] = (w₁ ++ w₂)[finCongr heq (Fin.castAdd w₂.length a)] := by
      simp [List.getElem_append_left a.isLt]
    refine extendByZero_bfzElementaryFullMatrix_congr hl A _ _ fun u ↦ ?_
    rw [BfzVertex.ext_iff, Function.Embedding.trans_apply, color_bfzAppendLeftEmb,
      level_bfzAppendLeftEmb, color_bfzLetterVertexEmb, color_bfzLetterVertexEmb,
      level_bfzLetterVertexEmb, level_bfzLetterVertexEmb]
    simp only [true_and, finCongr_apply, Fin.val_cast, Fin.val_castAdd,
      List.take_append_of_le_length a.isLt.le]
  · apply Finset.sum_congr rfl
    intro b _
    have hle : w₁.length ≤ w₁.length + b.val := Nat.le_add_right _ _
    have hl : w₂[b] = (w₁ ++ w₂)[finCongr heq (Fin.natAdd w₁.length b)] := by
      have hi : w₁.length ≤ ↑(finCongr heq (Fin.natAdd w₁.length b)) := by simp
      simp only [Fin.getElem_fin, List.getElem_append_right hi]
      simp
    refine extendByZero_bfzElementaryFullMatrix_congr hl A _ _ fun u ↦ ?_
    rw [BfzVertex.ext_iff, Function.Embedding.trans_apply, color_bfzAppendRightEmb,
      level_bfzAppendRightEmb, color_bfzLetterVertexEmb, color_bfzLetterVertexEmb,
      level_bfzLetterVertexEmb, level_bfzLetterVertexEmb]
    have htake : (w₁ ++ w₂).take (w₁.length + b.val) = w₁ ++ w₂.take b.val := by
      rw [List.take_append, List.take_of_length_le hle, Nat.add_sub_cancel_left]
    simp only [true_and, finCongr_apply, Fin.val_cast, Fin.val_natAdd, htake, bfzColorCount_append,
      add_assoc]

/-- Every vertex of `w₁ ++ w₂` is integral in the amalgamation of `Q(w₁)` and `Q(w₂)`
when it is exchangeable in `w₁ ++ w₂`. -/
theorem isIntegralAt_bfzAppendAmalgamate_bfzQuiver (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (v : (w₁ ++ w₂).BfzExchangeable) :
    (w₁.bfzAppendAmalgamate w₂ hs (w₁.bfzQuiver A s hs hAs) (w₂.bfzQuiver A s hs hAs)
      (w₁.weight_bfzQuiver A s hs hAs) (w₂.weight_bfzQuiver A s hs hAs)).IsIntegralAt
      ((w₁ ++ w₂).bfzExchangeableEmb v) := by
  simpa only [WeightedIceQuiver.isIntegralAt_iff,
    fullMatrix_bfzAppendAmalgamate_bfzQuiver w₁ w₂ A s hs hAs] using
    ((w₁ ++ w₂).bfzQuiver A s hs hAs).isIntegralAt_row v

/-- Amalgamating `Q(w₁)` and `Q(w₂)` along the shared boundary and defrosting all internal
vertices yields `Q(w₁ ++ w₂)`. -/
theorem bfzQuiver_append (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (w₁.bfzAppendAmalgamate w₂ hs (w₁.bfzQuiver A s hs hAs) (w₂.bfzQuiver A s hs hAs)
        (w₁.weight_bfzQuiver A s hs hAs) (w₂.weight_bfzQuiver A s hs hAs)).defrost
      (w₁.bfzAppendExchangeableEmb w₂) (w₁ ++ w₂).bfzExchangeableEmb
      (w₁.bfzExchangeableEmb_bfzAppendExchangeableEmb w₂)
      (fun v _ ↦ isIntegralAt_bfzAppendAmalgamate_bfzQuiver w₁ w₂ A s hs hAs v) =
      (w₁ ++ w₂).bfzQuiver A s hs hAs := by
  apply WeightedIceQuiver.ext_weight_fullMatrix
  · rw [WeightedIceQuiver.weight_defrost, weight_bfzAppendAmalgamate, weight_bfzQuiver]
  · rw [WeightedIceQuiver.fullMatrix_defrost, fullMatrix_bfzAppendAmalgamate_bfzQuiver]

/-! ### Triple decomposition and subword mutation localization -/

/-- Embed vertices of a middle subword `v` into `u ++ v ++ t` (associated as `(u ++ v) ++ t`). -/
def bfzSubwordVertexEmb (u v t : List (I ⊕ I)) : v.BfzVertex ↪ (u ++ v ++ t).BfzVertex :=
  (u.bfzAppendRightEmb v).trans ((u ++ v).bfzAppendLeftEmb t)

/-- The subword vertex embedding composes the right inclusion with the left inclusion. -/
theorem bfzSubwordVertexEmb_eq_trans (u v t : List (I ⊕ I)) :
    bfzSubwordVertexEmb u v t = (u.bfzAppendRightEmb v).trans ((u ++ v).bfzAppendLeftEmb t) :=
  (rfl)

@[simp]
theorem color_bfzSubwordVertexEmb (u v t : List (I ⊕ I)) (x : v.BfzVertex) :
    (bfzSubwordVertexEmb u v t x).color = x.color := (rfl)

@[simp]
theorem level_bfzSubwordVertexEmb (u v t : List (I ⊕ I)) (x : v.BfzVertex) :
    (bfzSubwordVertexEmb u v t x).level = u.bfzColorCount x.color + x.level := by
  simp [bfzSubwordVertexEmb]

/-- The middle factor covers the levels between the two shared boundaries, including both. -/
theorem mem_range_bfzSubwordVertexEmb_iff (u v t : List (I ⊕ I))
    (x : (u ++ v ++ t).BfzVertex) :
    x ∈ Set.range (bfzSubwordVertexEmb u v t) ↔
      u.bfzColorCount x.color ≤ x.level ∧ x.level ≤ (u ++ v).bfzColorCount x.color := by
  rw [bfzColorCount_append]
  constructor
  · rintro ⟨y, rfl⟩
    simp only [color_bfzSubwordVertexEmb, level_bfzSubwordVertexEmb]
    exact ⟨Nat.le_add_right _ _, Nat.add_le_add_left y.level_le _⟩
  · rintro ⟨hlo, hhi⟩
    refine ⟨⟨x.color, x.level - u.bfzColorCount x.color, by omega⟩, BfzVertex.ext rfl ?_⟩
    rw [level_bfzSubwordVertexEmb]
    exact Nat.add_sub_of_le hlo

/-- Embed exchangeable vertices of a subword `v` into `(u ++ v ++ t).BfzExchangeable`. -/
def bfzSubwordExchangeableEmb (u v t : List (I ⊕ I)) :
    v.BfzExchangeable ↪ (u ++ v ++ t).BfzExchangeable :=
  (u.bfzAppendRightExchangeableEmb v).trans ((u ++ v).bfzAppendLeftExchangeableEmb t)

@[simp]
theorem bfzSubwordExchangeableEmb_val (u v t : List (I ⊕ I)) (x : v.BfzExchangeable) :
    (bfzSubwordExchangeableEmb u v t x).val = bfzSubwordVertexEmb u v t x.val := (rfl)

/-- Exchangeable vertices from the middle factor lie strictly between its two boundaries. -/
theorem mem_range_bfzSubwordExchangeableEmb_iff (u v t : List (I ⊕ I))
    (x : (u ++ v ++ t).BfzExchangeable) :
    x ∈ Set.range (bfzSubwordExchangeableEmb u v t) ↔
      u.bfzColorCount x.val.color < x.val.level ∧
        x.val.level < (u ++ v).bfzColorCount x.val.color := by
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨hpos, hlt⟩ := (BfzVertex.isExchangeable_iff y.val).1 y.property
    simp only [bfzSubwordExchangeableEmb_val, color_bfzSubwordVertexEmb, level_bfzSubwordVertexEmb,
      bfzColorCount_append]
    exact ⟨Nat.lt_add_of_pos_right hpos, Nat.add_lt_add_left hlt _⟩
  · rintro ⟨hlo, hhi⟩
    obtain ⟨y, hy⟩ := (mem_range_bfzSubwordVertexEmb_iff u v t x.val).2 ⟨hlo.le, hhi.le⟩
    rw [← hy, color_bfzSubwordVertexEmb, level_bfzSubwordVertexEmb] at hlo hhi
    rw [bfzColorCount_append] at hhi
    exact ⟨⟨y, (BfzVertex.isExchangeable_iff y).2 ⟨by omega, by omega⟩⟩, Subtype.ext hy⟩

/-- The three-factor word family for `(u ++ v) ++ t`. It reduces at concrete indices during
rewriting in the dependent vertex and quiver families. -/
abbrev bfzTripleWord (u v t : List (I ⊕ I)) (i : Fin 3) : List (I ⊕ I) :=
  Nat.casesOn i.val u fun n ↦ Nat.casesOn n v fun _ ↦ t

/-- Vertex embeddings of the three factors of `u ++ v ++ t`. -/
def bfzTripleVertexEmb (u v t : List (I ⊕ I)) :
    (i : Fin 3) → (bfzTripleWord u v t i).BfzVertex ↪ (u ++ v ++ t).BfzVertex
  | ⟨0, _⟩ => (u.bfzAppendLeftEmb v).trans ((u ++ v).bfzAppendLeftEmb t)
  | ⟨1, _⟩ => bfzSubwordVertexEmb u v t
  | ⟨2, _⟩ => (u ++ v).bfzAppendRightEmb t

/-- The first factor embeds by two left inclusions. -/
@[simp]
theorem bfzTripleVertexEmb_zero (u v t : List (I ⊕ I)) :
    bfzTripleVertexEmb u v t 0 = (u.bfzAppendLeftEmb v).trans ((u ++ v).bfzAppendLeftEmb t) :=
  (rfl)

/-- The second factor embeds as the middle subword. -/
@[simp]
theorem bfzTripleVertexEmb_one (u v t : List (I ⊕ I)) :
    bfzTripleVertexEmb u v t 1 = bfzSubwordVertexEmb u v t :=
  (rfl)

/-- The third factor embeds by the right inclusion of the final concatenation. -/
@[simp]
theorem bfzTripleVertexEmb_two (u v t : List (I ⊕ I)) :
    bfzTripleVertexEmb u v t 2 = (u ++ v).bfzAppendRightEmb t :=
  (rfl)

/-- Each factor covers the levels from the preceding colour count to that count plus the
factor's own count, including both endpoints. -/
theorem mem_range_bfzTripleVertexEmb_iff (u v t : List (I ⊕ I)) (i : Fin 3)
    (x : (u ++ v ++ t).BfzVertex) :
    x ∈ Set.range (bfzTripleVertexEmb u v t i) ↔
      let n := ![0, u.bfzColorCount x.color, (u ++ v).bfzColorCount x.color] i
      n ≤ x.level ∧ x.level ≤ n + (bfzTripleWord u v t i).bfzColorCount x.color := by
  fin_cases i
  · have hleft :
        x ∈ Set.range ((u.bfzAppendLeftEmb v).trans ((u ++ v).bfzAppendLeftEmb t)) ↔
          x.level ≤ u.bfzColorCount x.color := by
      constructor
      · rintro ⟨y, rfl⟩
        simpa only [Function.Embedding.trans_apply, color_bfzAppendLeftEmb, level_bfzAppendLeftEmb]
          using y.level_le
      · intro hx
        exact ⟨⟨x.color, x.level, hx⟩, BfzVertex.ext rfl rfl⟩
    simpa [bfzTripleVertexEmb, bfzTripleWord] using hleft
  · simpa [bfzTripleVertexEmb, bfzTripleWord, bfzColorCount_append] using
      mem_range_bfzSubwordVertexEmb_iff u v t x
  · have hlevel : x.level ≤
        u.bfzColorCount x.color + v.bfzColorCount x.color + t.bfzColorCount x.color := by
      simpa only [bfzColorCount_append] using x.level_le
    rw [bfzTripleVertexEmb, mem_range_bfzAppendRightEmb_iff]
    simp [bfzTripleWord, hlevel]

/-- Exchangeable vertices of one factor of `u ++ v ++ t` never collide with any vertex of
another factor. -/
private theorem bfzTripleDisjoint_of_lt (u v t : List (I ⊕ I)) {i j : Fin 3} (hij : i.val < j.val)
    (k : (bfzTripleWord u v t i).BfzExchangeable) (x : (bfzTripleWord u v t j).BfzVertex) :
    bfzTripleVertexEmb u v t i ((bfzTripleWord u v t i).bfzExchangeableEmb k) ≠
      bfzTripleVertexEmb u v t j x := by
  intro h
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  dsimp only at hij
  match i, j with
  | 0, 1 =>
    have hk : k.val.level < u.bfzColorCount k.val.color :=
      ((BfzVertex.isExchangeable_iff k.val).mp k.property).2
    rw [bfzExchangeableEmb_apply, BfzVertex.ext_iff] at h
    simp only [bfzTripleVertexEmb, bfzSubwordVertexEmb, Function.Embedding.coe_trans,
      Function.comp_apply, color_bfzAppendLeftEmb, color_bfzAppendRightEmb,
      level_bfzAppendLeftEmb, level_bfzAppendRightEmb] at h
    rw [h.1] at hk; omega
  | 0, 2 =>
    have hk : k.val.level < u.bfzColorCount k.val.color :=
      ((BfzVertex.isExchangeable_iff k.val).mp k.property).2
    rw [bfzExchangeableEmb_apply, BfzVertex.ext_iff] at h
    simp only [bfzTripleVertexEmb, Function.Embedding.coe_trans, Function.comp_apply,
      color_bfzAppendLeftEmb, color_bfzAppendRightEmb, level_bfzAppendLeftEmb,
      level_bfzAppendRightEmb, bfzColorCount_append] at h
    rw [h.1] at hk; omega
  | 1, 2 =>
    have hk : k.val.level < v.bfzColorCount k.val.color :=
      ((BfzVertex.isExchangeable_iff k.val).mp k.property).2
    rw [bfzExchangeableEmb_apply, BfzVertex.ext_iff] at h
    simp only [bfzTripleVertexEmb, bfzSubwordVertexEmb, Function.Embedding.coe_trans,
      Function.comp_apply, color_bfzAppendLeftEmb, color_bfzAppendRightEmb,
      level_bfzAppendLeftEmb, level_bfzAppendRightEmb, bfzColorCount_append] at h
    rcases h with ⟨hc, hl⟩; rw [hc] at hl hk; omega
  | 0, 0 | 1, 0 | 1, 1 | 2, 0 | 2, 1 | 2, 2 | n + 3, _ | _, n + 3 => omega

private theorem bfzTripleDisjoint_of_gt (u v t : List (I ⊕ I)) {i j : Fin 3} (hji : j.val < i.val)
    (k : (bfzTripleWord u v t i).BfzExchangeable) (x : (bfzTripleWord u v t j).BfzVertex) :
    bfzTripleVertexEmb u v t i ((bfzTripleWord u v t i).bfzExchangeableEmb k) ≠
      bfzTripleVertexEmb u v t j x := by
  intro h
  rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
  dsimp only at hji
  match i, j with
  | 1, 0 =>
    have hk := ((BfzVertex.isExchangeable_iff k.val).mp k.property).1
    have hx : x.level ≤ u.bfzColorCount x.color := x.level_le
    rw [bfzExchangeableEmb_apply, BfzVertex.ext_iff] at h
    simp only [bfzTripleVertexEmb, bfzSubwordVertexEmb, Function.Embedding.coe_trans,
      Function.comp_apply, color_bfzAppendLeftEmb, color_bfzAppendRightEmb,
      level_bfzAppendLeftEmb, level_bfzAppendRightEmb] at h
    rw [← h.1] at hx; omega
  | 2, 0 =>
    have hk := ((BfzVertex.isExchangeable_iff k.val).mp k.property).1
    have hx : x.level ≤ u.bfzColorCount x.color := x.level_le
    rw [bfzExchangeableEmb_apply, BfzVertex.ext_iff] at h
    simp only [bfzTripleVertexEmb, Function.Embedding.coe_trans, Function.comp_apply,
      color_bfzAppendLeftEmb, color_bfzAppendRightEmb, level_bfzAppendLeftEmb,
      level_bfzAppendRightEmb, bfzColorCount_append] at h
    rw [← h.1] at hx; omega
  | 2, 1 =>
    have hk := ((BfzVertex.isExchangeable_iff k.val).mp k.property).1
    have hx : x.level ≤ v.bfzColorCount x.color := x.level_le
    rw [bfzExchangeableEmb_apply, BfzVertex.ext_iff] at h
    simp only [bfzTripleVertexEmb, bfzSubwordVertexEmb, Function.Embedding.coe_trans,
      Function.comp_apply, color_bfzAppendLeftEmb, color_bfzAppendRightEmb,
      level_bfzAppendLeftEmb, level_bfzAppendRightEmb, bfzColorCount_append] at h
    rcases h with ⟨hc, hl⟩; rw [← hc] at hl hx; omega
  | 0, 0 | 0, 1 | 0, 2 | 1, 1 | 1, 2 | 2, 2 | n + 3, _ | _, n + 3 => omega

/-- The images of `bfzTripleWord u v t` under `bfzTripleVertexEmb` satisfy the amalgamation
disjointness condition. -/
theorem bfzTripleVertexEmb_exchangeable_ne (u v t : List (I ⊕ I)) :
    ∀ (i j : Fin 3), i ≠ j →
      ∀ (k : (bfzTripleWord u v t i).BfzExchangeable) (x : (bfzTripleWord u v t j).BfzVertex),
        bfzTripleVertexEmb u v t i ((bfzTripleWord u v t i).bfzExchangeableEmb k) ≠
          bfzTripleVertexEmb u v t j x := by
  intro i j hij k x
  rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
  · exact bfzTripleDisjoint_of_lt u v t hlt k x
  · exact (hij (Fin.ext heq)).elim
  · exact bfzTripleDisjoint_of_gt u v t hgt k x

/-- The disjoint embedding of exchangeable vertices of `u`, `v`, and `t` into
`(u ++ v ++ t).BfzExchangeable`. -/
def bfzTripleExchangeableEmb (u v t : List (I ⊕ I)) :
    (Σ i : Fin 3, (bfzTripleWord u v t i).BfzExchangeable) ↪ (u ++ v ++ t).BfzExchangeable :=
  Function.Embedding.codRestrict {x | x.IsExchangeable}
    (WeightedIceQuiver.amalgamateRow (fun i : Fin 3 ↦ (bfzTripleWord u v t i).bfzExchangeableEmb)
      (bfzTripleVertexEmb u v t) (bfzTripleVertexEmb_exchangeable_ne u v t)) <| by
    rintro ⟨i, k⟩
    rw [Set.mem_ofPred_eq, WeightedIceQuiver.amalgamateRow_apply, bfzExchangeableEmb_apply]
    fin_cases i
    · exact (((u.bfzAppendLeftExchangeableEmb v).trans
        ((u ++ v).bfzAppendLeftExchangeableEmb t)) k).property
    · exact (bfzSubwordExchangeableEmb u v t k).property
    · exact ((u ++ v).bfzAppendRightExchangeableEmb t k).property

/-- `bfzTripleExchangeableEmb` commutes with `bfzExchangeableEmb`. -/
theorem bfzExchangeableEmb_bfzTripleExchangeableEmb (u v t : List (I ⊕ I))
    (k : Σ i : Fin 3, (bfzTripleWord u v t i).BfzExchangeable) :
    (u ++ v ++ t).bfzExchangeableEmb (bfzTripleExchangeableEmb u v t k) =
      WeightedIceQuiver.amalgamateRow (fun i : Fin 3 ↦ (bfzTripleWord u v t i).bfzExchangeableEmb)
        (bfzTripleVertexEmb u v t) (bfzTripleVertexEmb_exchangeable_ne u v t) k := by
  rw [bfzExchangeableEmb_apply, bfzTripleExchangeableEmb, Function.Embedding.codRestrict_apply]

/-- The triple exchangeable embedding sends each factor vertex to the corresponding vertex
of the full word. -/
@[simp]
theorem bfzTripleExchangeableEmb_val (u v t : List (I ⊕ I)) (i : Fin 3)
    (k : (bfzTripleWord u v t i).BfzExchangeable) :
    (bfzTripleExchangeableEmb u v t ⟨i, k⟩).val =
      bfzTripleVertexEmb u v t i ((bfzTripleWord u v t i).bfzExchangeableEmb k) := by
  rw [← bfzExchangeableEmb_apply, bfzExchangeableEmb_bfzTripleExchangeableEmb,
    WeightedIceQuiver.amalgamateRow_apply]

/-- The first factor's exchangeable vertices embed by two left inclusions. -/
@[simp]
theorem bfzTripleExchangeableEmb_zero (u v t : List (I ⊕ I)) (k : u.BfzExchangeable) :
    bfzTripleExchangeableEmb u v t ⟨0, k⟩ =
      (u ++ v).bfzAppendLeftExchangeableEmb t (u.bfzAppendLeftExchangeableEmb v k) := by
  apply Subtype.ext
  rw [bfzTripleExchangeableEmb_val, bfzTripleVertexEmb_zero, bfzExchangeableEmb_apply,
    bfzAppendLeftExchangeableEmb_val, bfzAppendLeftExchangeableEmb_val,
    Function.Embedding.trans_apply]

/-- The middle factor's exchangeable vertices embed by the subword inclusion. -/
@[simp]
theorem bfzTripleExchangeableEmb_one (u v t : List (I ⊕ I)) (k : v.BfzExchangeable) :
    bfzTripleExchangeableEmb u v t ⟨1, k⟩ = bfzSubwordExchangeableEmb u v t k := by
  apply Subtype.ext
  rw [bfzTripleExchangeableEmb_val, bfzTripleVertexEmb_one, bfzSubwordExchangeableEmb_val,
    bfzExchangeableEmb_apply]

/-- The final factor's exchangeable vertices embed by the right inclusion. -/
@[simp]
theorem bfzTripleExchangeableEmb_two (u v t : List (I ⊕ I)) (k : t.BfzExchangeable) :
    bfzTripleExchangeableEmb u v t ⟨2, k⟩ = (u ++ v).bfzAppendRightExchangeableEmb t k := by
  apply Subtype.ext
  rw [bfzTripleExchangeableEmb_val, bfzTripleVertexEmb_two, bfzAppendRightExchangeableEmb_val,
    bfzExchangeableEmb_apply]

/-- The triple embedding covers exchangeable vertices whose levels avoid both shared
boundaries of their colour. -/
theorem mem_range_bfzTripleExchangeableEmb_iff (u v t : List (I ⊕ I))
    (k : (u ++ v ++ t).BfzExchangeable) :
    k ∈ Set.range (bfzTripleExchangeableEmb u v t) ↔
      k.val.level ≠ u.bfzColorCount k.val.color ∧
        k.val.level ≠ (u ++ v).bfzColorCount k.val.color := by
  constructor
  · rintro ⟨⟨i, x⟩, rfl⟩
    rw [bfzTripleExchangeableEmb_val, bfzExchangeableEmb_apply]
    have hx := (BfzVertex.isExchangeable_iff x.val).mp x.property
    rcases i with ⟨_ | _ | _ | _, hi⟩ <;>
      simp only [bfzTripleVertexEmb, Function.Embedding.trans_apply, color_bfzAppendLeftEmb,
        level_bfzAppendLeftEmb, level_bfzSubwordVertexEmb, color_bfzSubwordVertexEmb,
        color_bfzAppendRightEmb, level_bfzAppendRightEmb, bfzColorCount_append]
    · have hlt : x.val.level < u.bfzColorCount x.val.color := hx.2
      omega
    · have hlt : x.val.level < v.bfzColorCount x.val.color := hx.2
      omega
    · omega
    · omega
  · rintro ⟨h₁, h₂⟩
    by_cases hlt : k.val.level < (u ++ v).bfzColorCount k.val.color
    · obtain ⟨x, hx⟩ := (mem_range_bfzAppendLeftExchangeableEmb_iff (u ++ v) t k).2 hlt
      rw [← hx, bfzAppendLeftExchangeableEmb_val, color_bfzAppendLeftEmb,
        level_bfzAppendLeftEmb] at h₁
      obtain ⟨⟨b, y⟩, hy⟩ := (mem_range_bfzAppendExchangeableEmb_iff u v x).2 h₁
      cases b
      · rw [bfzAppendExchangeableEmb_false] at hy
        exact ⟨⟨0, y⟩, (bfzTripleExchangeableEmb_zero u v t y).trans
          ((congrArg ((u ++ v).bfzAppendLeftExchangeableEmb t) hy).trans hx)⟩
      · rw [bfzAppendExchangeableEmb_true] at hy
        exact ⟨⟨1, y⟩, (bfzTripleExchangeableEmb_one u v t y).trans
          ((congrArg ((u ++ v).bfzAppendLeftExchangeableEmb t) hy).trans hx)⟩
    · obtain ⟨x, hx⟩ := (mem_range_bfzAppendRightExchangeableEmb_iff (u ++ v) t k).2 (by omega)
      exact ⟨⟨2, x⟩, (bfzTripleExchangeableEmb_two u v t x).trans hx⟩

private def bfzTripleQuivers {u v t : List (I ⊕ I)}
    (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb) :
    ∀ i : Fin 3, WeightedIceQuiver (bfzTripleWord u v t i).bfzExchangeableEmb
  | ⟨0, _⟩ => q₀
  | ⟨1, _⟩ => q₁
  | ⟨2, _⟩ => q₂

/-- Amalgamate weighted ice quivers on `u`, `v`, and `t` along their shared boundaries. -/
noncomputable def bfzTripleAmalgamate (u v t : List (I ⊕ I)) {s : I → ℤ} (hs : ∀ i, 0 < s i)
    (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hq₂ : q₂.weight = fun x ↦ s x.color) :
    WeightedIceQuiver (WeightedIceQuiver.amalgamateRow
      (fun i : Fin 3 ↦ (bfzTripleWord u v t i).bfzExchangeableEmb)
      (bfzTripleVertexEmb u v t) (bfzTripleVertexEmb_exchangeable_ne u v t)) :=
  WeightedIceQuiver.amalgamate
    (fun i : Fin 3 ↦ (bfzTripleWord u v t i).bfzExchangeableEmb)
    (bfzTripleVertexEmb u v t) (bfzTripleVertexEmb_exchangeable_ne u v t)
    (bfzTripleQuivers q₀ q₁ q₂) (fun x ↦ s x.color) (fun x ↦ hs x.color)
    (fun ⟨i, hi⟩ x ↦ by
      match i with
      | 0 =>
        simp only [bfzTripleQuivers, bfzTripleVertexEmb, Function.Embedding.coe_trans,
          Function.comp_apply, color_bfzAppendLeftEmb, hq₀]
      | 1 =>
        simp only [bfzTripleQuivers, bfzTripleVertexEmb, bfzSubwordVertexEmb,
          Function.Embedding.coe_trans, Function.comp_apply, color_bfzAppendLeftEmb,
          color_bfzAppendRightEmb, hq₁]
      | 2 =>
        simp only [bfzTripleQuivers, bfzTripleVertexEmb, color_bfzAppendRightEmb, hq₂]
      | n + 3 => omega)

/-- Triple amalgamation assigns each vertex the shared weight of its colour. -/
@[simp]
theorem weight_bfzTripleAmalgamate (u v t : List (I ⊕ I)) {s : I → ℤ} (hs : ∀ i, 0 < s i)
    (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hq₂ : q₂.weight = fun x ↦ s x.color) :
    (bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).weight = fun x ↦ s x.color :=
  WeightedIceQuiver.weight_amalgamate _ _ _ _ _ _ _

/-- The full matrix of a triple amalgamation sums the three factor matrices extended by zero. -/
theorem fullMatrix_bfzTripleAmalgamate (u v t : List (I ⊕ I)) {s : I → ℤ} (hs : ∀ i, 0 < s i)
    (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hq₂ : q₂.weight = fun x ↦ s x.color) :
    (bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).fullMatrix =
      q₀.fullMatrix.extendByZero
          ((u.bfzAppendLeftEmb v).trans ((u ++ v).bfzAppendLeftEmb t))
          ((u.bfzAppendLeftEmb v).trans ((u ++ v).bfzAppendLeftEmb t)) +
        q₁.fullMatrix.extendByZero (bfzSubwordVertexEmb u v t) (bfzSubwordVertexEmb u v t) +
        q₂.fullMatrix.extendByZero
          ((u ++ v).bfzAppendRightEmb t) ((u ++ v).bfzAppendRightEmb t) := by
  simp only [bfzTripleAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate, Fin.sum_univ_three,
    bfzTripleQuivers, bfzTripleVertexEmb_zero, bfzTripleVertexEmb_one, bfzTripleVertexEmb_two]

private theorem fullMatrix_bfzTripleAmalgamate_bfzQuiver (u v t : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (bfzTripleAmalgamate u v t hs (u.bfzQuiver A s hs hAs) (v.bfzQuiver A s hs hAs)
        (t.bfzQuiver A s hs hAs) (u.weight_bfzQuiver A s hs hAs)
        (v.weight_bfzQuiver A s hs hAs) (t.weight_bfzQuiver A s hs hAs)).fullMatrix =
      ((u ++ v ++ t).bfzQuiver A s hs hAs).fullMatrix := by
  rw [fullMatrix_bfzTripleAmalgamate]
  have huv := fullMatrix_bfzAppendAmalgamate_bfzQuiver u v A s hs hAs
  rw [fullMatrix_bfzAppendAmalgamate] at huv
  have huv_ext :
      (u.bfzQuiver A s hs hAs).fullMatrix.extendByZero
          ((u.bfzAppendLeftEmb v).trans ((u ++ v).bfzAppendLeftEmb t))
          ((u.bfzAppendLeftEmb v).trans ((u ++ v).bfzAppendLeftEmb t)) +
        (v.bfzQuiver A s hs hAs).fullMatrix.extendByZero
          (bfzSubwordVertexEmb u v t) (bfzSubwordVertexEmb u v t) =
        ((u ++ v).bfzQuiver A s hs hAs).fullMatrix.extendByZero
          ((u ++ v).bfzAppendLeftEmb t) ((u ++ v).bfzAppendLeftEmb t) := by
    simp only [← huv, Matrix.extendByZero_add, Matrix.extendByZero_extendByZero,
      bfzSubwordVertexEmb_eq_trans]
  rw [huv_ext]
  have huvt := fullMatrix_bfzAppendAmalgamate_bfzQuiver (u ++ v) t A s hs hAs
  rw [fullMatrix_bfzAppendAmalgamate] at huvt
  exact huvt

/-- Every exchangeable vertex of `u ++ v ++ t` is integral in the triple amalgamation of
`Q(u)`, `Q(v)`, and `Q(t)`. -/
theorem isIntegralAt_bfzTripleAmalgamate_bfzQuiver (u v t : List (I ⊕ I))
    (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (k : (u ++ v ++ t).BfzExchangeable) :
    (bfzTripleAmalgamate u v t hs (u.bfzQuiver A s hs hAs) (v.bfzQuiver A s hs hAs)
        (t.bfzQuiver A s hs hAs) (u.weight_bfzQuiver A s hs hAs)
        (v.weight_bfzQuiver A s hs hAs) (t.weight_bfzQuiver A s hs hAs)).IsIntegralAt
      ((u ++ v ++ t).bfzExchangeableEmb k) := by
  simpa only [WeightedIceQuiver.isIntegralAt_iff,
    fullMatrix_bfzTripleAmalgamate_bfzQuiver u v t A s hs hAs] using
    ((u ++ v ++ t).bfzQuiver A s hs hAs).isIntegralAt_row k

/-- Defrosting the triple amalgamation of `Q(u)`, `Q(v)`, and `Q(t)` yields `Q(u ++ v ++ t)`. -/
theorem bfzQuiver_append_append (u v t : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j) :
    (bfzTripleAmalgamate u v t hs (u.bfzQuiver A s hs hAs) (v.bfzQuiver A s hs hAs)
        (t.bfzQuiver A s hs hAs) (u.weight_bfzQuiver A s hs hAs)
        (v.weight_bfzQuiver A s hs hAs) (t.weight_bfzQuiver A s hs hAs)).defrost
      (bfzTripleExchangeableEmb u v t) (u ++ v ++ t).bfzExchangeableEmb
      (bfzExchangeableEmb_bfzTripleExchangeableEmb u v t)
      (fun k _ ↦ isIntegralAt_bfzTripleAmalgamate_bfzQuiver u v t A s hs hAs k) =
      (u ++ v ++ t).bfzQuiver A s hs hAs := by
  apply WeightedIceQuiver.ext_weight_fullMatrix
  · rw [WeightedIceQuiver.weight_defrost, weight_bfzTripleAmalgamate, weight_bfzQuiver]
  · rw [WeightedIceQuiver.fullMatrix_defrost, fullMatrix_bfzTripleAmalgamate_bfzQuiver]

/-- Mutation at a mutable vertex of the left factor mutates that factor before amalgamation. -/
theorem mutation_bfzAppendAmalgamate_false (w₁ w₂ : List (I ⊕ I)) {s : I → ℤ}
    (hs : ∀ i, 0 < s i) (q₁ : WeightedIceQuiver w₁.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver w₂.bfzExchangeableEmb)
    (hq₁ : q₁.weight = fun v ↦ s v.color) (hq₂ : q₂.weight = fun v ↦ s v.color)
    (k : w₁.BfzExchangeable) :
    (w₁.bfzAppendAmalgamate w₂ hs q₁ q₂ hq₁ hq₂).mutation ⟨false, k⟩ =
      w₁.bfzAppendAmalgamate w₂ hs (q₁.mutation k) q₂ (by simp [hq₁]) hq₂ := by
  rw [bfzAppendAmalgamate, WeightedIceQuiver.mutation_amalgamate]
  apply WeightedIceQuiver.ext_weight_fullMatrix (by simp)
  simp only [bfzAppendAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases b <;> simp

/-- Mutation at a mutable vertex of the right factor mutates that factor before amalgamation. -/
theorem mutation_bfzAppendAmalgamate_true (w₁ w₂ : List (I ⊕ I)) {s : I → ℤ}
    (hs : ∀ i, 0 < s i) (q₁ : WeightedIceQuiver w₁.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver w₂.bfzExchangeableEmb)
    (hq₁ : q₁.weight = fun v ↦ s v.color) (hq₂ : q₂.weight = fun v ↦ s v.color)
    (k : w₂.BfzExchangeable) :
    (w₁.bfzAppendAmalgamate w₂ hs q₁ q₂ hq₁ hq₂).mutation ⟨true, k⟩ =
      w₁.bfzAppendAmalgamate w₂ hs q₁ (q₂.mutation k) hq₁ (by simp [hq₂]) := by
  rw [bfzAppendAmalgamate, WeightedIceQuiver.mutation_amalgamate]
  apply WeightedIceQuiver.ext_weight_fullMatrix (by simp)
  simp only [bfzAppendAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  cases b <;> simp

/-- After mutation at an exchangeable vertex of `w₁`, the amalgamation is integral at each
exchangeable vertex of `w₁ ++ w₂`. -/
theorem isIntegralAt_bfzAppendAmalgamate_mutation_left (w₁ w₂ : List (I ⊕ I))
    (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (k : w₁.BfzExchangeable) (l : (w₁ ++ w₂).BfzExchangeable) :
    (w₁.bfzAppendAmalgamate w₂ hs ((w₁.bfzQuiver A s hs hAs).mutation k)
        (w₂.bfzQuiver A s hs hAs) (by simp) (w₂.weight_bfzQuiver A s hs hAs)).IsIntegralAt
      ((w₁ ++ w₂).bfzExchangeableEmb l) := by
  rw [← mutation_bfzAppendAmalgamate_false w₁ w₂ hs _ _ _ _ k]
  exact (WeightedIceQuiver.isIntegralAt_mutation_iff _ ⟨false, k⟩).2
    (isIntegralAt_bfzAppendAmalgamate_bfzQuiver w₁ w₂ A s hs hAs l)

/-- Mutating `Q(w₁ ++ w₂)` at an exchangeable vertex of `w₁` commutes with amalgamation and
defrosting, leaving `Q(w₂)` unchanged. -/
theorem mutation_bfzQuiver_append_left (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (k : w₁.BfzExchangeable) :
    ((w₁ ++ w₂).bfzQuiver A s hs hAs).mutation (w₁.bfzAppendLeftExchangeableEmb w₂ k) =
      (w₁.bfzAppendAmalgamate w₂ hs ((w₁.bfzQuiver A s hs hAs).mutation k)
        (w₂.bfzQuiver A s hs hAs) (by simp) (w₂.weight_bfzQuiver A s hs hAs)).defrost
          (w₁.bfzAppendExchangeableEmb w₂) (w₁ ++ w₂).bfzExchangeableEmb
          (w₁.bfzExchangeableEmb_bfzAppendExchangeableEmb w₂)
          (fun l _ ↦ isIntegralAt_bfzAppendAmalgamate_mutation_left w₁ w₂ A s hs hAs k l) := by
  rw [← bfzQuiver_append w₁ w₂ A s hs hAs, ← bfzAppendExchangeableEmb_false]
  rw [← WeightedIceQuiver.defrost_mutation (ι := w₁.bfzAppendExchangeableEmb w₂) (k := ⟨false, k⟩)]
  exact WeightedIceQuiver.defrost_congr
    (mutation_bfzAppendAmalgamate_false w₁ w₂ hs _ _ _ _ k) _ _ _ _ _

/-- After mutation at an exchangeable vertex of `w₂`, the amalgamation is integral at each
exchangeable vertex of `w₁ ++ w₂`. -/
theorem isIntegralAt_bfzAppendAmalgamate_mutation_right (w₁ w₂ : List (I ⊕ I))
    (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (k : w₂.BfzExchangeable) (l : (w₁ ++ w₂).BfzExchangeable) :
    (w₁.bfzAppendAmalgamate w₂ hs (w₁.bfzQuiver A s hs hAs)
        ((w₂.bfzQuiver A s hs hAs).mutation k) (w₁.weight_bfzQuiver A s hs hAs)
        (by simp)).IsIntegralAt ((w₁ ++ w₂).bfzExchangeableEmb l) := by
  rw [← mutation_bfzAppendAmalgamate_true w₁ w₂ hs _ _ _ _ k]
  exact (WeightedIceQuiver.isIntegralAt_mutation_iff _ ⟨true, k⟩).2
    (isIntegralAt_bfzAppendAmalgamate_bfzQuiver w₁ w₂ A s hs hAs l)

/-- Mutating `Q(w₁ ++ w₂)` at an exchangeable vertex of `w₂` commutes with amalgamation and
defrosting, leaving `Q(w₁)` unchanged. -/
theorem mutation_bfzQuiver_append_right (w₁ w₂ : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (k : w₂.BfzExchangeable) :
    ((w₁ ++ w₂).bfzQuiver A s hs hAs).mutation (w₁.bfzAppendRightExchangeableEmb w₂ k) =
      (w₁.bfzAppendAmalgamate w₂ hs (w₁.bfzQuiver A s hs hAs)
        ((w₂.bfzQuiver A s hs hAs).mutation k) (w₁.weight_bfzQuiver A s hs hAs) (by simp)).defrost
          (w₁.bfzAppendExchangeableEmb w₂) (w₁ ++ w₂).bfzExchangeableEmb
          (w₁.bfzExchangeableEmb_bfzAppendExchangeableEmb w₂)
          (fun l _ ↦ isIntegralAt_bfzAppendAmalgamate_mutation_right w₁ w₂ A s hs hAs k l) := by
  rw [← bfzQuiver_append w₁ w₂ A s hs hAs, ← bfzAppendExchangeableEmb_true]
  rw [← WeightedIceQuiver.defrost_mutation (ι := w₁.bfzAppendExchangeableEmb w₂) (k := ⟨true, k⟩)]
  exact WeightedIceQuiver.defrost_congr
    (mutation_bfzAppendAmalgamate_true w₁ w₂ hs _ _ _ _ k) _ _ _ _ _

/-- Mutation at a mutable vertex of the middle factor mutates that factor before amalgamation. -/
theorem mutation_bfzTripleAmalgamate_mid (u v t : List (I ⊕ I)) {s : I → ℤ}
    (hs : ∀ i, 0 < s i) (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hq₂ : q₂.weight = fun x ↦ s x.color) (k : v.BfzExchangeable) :
    (bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).mutation ⟨1, k⟩ =
      bfzTripleAmalgamate u v t hs q₀ (q₁.mutation k) q₂ hq₀ (by simp [hq₁]) hq₂ := by
  rw [bfzTripleAmalgamate, WeightedIceQuiver.mutation_amalgamate]
  apply WeightedIceQuiver.ext_weight_fullMatrix (by simp)
  simp only [bfzTripleAmalgamate, WeightedIceQuiver.fullMatrix_amalgamate]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  fin_cases i <;> simp [bfzTripleQuivers]

private theorem isIntegralAt_bfzTripleAmalgamate_mutation_mid_of_isIntegralAt
    (u v t : List (I ⊕ I)) {s : I → ℤ} (hs : ∀ i, 0 < s i)
    (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hq₂ : q₂.weight = fun x ↦ s x.color) (m : v.BfzExchangeable) (x : (u ++ v ++ t).BfzVertex)
    (hx : (bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).IsIntegralAt x) :
    (bfzTripleAmalgamate u v t hs q₀ (q₁.mutation m) q₂ hq₀ (by simp [hq₁]) hq₂).IsIntegralAt
      x := by
  rw [← mutation_bfzTripleAmalgamate_mid u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂ m]
  exact (WeightedIceQuiver.isIntegralAt_mutation_iff _ ⟨1, m⟩).2 hx

/-- After mutation at an exchangeable vertex of the middle factor `v`, the triple amalgamation
is integral at each exchangeable vertex of `u ++ v ++ t`. -/
theorem isIntegralAt_bfzTripleAmalgamate_mutation_mid (u v t : List (I ⊕ I))
    (A : Matrix I I ℤ) (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (k : v.BfzExchangeable) (l : (u ++ v ++ t).BfzExchangeable) :
    (bfzTripleAmalgamate u v t hs (u.bfzQuiver A s hs hAs)
        ((v.bfzQuiver A s hs hAs).mutation k) (t.bfzQuiver A s hs hAs)
        (u.weight_bfzQuiver A s hs hAs) (by simp) (t.weight_bfzQuiver A s hs hAs)).IsIntegralAt
      ((u ++ v ++ t).bfzExchangeableEmb l) := by
  exact isIntegralAt_bfzTripleAmalgamate_mutation_mid_of_isIntegralAt u v t hs _ _ _ _ _ _ k _
    (isIntegralAt_bfzTripleAmalgamate_bfzQuiver u v t A s hs hAs l)

private theorem mutation_defrost_bfzTripleAmalgamate_mid (u v t : List (I ⊕ I)) {s : I → ℤ}
    (hs : ∀ i, 0 < s i) (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₁ : WeightedIceQuiver v.bfzExchangeableEmb) (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hq₂ : q₂.weight = fun x ↦ s x.color) (k : v.BfzExchangeable)
    (hint : ∀ l, l ∉ Set.range (bfzTripleExchangeableEmb u v t) →
      (bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).IsIntegralAt
        ((u ++ v ++ t).bfzExchangeableEmb l)) :
    ((bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).defrost
        (bfzTripleExchangeableEmb u v t) (u ++ v ++ t).bfzExchangeableEmb
        (bfzExchangeableEmb_bfzTripleExchangeableEmb u v t) hint).mutation
        (bfzSubwordExchangeableEmb u v t k) =
      (bfzTripleAmalgamate u v t hs q₀ (q₁.mutation k) q₂ hq₀ (by simp [hq₁]) hq₂).defrost
        (bfzTripleExchangeableEmb u v t) (u ++ v ++ t).bfzExchangeableEmb
        (bfzExchangeableEmb_bfzTripleExchangeableEmb u v t)
        (fun l hl ↦ isIntegralAt_bfzTripleAmalgamate_mutation_mid_of_isIntegralAt
          u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂ k _ (hint l hl)) := by
  rw [← bfzTripleExchangeableEmb_one, ← WeightedIceQuiver.defrost_mutation
    (ι := bfzTripleExchangeableEmb u v t) (k := ⟨1, k⟩)]
  exact WeightedIceQuiver.defrost_congr
    (mutation_bfzTripleAmalgamate_mid u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂ k) _ _ _ _ _

/-- Mutating `Q(u ++ v ++ t)` at an exchangeable vertex of the middle subword `v` commutes with
triple amalgamation and defrosting, leaving `Q(u)` and `Q(t)` unchanged. -/
theorem mutation_bfzQuiver_subword (u v t : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (k : v.BfzExchangeable) :
    ((u ++ v ++ t).bfzQuiver A s hs hAs).mutation (bfzSubwordExchangeableEmb u v t k) =
      (bfzTripleAmalgamate u v t hs (u.bfzQuiver A s hs hAs)
        ((v.bfzQuiver A s hs hAs).mutation k) (t.bfzQuiver A s hs hAs)
        (u.weight_bfzQuiver A s hs hAs) (by simp) (t.weight_bfzQuiver A s hs hAs)).defrost
          (bfzTripleExchangeableEmb u v t) (u ++ v ++ t).bfzExchangeableEmb
          (bfzExchangeableEmb_bfzTripleExchangeableEmb u v t)
          (fun l _ ↦ isIntegralAt_bfzTripleAmalgamate_mutation_mid u v t A s hs hAs k l) := by
  rw [← bfzQuiver_append_append u v t A s hs hAs]
  exact mutation_defrost_bfzTripleAmalgamate_mid u v t hs _ _ _ _ _ _ k
    (fun l _ ↦ isIntegralAt_bfzTripleAmalgamate_bfzQuiver u v t A s hs hAs l)

/-- If the initial triple amalgamation is integral at each exchangeable vertex of `u ++ v ++ t`
outside the image of `bfzTripleExchangeableEmb`, it remains integral at those vertices after a
sequence of mutations in the middle factor `v`. -/
theorem isIntegralAt_bfzTripleAmalgamate_foldl_mutation (u v t : List (I ⊕ I)) {s : I → ℤ}
    (hs : ∀ i, 0 < s i) (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₂ : q₂.weight = fun x ↦ s x.color)
    (ms : List v.BfzExchangeable) (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hint1 : ∀ l, l ∉ Set.range (bfzTripleExchangeableEmb u v t) →
      (bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).IsIntegralAt
        ((u ++ v ++ t).bfzExchangeableEmb l))
    (l : (u ++ v ++ t).BfzExchangeable)
    (hl : l ∉ Set.range (bfzTripleExchangeableEmb u v t)) :
    (bfzTripleAmalgamate u v t hs q₀ (ms.foldl (fun q k ↦ q.mutation k) q₁) q₂
      hq₀ (by rw [WeightedIceQuiver.weight_foldl_mutation, hq₁]) hq₂).IsIntegralAt
      ((u ++ v ++ t).bfzExchangeableEmb l) := by
  induction ms generalizing q₁ with
  | nil => exact hint1 l hl
  | cons m _ms ih =>
    exact ih (q₁.mutation m) (by simp [hq₁]) fun l' hl' ↦
      isIntegralAt_bfzTripleAmalgamate_mutation_mid_of_isIntegralAt
        u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂ m _ (hint1 l' hl')

private theorem foldl_mutation_defrost_bfzTripleAmalgamate (u v t : List (I ⊕ I)) {s : I → ℤ}
    (hs : ∀ i, 0 < s i) (q₀ : WeightedIceQuiver u.bfzExchangeableEmb)
    (q₂ : WeightedIceQuiver t.bfzExchangeableEmb)
    (hq₀ : q₀.weight = fun x ↦ s x.color) (hq₂ : q₂.weight = fun x ↦ s x.color)
    (ms : List v.BfzExchangeable) (q₁ : WeightedIceQuiver v.bfzExchangeableEmb)
    (hq₁ : q₁.weight = fun x ↦ s x.color)
    (hint1 : ∀ l, l ∉ Set.range (bfzTripleExchangeableEmb u v t) →
      (bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).IsIntegralAt
        ((u ++ v ++ t).bfzExchangeableEmb l)) :
    (ms.map (bfzSubwordExchangeableEmb u v t)).foldl (fun q k ↦ q.mutation k)
        ((bfzTripleAmalgamate u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂).defrost
          (bfzTripleExchangeableEmb u v t) (u ++ v ++ t).bfzExchangeableEmb
          (bfzExchangeableEmb_bfzTripleExchangeableEmb u v t) hint1) =
      (bfzTripleAmalgamate u v t hs q₀ (ms.foldl (fun q k ↦ q.mutation k) q₁) q₂
        hq₀ (by rw [WeightedIceQuiver.weight_foldl_mutation, hq₁]) hq₂).defrost
          (bfzTripleExchangeableEmb u v t) (u ++ v ++ t).bfzExchangeableEmb
          (bfzExchangeableEmb_bfzTripleExchangeableEmb u v t)
          (isIntegralAt_bfzTripleAmalgamate_foldl_mutation u v t hs q₀ q₂ hq₀ hq₂ ms q₁ hq₁
            hint1) := by
  induction ms generalizing q₁ with
  | nil => rfl
  | cons m ms ih =>
    have hmut_hint : ∀ l, l ∉ Set.range (bfzTripleExchangeableEmb u v t) →
        (bfzTripleAmalgamate u v t hs q₀ (q₁.mutation m) q₂
          hq₀ (by simp [hq₁]) hq₂).IsIntegralAt ((u ++ v ++ t).bfzExchangeableEmb l) :=
      fun l hl ↦ isIntegralAt_bfzTripleAmalgamate_mutation_mid_of_isIntegralAt
        u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂ m _ (hint1 l hl)
    have hstep := mutation_defrost_bfzTripleAmalgamate_mid u v t hs q₀ q₁ q₂ hq₀ hq₁ hq₂ m hint1
    simpa only [List.map_cons, List.foldl_cons, hstep] using
      ih (q₁.mutation m) (by simp [hq₁]) hmut_hint

/-- Iterated mutations of `Q(u ++ v ++ t)` at any sequence of exchangeable vertices of `v`
localize to `Q(v)`, leaving `Q(u)` and `Q(t)` unchanged. -/
theorem foldl_mutation_bfzQuiver_subword (u v t : List (I ⊕ I)) (A : Matrix I I ℤ)
    (s : I → ℤ) (hs : ∀ i, 0 < s i) (hAs : ∀ i j, s i * A j i = s j * A i j)
    (ms : List v.BfzExchangeable) :
    (ms.map (bfzSubwordExchangeableEmb u v t)).foldl (fun q k ↦ q.mutation k)
        ((u ++ v ++ t).bfzQuiver A s hs hAs) =
      (bfzTripleAmalgamate u v t hs (u.bfzQuiver A s hs hAs)
        (ms.foldl (fun q k ↦ q.mutation k) (v.bfzQuiver A s hs hAs))
        (t.bfzQuiver A s hs hAs) (u.weight_bfzQuiver A s hs hAs)
        (by rw [WeightedIceQuiver.weight_foldl_mutation, v.weight_bfzQuiver A s hs hAs])
        (t.weight_bfzQuiver A s hs hAs)).defrost
          (bfzTripleExchangeableEmb u v t) (u ++ v ++ t).bfzExchangeableEmb
          (bfzExchangeableEmb_bfzTripleExchangeableEmb u v t)
          (isIntegralAt_bfzTripleAmalgamate_foldl_mutation u v t hs _ _ _ _ ms _ _
            (fun l _ ↦ isIntegralAt_bfzTripleAmalgamate_bfzQuiver u v t A s hs hAs l)) := by
  rw [← bfzQuiver_append_append u v t A s hs hAs]
  exact foldl_mutation_defrost_bfzTripleAmalgamate u v t hs _ _ _ _ ms _ _ _

/-! ### Low-rank sanity checks -/

private example :
    (([] : List (Fin 1 ⊕ Fin 1)).bfzQuiver !![(2 : ℤ)] ![1] (fun i ↦ by fin_cases i; decide)
      (fun i j ↦ by fin_cases i; fin_cases j; rfl)).fullMatrix = 0 := by
  rw [fullMatrix_bfzQuiver_eq_sum]
  simp

private example :
    (([.inr 0, .inl 0] : List (Fin 1 ⊕ Fin 1)).bfzQuiver !![(2 : ℤ)] ![1]
      (fun i ↦ by fin_cases i; decide) (fun i j ↦ by fin_cases i; fin_cases j; rfl)).matrix =
      ([.inr 0, .inl 0] : List (Fin 1 ⊕ Fin 1)).bfzExchangeMatrix !![(2 : ℤ)] :=
  bfzQuiver_matrix _ _ _ _ _

private example :
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, -2; -1, 2]
    let s : Fin 2 → ℤ := ![2, 1]
    have hs : ∀ i, 0 < s i := fun i ↦ by fin_cases i <;> decide
    have hAs : ∀ i j, s i * A j i = s j * A i j := fun i j ↦ by
      fin_cases i <;> fin_cases j <;> decide
    (([.inl 0, .inl 1, .inr 0, .inr 1] : List (Fin 2 ⊕ Fin 2)).bfzQuiver A s hs hAs).matrix =
      ([.inl 0, .inl 1, .inr 0, .inr 1] : List (Fin 2 ⊕ Fin 2)).bfzExchangeMatrix A :=
  bfzQuiver_matrix _ _ _ _ _

end List
