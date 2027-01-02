/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Pushout

/-!
# The open cover of a boundary pushout by its interiors and a seam cylinder

Let `M` and `N` be topological manifolds modelled on the half-space `𝓡∂ (n + 1)` and let
`e : ∂M ≃ ∂N` be a homeomorphism of their boundaries. Atlases on the boundary pushout `M ∪_e N`
are assembled from three open pieces: the interiors of `M` and `N` and a cylinder
`∂M × (-1, 1)` embedded around the seam. This file records the part of that construction which
does not depend on the regularity of the atlas, so that the smooth atlas of
`Gluing/Boundary/Basic.lean` and the PL atlas of `PLGroupoid/Gluing/Boundary/Basic.lean` share it.

The seam piece is any open embedding `σ` of the cylinder whose image contains the seam. Its
signed depth `TauCeti.BoundaryPushout.signedDepth` is the open interval `(-1, 1)`, read as an
open subset of `ℝ` so that the cylinder is a product. Since the interiors of `M` and `N` do not
meet, the transitions between the pieces reduce to the identities and to the transitions between
the seam cylinder and each interior (`TauCeti.BoundaryPushout.exists_transition_of_seam`). When
nonnegative depths go to `M` and nonpositive ones to `N`, a point of the cylinder sent into the
interior of `M` has positive depth, and one sent into the interior of `N` has negative depth.

## Main definitions

* `TauCeti.BoundaryPushout.signedDepth`: the open interval `(-1, 1)` of signed depths.
* `TauCeti.BoundaryPushout.depthOfNormal`, `TauCeti.BoundaryPushout.negDepthOfNormal`: a collar
  parameter in `[0, 1)` and its opposite, read as signed depths.
* `TauCeti.BoundaryPushout.Piece`, `TauCeti.BoundaryPushout.pieceMap`: the three pieces and their
  embeddings into `M ∪_e N`.

## Main results

* `TauCeti.BoundaryPushout.isOpenEmbedding_pieceMap`, `TauCeti.BoundaryPushout.exists_pieceMap_eq`:
  the pieces form an open cover.
* `TauCeti.BoundaryPushout.exists_transition_of_seam`: transitions of a given kind exist between
  all pieces once they exist between the seam cylinder and each interior.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Function Set Filter Topology TopologicalSpace
open scoped Manifold

namespace TauCeti

open _root_.TauCeti.EuclideanHalfSpace

universe u

namespace BoundaryPushout

/-! ### Signed depths -/

/-- The open interval `(-1, 1)` of signed depths across the seam, as an open subset of `ℝ`. -/
def signedDepth : Opens ℝ := ⟨Ioo (-1) 1, isOpen_Ioo⟩

/-- A signed depth is a real number in `(-1, 1)`. -/
@[simp]
theorem mem_signedDepth {t : ℝ} : t ∈ signedDepth ↔ t ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

/-- A signed depth is larger than `-1`. -/
theorem neg_one_lt_signedDepth (t : signedDepth) : -1 < (t : ℝ) :=
  (mem_signedDepth.1 t.property).1

/-- A signed depth is smaller than `1`. -/
theorem signedDepth_lt_one (t : signedDepth) : (t : ℝ) < 1 :=
  (mem_signedDepth.1 t.property).2

/-- The opposite of a signed depth is a signed depth. -/
theorem neg_mem_signedDepth (t : signedDepth) : -(t : ℝ) ∈ signedDepth :=
  mem_signedDepth.2 ⟨by linarith [signedDepth_lt_one t], by linarith [neg_one_lt_signedDepth t]⟩

/-- The depth of a collar parameter `t ∈ [0, 1)`, as a signed depth. -/
def depthOfNormal (t : normalIioOpens 1) : signedDepth :=
  ⟨(t : EuclideanHalfSpace 1).val 0, mem_signedDepth.2 ⟨by
    linarith [(t : EuclideanHalfSpace 1).property], mem_normalIioOpens.1 t.property⟩⟩

/-- The opposite of the depth of a collar parameter `t ∈ [0, 1)`, as a signed depth. -/
def negDepthOfNormal (t : normalIioOpens 1) : signedDepth :=
  ⟨-(t : EuclideanHalfSpace 1).val 0, mem_signedDepth.2 ⟨by
    linarith [mem_normalIioOpens.1 t.property], by
    linarith [(t : EuclideanHalfSpace 1).property]⟩⟩

/-- The signed depth of a collar parameter `t` is its normal coordinate. -/
@[simp]
theorem coe_depthOfNormal (t : normalIioOpens 1) :
    ((depthOfNormal t : signedDepth) : ℝ) = (t : EuclideanHalfSpace 1).val 0 :=
  (rfl)

/-- The opposite signed depth of a collar parameter `t` is the opposite of its normal
coordinate. -/
@[simp]
theorem coe_negDepthOfNormal (t : normalIioOpens 1) :
    ((negDepthOfNormal t : signedDepth) : ℝ) = -(t : EuclideanHalfSpace 1).val 0 :=
  (rfl)

/-! ### The three pieces -/

variable {n : ℕ} {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace (EuclideanHalfSpace (n + 1)) M] [ChartedSpace (EuclideanHalfSpace (n + 1)) N]
  {e : ↥((𝓡∂ (n + 1)).boundary M) ≃ₜ ↥((𝓡∂ (n + 1)).boundary N)}
  (σ : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth → BoundaryPushout e)

/-- The three open pieces covering `M ∪_e N`: the two interiors and the cylinder around the
seam. -/
inductive Piece
  | left
  | right
  | seam

variable (n M N) in
/-- The underlying space of a piece. -/
def Piece.carrier : Piece → Type u
  | .left => (𝓡∂ (n + 1)).interior M
  | .right => (𝓡∂ (n + 1)).interior N
  | .seam => ↥((𝓡∂ (n + 1)).boundary M) × signedDepth

instance Piece.instTopologicalSpace (j : Piece) :
    TopologicalSpace (Piece.carrier n M N j) :=
  match j with
  | .left => inferInstanceAs (TopologicalSpace ((𝓡∂ (n + 1)).interior M))
  | .right => inferInstanceAs (TopologicalSpace ((𝓡∂ (n + 1)).interior N))
  | .seam => inferInstanceAs (TopologicalSpace (↥((𝓡∂ (n + 1)).boundary M) × signedDepth))

/-- The maps of the pieces into `M ∪_e N`: the inclusions of the interiors and the seam map `σ`. -/
def pieceMap : (j : Piece) → Piece.carrier n M N j → BoundaryPushout e
  | .left => ((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e))
  | .right => ((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e))
  | .seam => σ

@[simp]
theorem pieceMap_left :
    pieceMap σ .left =
      ((𝓡∂ (n + 1)).interior M).domRestrict (pushout.inl (seamInl M) (seamInr e)) :=
  (rfl)

@[simp]
theorem pieceMap_right :
    pieceMap σ .right =
      ((𝓡∂ (n + 1)).interior N).domRestrict (pushout.inr (seamInl M) (seamInr e)) :=
  (rfl)

@[simp]
theorem pieceMap_seam : pieceMap σ .seam = σ :=
  (rfl)

/-- If the seam map is an open embedding, so are the maps of all three pieces. -/
theorem isOpenEmbedding_pieceMap (hσ : IsOpenEmbedding σ) : ∀ j, IsOpenEmbedding (pieceMap σ j)
  | .left => isOpenEmbedding_inl_interior e
  | .right => isOpenEmbedding_inr_interior e
  | .seam => hσ

/-- If the image of the seam map contains the seam, the three pieces cover `M ∪_e N`. -/
theorem exists_pieceMap_eq
    (hσ : ∀ x : (𝓡∂ (n + 1)).boundary M, pushout.inl (seamInl M) (seamInr e) (x : M) ∈ range σ)
    (z : BoundaryPushout e) : ∃ j y, pieceMap σ j y = z := by
  by_cases hz : z ∈ range σ
  · obtain ⟨p, hp⟩ := hz
    exact ⟨.seam, p, hp⟩
  have hs : z ∈ (range fun x : (𝓡∂ (n + 1)).boundary M ↦
      pushout.inl (seamInl M) (seamInr e) (x : M))ᶜ := by
    rintro ⟨x, rfl⟩
    exact hz (hσ x)
  rw [compl_seam_eq_union_interiors] at hs
  rcases hs with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
  · exact ⟨.left, ⟨x, hx⟩, rfl⟩
  · exact ⟨.right, ⟨y, hy⟩, rfl⟩

/-- The interiors of `M` and `N` do not meet in `M ∪_e N`. -/
theorem pieceMap_left_ne_right (x : (𝓡∂ (n + 1)).interior M) (y : (𝓡∂ (n + 1)).interior N) :
    pieceMap σ .left x ≠ pieceMap σ .right y := by
  intro h
  simp only [pieceMap, Set.domRestrict_apply] at h
  exact disjoint_left.1 (disjoint_image_inl_interior_image_inr_interior e)
    ⟨x, x.property, rfl⟩ ⟨y, y.property, h.symm⟩

/-- If the seam map sends nonpositive depths to `N`, a point of the cylinder sent into the
interior of `M` has positive depth. -/
theorem pos_of_eq_inl
    (hσ : ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth, (p.2 : ℝ) ≤ 0 →
      σ p ∈ range (pushout.inr (seamInl M) (seamInr e)))
    {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth} {x : (𝓡∂ (n + 1)).interior M}
    (h : σ p = pushout.inl (seamInl M) (seamInr e) x) : 0 < (p.2 : ℝ) := by
  by_contra hp
  have hx : pushout.inl (seamInl M) (seamInr e) (x : M) ∈
      (range (pushout.inr (seamInl M) (seamInr e)))ᶜ := by
    rw [← image_inl_interior]
    exact mem_image_of_mem _ x.property
  exact hx (h ▸ hσ p (not_lt.1 hp))

/-- If the seam map sends nonnegative depths to `M`, a point of the cylinder sent into the
interior of `N` has negative depth. -/
theorem neg_of_eq_inr
    (hσ : ∀ p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth, 0 ≤ (p.2 : ℝ) →
      σ p ∈ range (pushout.inl (seamInl M) (seamInr e)))
    {p : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth} {y : (𝓡∂ (n + 1)).interior N}
    (h : σ p = pushout.inr (seamInl M) (seamInr e) y) : (p.2 : ℝ) < 0 := by
  by_contra hp
  have hy : pushout.inr (seamInl M) (seamInr e) (y : N) ∈
      (range (pushout.inl (seamInl M) (seamInr e)))ᶜ := by
    rw [← image_inr_interior]
    exact mem_image_of_mem _ y.property
  exact hy (h ▸ hσ p (not_lt.1 hp))

/-- **Transitions between the pieces.** Let `P j k x T` be a property of maps `T` from the piece
`j` to the piece `k`, near `x`, which the identities have. If maps with this property read every
overlap between the seam cylinder and each interior, in both directions, then they read every
overlap between two pieces. -/
theorem exists_transition_of_seam
    {P : (j k : Piece) → Piece.carrier n M N j → (Piece.carrier n M N j → Piece.carrier n M N k) →
      Prop}
    (hid : ∀ j x, P j j x id)
    (hleft : ∀ (x : (𝓡∂ (n + 1)).interior M) (y : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth),
      pieceMap σ .left x = σ y →
        (∃ T, P .left .seam x T ∧ pieceMap σ .seam ∘ T =ᶠ[𝓝 x] pieceMap σ .left) ∧
          ∃ T, P .seam .left y T ∧ pieceMap σ .left ∘ T =ᶠ[𝓝 y] pieceMap σ .seam)
    (hright : ∀ (x : (𝓡∂ (n + 1)).interior N) (y : ↥((𝓡∂ (n + 1)).boundary M) × signedDepth),
      pieceMap σ .right x = σ y →
        (∃ T, P .right .seam x T ∧ pieceMap σ .seam ∘ T =ᶠ[𝓝 x] pieceMap σ .right) ∧
          ∃ T, P .seam .right y T ∧ pieceMap σ .right ∘ T =ᶠ[𝓝 y] pieceMap σ .seam)
    (j k : Piece) (x : Piece.carrier n M N j) (y : Piece.carrier n M N k)
    (hxy : pieceMap σ j x = pieceMap σ k y) :
    ∃ T, P j k x T ∧ pieceMap σ k ∘ T =ᶠ[𝓝 x] pieceMap σ j := by
  cases j <;> cases k
  case left.left | right.right | seam.seam => exact ⟨id, hid _ x, .rfl⟩
  case left.right => exact (pieceMap_left_ne_right σ x y hxy).elim
  case right.left => exact (pieceMap_left_ne_right σ y x hxy.symm).elim
  case left.seam => exact (hleft x y hxy).1
  case right.seam => exact (hright x y hxy).1
  case seam.left => exact (hleft y x hxy.symm).2
  case seam.right => exact (hright y x hxy.symm).2

end BoundaryPushout

end TauCeti
