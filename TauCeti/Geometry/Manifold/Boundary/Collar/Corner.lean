/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Interval.Set.Instances
public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.Order.MinCoord

/-!
# Diagonal collars at corners

The corner `[0, δ)^ι × T ⊆ (ι → ℝ) × N`, for a finite type `ι` and a subset `T` of a topological
space `N`, has as *faces* its points with some vanishing coordinate in `ι`
(`TauCeti.cornerFaces`). A product of two spaces with boundary has corners, where the two
boundaries meet. This file shows, without any chart, that the faces of a corner, and the boundary
of a product near its corners, are collared.

* **The diagonal collar.** The faces of a corner are collared by pushing a face point `(a, v)`
  along the diagonal to `(a + t (δ - max a), v)` at depth `t ∈ [0, 1)`
  (`TauCeti.cornerFacesCollar`); conversely a point `(a', v)` has depth `m / (δ - max a' + m)`
  over the face point `(a' - m, v)`, where `m = min a'`. The extreme coordinates are
  `TauCeti.maxCoord` and `TauCeti.minCoord`. This is the bounded form of the diagonal collar of
  the quadrant (`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`); the corner balls of
  `TauCeti.Geometry.Manifold.Corners.CornerBall` are the case `T = B(0, δ)`.
* **Products of two collars.** In `(N₁ × [0, 1)) × (N₂ × [0, 1))`, the points at which one of the
  two depths vanishes are collared, for arbitrary topological spaces `N₁` and `N₂`
  (`TauCeti.isCollared_subtypeVal_setOf_eq_zero_or_eq_zero`): they are the faces of the corner
  `[0, 1)² × (N₁ × N₂)`.
* **Corners of products.** If `A ⊆ X` and `B ⊆ Y` are locally collared at `a` and `b`, then the
  boundary `A × Y ∪ X × B` of `X × Y` is locally collared at the corner `(a, b)`
  (`TauCeti.IsLocallyCollaredAt.subtypeVal_prod_univ_union_univ_prod`), since through the two
  local collars a neighbourhood of `(a, b)` is a product of two collars. This gives the local
  collars at corners that are products of a collared space with an interval, as near the
  half-trajectories of a Latour cell that stop at a sink.

## Main results

* `TauCeti.isCollar_cornerFacesCollar`: the diagonal collar of the faces of a corner.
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

section Faces

variable {ι N : Type*}

variable (ι) in
/-- The *faces* of the corner `[0, δ)^ι × T ⊆ (ι → ℝ) × N`: its points with some vanishing
coordinate in `ι`. -/
def cornerFaces (δ : ℝ) (T : Set N) : Set ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T) :=
  {s | ∃ i, (s : (ι → ℝ) × N).1 i = 0}

@[simp]
theorem mem_cornerFaces {δ : ℝ} {T : Set N} {s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T)} :
    s ∈ cornerFaces ι δ T ↔ ∃ i, (s : (ι → ℝ) × N).1 i = 0 :=
  Iff.rfl

variable [Fintype ι] [Nonempty ι] {δ : ℝ} {T : Set N}

/-- The coordinates in `ι` of a point of the corner stay below `δ`. -/
private theorem maxCoord_fst_lt (s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T)) :
    maxCoord (s : (ι → ℝ) × N).1 < δ :=
  maxCoord_lt_iff.2 fun i ↦ (s.property.1 i (mem_univ i)).2

/-- The coordinates in `ι` of a point of the corner are nonnegative. -/
private theorem minCoord_fst_nonneg (s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T)) :
    0 ≤ minCoord (s : (ι → ℝ) × N).1 :=
  le_minCoord_iff.2 fun i ↦ (s.property.1 i (mem_univ i)).1

/-- The denominator `δ - max a + min a` of the depth of a point `(a, v)` of the corner is
positive. -/
private theorem depth_denom_pos (s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T)) :
    0 < δ - maxCoord (s : (ι → ℝ) × N).1 + minCoord (s : (ι → ℝ) × N).1 := by
  linarith [maxCoord_fst_lt s, minCoord_fst_nonneg s]

/-- The push of a face point `(a, v)` to depth `t`: `(a + t (δ - max a), v)`. -/
private theorem push_mem (s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T))
    (t : Ico (0 : ℝ) 1) :
    ((fun i ↦ (s : (ι → ℝ) × N).1 i + t * (δ - maxCoord (s : (ι → ℝ) × N).1)),
      (s : (ι → ℝ) × N).2) ∈ (univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T := by
  have hg : 0 < δ - maxCoord (s : (ι → ℝ) × N).1 := sub_pos.2 (maxCoord_fst_lt s)
  have hτ := mul_lt_of_lt_one_left hg t.property.2
  refine ⟨fun i _ ↦ ⟨add_nonneg (s.property.1 i (mem_univ i)).1
    (mul_nonneg t.property.1 hg.le), ?_⟩, s.property.2⟩
  linarith [le_maxCoord (s : (ι → ℝ) × N).1 i]

/-- The face point `(a - min a, v)` below a point `(a, v)` of the corner. -/
private theorem drop_mem (s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T)) :
    ((fun i ↦ (s : (ι → ℝ) × N).1 i - minCoord (s : (ι → ℝ) × N).1), (s : (ι → ℝ) × N).2) ∈
      (univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T :=
  ⟨fun i _ ↦ ⟨sub_minCoord_nonneg _ i, by
    linarith [(s.property.1 i (mem_univ i)).2, minCoord_fst_nonneg s]⟩, s.property.2⟩

variable [TopologicalSpace N]

variable (ι δ T) in
/-- **The diagonal collar of the faces of a corner.** In the corner `[0, δ)^ι × T` of
`(ι → ℝ) × N`, a face point `(a, v)` at depth `t ∈ [0, 1)` goes to `(a + τ, v)` with
`τ = t (δ - max a)`; a point `(a', v)` comes from the face point `(a' - m, v)` at depth
`m / (δ - max a' + m)`, where `m = min a'`. The transverse coordinate `v ∈ T` is carried along.
This is the bounded form of the diagonal collar of the quadrant
(`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`). -/
noncomputable def cornerFacesCollar :
    cornerFaces ι δ T × Ico (0 : ℝ) 1 ≃ₜ ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T) where
  toFun q := ⟨_, push_mem q.1.val q.2⟩
  invFun s :=
    (⟨⟨_, drop_mem s⟩, exists_sub_minCoord_eq_zero (s : (ι → ℝ) × N).1⟩,
      ⟨minCoord (s : (ι → ℝ) × N).1 /
          (δ - maxCoord (s : (ι → ℝ) × N).1 + minCoord (s : (ι → ℝ) × N).1),
        div_nonneg (minCoord_fst_nonneg s) (depth_denom_pos s).le,
        (div_lt_one (depth_denom_pos s)).2
          (lt_add_of_pos_left _ (sub_pos.2 (maxCoord_fst_lt s)))⟩)
  left_inv q := by
    obtain ⟨⟨⟨⟨a, v⟩, hs⟩, ha⟩, t⟩ := q
    have h0 : minCoord a = 0 :=
      let ⟨i, hi⟩ := ha
      minCoord_eq_of_forall_ge (fun j ↦ (hs.1 j (mem_univ j)).1) hi
    have hg : δ - maxCoord a ≠ 0 := (sub_pos.2 (maxCoord_fst_lt ⟨(a, v), hs⟩)).ne'
    -- Pushing every coordinate by `τ` adds `τ` to the smallest and to the largest one.
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl))) (Subtype.ext ?_)
    · simp only [minCoord_add, h0, zero_add, add_sub_cancel_right]
    · simp only [minCoord_add, maxCoord_add, h0, zero_add]
      rw [div_eq_iff (ne_of_eq_of_ne (by ring) hg)]
      ring
  right_inv s := by
    obtain ⟨⟨a, v⟩, hs⟩ := s
    have hd := depth_denom_pos ⟨(a, v), hs⟩
    -- The face point has largest coordinate `max a - min a`, so the push recovers `min a`.
    have hτ : minCoord a / (δ - maxCoord a + minCoord a) *
        (δ - maxCoord fun i ↦ a i - minCoord a) = minCoord a := by
      rw [maxCoord_sub]
      field_simp
      ring
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl)
    simp only [hτ, sub_add_cancel]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    fun_prop (disch := exact fun s ↦ (depth_denom_pos s).ne')

/-- The diagonal collar is the push `(a, v) ↦ (a + t (δ - max a), v)`. -/
@[simp]
theorem coe_cornerFacesCollar_apply (q : cornerFaces ι δ T × Ico (0 : ℝ) 1) :
    (cornerFacesCollar ι δ T q : (ι → ℝ) × N) =
      ((fun i ↦ (q.1.val : (ι → ℝ) × N).1 i + q.2 * (δ - maxCoord (q.1.val : (ι → ℝ) × N).1)),
        (q.1.val : (ι → ℝ) × N).2) := by
  rfl

/-- The face point of `(a, v)` under the diagonal collar is `(a - min a, v)`. -/
@[simp]
theorem coe_cornerFacesCollar_symm_apply_fst (s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T)) :
    (((cornerFacesCollar ι δ T).symm s).1 : (ι → ℝ) × N) =
      ((fun i ↦ (s : (ι → ℝ) × N).1 i - minCoord (s : (ι → ℝ) × N).1), (s : (ι → ℝ) × N).2) := by
  rfl

/-- The depth of `(a, v)` under the diagonal collar is `min a / (δ - max a + min a)`. -/
@[simp]
theorem coe_cornerFacesCollar_symm_apply_snd (s : ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T)) :
    (((cornerFacesCollar ι δ T).symm s).2 : ℝ) =
      minCoord (s : (ι → ℝ) × N).1 /
        (δ - maxCoord (s : (ι → ℝ) × N).1 + minCoord (s : (ι → ℝ) × N).1) := by
  rfl

/-- The diagonal collar at depth `0` is the identity on the faces. -/
@[simp]
theorem cornerFacesCollar_apply_zero (a : cornerFaces ι δ T) :
    cornerFacesCollar ι δ T (a, 0) = a :=
  Subtype.ext ((coe_cornerFacesCollar_apply (a, _)).trans (by simp))

variable (ι δ T) in
/-- **The faces of a corner are collared** by the diagonal collar. -/
theorem isCollar_cornerFacesCollar :
    IsCollar (Subtype.val : cornerFaces ι δ T → ↥((univ.pi fun _ : ι ↦ Ico (0 : ℝ) δ) ×ˢ T))
      (cornerFacesCollar ι δ T) :=
  ⟨(cornerFacesCollar ι δ T).isOpenEmbedding, cornerFacesCollar_apply_zero⟩

end Faces

variable (N₁ N₂ : Type*) [TopologicalSpace N₁] [TopologicalSpace N₂]

/-- **The boundary of a product of two collars is collared.** In
`(N₁ × [0, 1)) × (N₂ × [0, 1))`, the points at which one of the two depths vanishes, the union of
the faces `(N₁ × {0}) × (N₂ × [0, 1))` and `(N₁ × [0, 1)) × (N₂ × {0})` meeting in the corner
`(N₁ × {0}) × (N₂ × {0})`, have a collar. Reading the two depths as the coordinates of
`[0, 1)²` and the two factors as the transverse coordinate, this boundary is the union of the
faces of the corner `[0, 1)² × (N₁ × N₂)`, collared by the diagonal collar
`TauCeti.cornerFacesCollar`. -/
theorem isCollared_subtypeVal_setOf_eq_zero_or_eq_zero :
    IsCollared (Subtype.val :
      {p : (N₁ × Ico (0 : ℝ) 1) × (N₂ × Ico (0 : ℝ) 1) | (p.1.2 : ℝ) = 0 ∨ (p.2.2 : ℝ) = 0} →
        (N₁ × Ico (0 : ℝ) 1) × (N₂ × Ico (0 : ℝ) 1)) := by
  -- The product of two collars is the corner `[0, 1)² × (N₁ × N₂)`.
  let Ψ : (N₁ × Ico (0 : ℝ) 1) × (N₂ × Ico (0 : ℝ) 1) ≃ₜ
      ↥((univ.pi fun _ : Fin 2 ↦ Ico (0 : ℝ) 1) ×ˢ (univ : Set (N₁ × N₂))) :=
    { toFun p := ⟨(![(p.1.2 : ℝ), p.2.2], (p.1.1, p.2.1)),
        Fin.forall_fin_two.2 ⟨fun _ ↦ p.1.2.property, fun _ ↦ p.2.2.property⟩, mem_univ _⟩
      invFun s := ((s.val.2.1, ⟨s.val.1 0, s.property.1 0 (mem_univ _)⟩),
        (s.val.2.2, ⟨s.val.1 1, s.property.1 1 (mem_univ _)⟩))
      left_inv _ := rfl
      right_inv s := Subtype.ext (Prod.ext (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) rfl)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact IsCollared.of_homeomorph Ψ (fun _ ↦ by rw [mem_cornerFaces, Fin.exists_fin_two]; rfl)
    (isCollar_cornerFacesCollar (Fin 2) 1 (univ : Set (N₁ × N₂))).isCollared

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
