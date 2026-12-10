/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Topology.Compactness.InjOnChart
public import TauCeti.Topology.Instances.Real.NonnegBall
public import TauCeti.Topology.Order.MinCoord
import TauCeti.Topology.Homeomorph.SetCongr

/-!
# Corner-ball charts and local collars at corners

Let `F` be a normed group and `ι` a nonempty finite type. The *corner ball* of radius `δ` is
`[0, δ)^ι × B(0, δ) ⊆ (ι → ℝ) × F` (`TauCeti.cornerBall`), and its points with some vanishing
coordinate in `ι` form its *faces* (`TauCeti.cornerBallFaces`). It is the local model of a space
with corners of codimension `|ι|` along a stratum modelled on `F`, such as a compactified space of
trajectories at a trajectory broken `|ι|` times, where the coordinates in `ι` are the gluing
parameters at the breaks. For `ι` a singleton it is the half-ball of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall`. This file proves two facts about spaces
locally modelled on a corner ball.

* **Charts from compactness.** Let `Ξ : L → (ι → ℝ) × F` be a map that is continuous and
  injective on a compact neighbourhood of `w`, with nonnegative coordinates in `ι` there and
  `Ξ w = 0`. If the points near `0` with positive coordinates in `ι` are hit, `Ξ (Λ s) = s`, by
  points `Λ s` that converge to `w` as `s` tends to `0`, then `Ξ` restricts to a homeomorphism
  from an open neighbourhood of `w` onto a corner ball
  (`TauCeti.exists_homeomorph_cornerBall_of_injOn`). This is the case of the closed orthant, the
  closure of the open one, of `TauCeti.exists_homeomorph_inter_ball_of_injOn`.
* **Collars from charts.** The union of the faces of the corner ball is collared in it by the
  diagonal collar `TauCeti.cornerBallFacesCollar`: a face point `(a, v)`, with `min a = 0`, is
  pushed into the corner ball along the diagonal,
  `(a + τ, v)` with `τ = t (δ - max a)` at depth `t ∈ [0, 1)`; conversely a point `(a', v)` has
  depth `m / (δ - max a' + m)` over the face point `(a' - m, v)`, where `m = min a'`; the extreme
  coordinates are `TauCeti.maxCoord` and `TauCeti.minCoord`. This is the
  bounded form of the diagonal collar of the quadrant
  (`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`). So if a subset `B` of a space corresponds,
  under a homeomorphism `χ` from an open set `O` onto the corner ball, to the union of its faces,
  then the points of `B` in `O` have a collar, in the sense of `TauCeti.IsCollar`, whose points of
  positive depth lie outside `B` (`TauCeti.exists_isCollar_of_homeomorph_cornerBall`). This is the
  local collar of M. Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at a corner.

Together they produce local collars of a boundary at its corners from an injective reading of a
compact neighbourhood by depth coordinates and a transverse coordinate.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962), 331–341
  (local collars).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Appendix A (the compactified spaces of trajectories as manifolds with
  corners).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 5.2.1.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

variable {L ι F : Type*} [TopologicalSpace L] [NormedAddCommGroup F]

variable (ι F) in
/-- The *corner ball* `[0, δ)^ι × B(0, δ)` in `(ι → ℝ) × F`. -/
def cornerBall (δ : ℝ) : Set ((ι → ℝ) × F) :=
  (Set.univ.pi fun _ ↦ Ico 0 δ) ×ˢ ball 0 δ

theorem cornerBall_def (δ : ℝ) :
    cornerBall ι F δ = (Set.univ.pi fun _ ↦ Ico 0 δ) ×ˢ ball 0 δ :=
  (rfl)

@[simp]
theorem mem_cornerBall {δ : ℝ} {s : (ι → ℝ) × F} :
    s ∈ cornerBall ι F δ ↔ (∀ i, 0 ≤ s.1 i ∧ s.1 i < δ) ∧ ‖s.2‖ < δ := by
  simp [cornerBall_def]

variable (ι F) in
/-- The *faces* of the corner ball: its points with some vanishing coordinate in `ι`. -/
def cornerBallFaces (δ : ℝ) : Set (cornerBall ι F δ) :=
  {s | ∃ i, (s : (ι → ℝ) × F).1 i = 0}

@[simp]
theorem mem_cornerBallFaces {δ : ℝ} {s : cornerBall ι F δ} :
    s ∈ cornerBallFaces ι F δ ↔ ∃ i, (s : (ι → ℝ) × F).1 i = 0 :=
  Iff.rfl

variable [Fintype ι] [Nonempty ι]

/-- The coordinates in `ι` of a point of the corner ball stay below `δ`. -/
private theorem maxCoord_fst_lt {δ : ℝ} (s : cornerBall ι F δ) : maxCoord (s : (ι → ℝ) × F).1 < δ :=
  maxCoord_lt_iff.2 fun i ↦ ((mem_cornerBall.1 s.property).1 i).2

/-- The coordinates in `ι` of a point of the corner ball are nonnegative. -/
private theorem minCoord_fst_nonneg {δ : ℝ} (s : cornerBall ι F δ) :
    0 ≤ minCoord (s : (ι → ℝ) × F).1 :=
  le_minCoord_iff.2 fun i ↦ ((mem_cornerBall.1 s.property).1 i).1

/-- The denominator `δ - max a + min a` of the depth of a point `(a, v)` of the corner ball is
positive. -/
private theorem depth_denom_pos {δ : ℝ} (s : cornerBall ι F δ) :
    0 < δ - maxCoord (s : (ι → ℝ) × F).1 + minCoord (s : (ι → ℝ) × F).1 := by
  linarith [maxCoord_fst_lt s, minCoord_fst_nonneg s]

/-- The push of a face point `(a, v)` to depth `t`: `(a + t (δ - max a), v)`. -/
private theorem push_mem {δ : ℝ} (s : cornerBall ι F δ) (t : Ico (0 : ℝ) 1) :
    ((fun i ↦ (s : (ι → ℝ) × F).1 i + t * (δ - maxCoord (s : (ι → ℝ) × F).1)),
      (s : (ι → ℝ) × F).2) ∈ cornerBall ι F δ := by
  have hg : 0 < δ - maxCoord (s : (ι → ℝ) × F).1 := sub_pos.2 (maxCoord_fst_lt s)
  have hτ := mul_lt_of_lt_one_left hg t.property.2
  refine mem_cornerBall.2 ⟨fun i ↦ ⟨add_nonneg ((mem_cornerBall.1 s.property).1 i).1
    (mul_nonneg t.property.1 hg.le), ?_⟩, (mem_cornerBall.1 s.property).2⟩
  linarith [le_maxCoord (s : (ι → ℝ) × F).1 i]

/-- The face point `(a - min a, v)` below a point `(a, v)` of the corner ball. -/
private theorem drop_mem {δ : ℝ} (s : cornerBall ι F δ) :
    ((fun i ↦ (s : (ι → ℝ) × F).1 i - minCoord (s : (ι → ℝ) × F).1), (s : (ι → ℝ) × F).2) ∈
      cornerBall ι F δ :=
  mem_cornerBall.2 ⟨fun i ↦ ⟨sub_minCoord_nonneg _ i, by
    linarith [((mem_cornerBall.1 s.property).1 i).2, minCoord_fst_nonneg s]⟩,
    (mem_cornerBall.1 s.property).2⟩

variable (ι F) in
/-- **The diagonal collar of the faces of the corner ball.** A face point `(a, v)` at depth
`t ∈ [0, 1)` goes to `(a + τ, v)` with `τ = t (δ - max a)`; a point `(a', v)` comes from the face
point `(a' - m, v)` at depth `m / (δ - max a' + m)`, where `m = min a'`. -/
noncomputable def cornerBallFacesCollar (δ : ℝ) :
    cornerBallFaces ι F δ × Ico (0 : ℝ) 1 ≃ₜ cornerBall ι F δ where
  toFun q := ⟨_, push_mem q.1.val q.2⟩
  invFun s :=
    (⟨⟨_, drop_mem s⟩, exists_sub_minCoord_eq_zero (s : (ι → ℝ) × F).1⟩,
      ⟨minCoord (s : (ι → ℝ) × F).1 /
          (δ - maxCoord (s : (ι → ℝ) × F).1 + minCoord (s : (ι → ℝ) × F).1),
        div_nonneg (minCoord_fst_nonneg s) (depth_denom_pos s).le,
        (div_lt_one (depth_denom_pos s)).2
          (lt_add_of_pos_left _ (sub_pos.2 (maxCoord_fst_lt s)))⟩)
  left_inv q := by
    obtain ⟨⟨⟨⟨a, v⟩, hs⟩, ha⟩, t⟩ := q
    have h0 : minCoord a = 0 :=
      let ⟨i, hi⟩ := ha
      minCoord_eq_of_forall_le (fun j ↦ ((mem_cornerBall.1 hs).1 j).1) hi
    have hg : δ - maxCoord a ≠ 0 := (sub_pos.2 (maxCoord_fst_lt ⟨(a, v), hs⟩)).ne'
    -- Pushing every coordinate by `τ` adds `τ` to the smallest and to the largest one.
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl))) (Subtype.ext ?_)
    · simp only [minCoord_add, h0, zero_add, add_sub_cancel_right]
    · simp only [minCoord_add, maxCoord_add, h0, zero_add]
      rw [show δ - (maxCoord a + t * (δ - maxCoord a)) + t * (δ - maxCoord a) = δ - maxCoord a by
        ring]
      exact mul_div_cancel_right₀ _ hg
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
theorem coe_cornerBallFacesCollar_apply {δ : ℝ} (q : cornerBallFaces ι F δ × Ico (0 : ℝ) 1) :
    (cornerBallFacesCollar ι F δ q : (ι → ℝ) × F) =
      ((fun i ↦ (q.1.val : (ι → ℝ) × F).1 i + q.2 * (δ - maxCoord (q.1.val : (ι → ℝ) × F).1)),
        (q.1.val : (ι → ℝ) × F).2) := by
  rfl

/-- The face point of `(a, v)` under the diagonal collar is `(a - min a, v)`. -/
theorem coe_cornerBallFacesCollar_symm_apply_fst {δ : ℝ} (s : cornerBall ι F δ) :
    (((cornerBallFacesCollar ι F δ).symm s).1 : (ι → ℝ) × F) =
      ((fun i ↦ (s : (ι → ℝ) × F).1 i - minCoord (s : (ι → ℝ) × F).1), (s : (ι → ℝ) × F).2) := by
  rfl

/-- The depth of `(a, v)` under the diagonal collar is `min a / (δ - max a + min a)`. -/
theorem coe_cornerBallFacesCollar_symm_apply_snd {δ : ℝ} (s : cornerBall ι F δ) :
    (((cornerBallFacesCollar ι F δ).symm s).2 : ℝ) =
      minCoord (s : (ι → ℝ) × F).1 /
        (δ - maxCoord (s : (ι → ℝ) × F).1 + minCoord (s : (ι → ℝ) × F).1) := by
  rfl

omit [Fintype ι] [Nonempty ι] in
/-- **A local collar from a corner-ball chart.** Let `χ` be a homeomorphism from an open set `O` of
`L` onto the corner ball `[0, δ)^ι × B(0, δ)` that carries the points of `B` in `O` onto its faces,
the points with some vanishing coordinate in `ι`. Then the points of `B` in `O` have a collar in
`L` whose points of positive depth lie outside `B`. The proof pulls back the diagonal collar
`TauCeti.cornerBallFacesCollar` along `χ`. -/
theorem exists_isCollar_of_homeomorph_cornerBall [Finite ι] {B O : Set L} (hO : IsOpen O) {δ : ℝ}
    (χ : O ≃ₜ cornerBall ι F δ) (hB : ∀ ρ : O, (ρ : L) ∈ B ↔ ∃ i, (χ ρ : (ι → ℝ) × F).1 i = 0) :
    ∃ col : (Subtype.val ⁻¹' O : Set B) × Ico (0 : ℝ) 1 → L,
      IsCollar ((Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hι | hι
  · -- Without depth coordinates the corner ball has no faces, so `B` misses `O`.
    have : IsEmpty (Subtype.val ⁻¹' O : Set B) :=
      ⟨fun u ↦ isEmptyElim ((hB ⟨u, u.property⟩).1 u.val.property).choose⟩
    obtain ⟨col, hcol⟩ := isCollared_iff.1
      (isCollared_of_isEmpty ((Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)))
    exact ⟨col, hcol, fun q ↦ isEmptyElim q.1⟩
  exact exists_isCollar_of_homeomorph hO χ hB ⟨(cornerBallFacesCollar ι F δ).isOpenEmbedding,
    fun a ↦ Subtype.ext ((coe_cornerBallFacesCollar_apply (a, _)).trans (by simp))⟩

omit [Fintype ι] [Nonempty ι] in
/-- **A corner-ball chart from a map injective on a compact neighbourhood.** Let
`Ξ : L → (ι → ℝ) × F` be continuous and injective on a compact neighbourhood `N` of `w`, with
nonnegative coordinates in `ι` on `N` and `Ξ w = 0`. If the points `s` near `0` with positive
coordinates in `ι` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0`, then `Ξ`
maps an open neighbourhood of `w` inside `N` homeomorphically onto a corner ball
`[0, δ)^ι × B(0, δ)`. -/
theorem exists_homeomorph_cornerBall_of_injOn [Finite ι] {Ξ : L → (ι → ℝ) × F} {w : L} {N : Set L}
    (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hnonneg : ∀ ρ ∈ N, ∀ i, 0 ≤ (Ξ ρ).1 i) (hw0 : Ξ w = 0) {Λ : (ι → ℝ) × F → L}
    (hΛ : Tendsto Λ (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ cornerBall ι F δ),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧ ∀ ρ, (χ ρ : (ι → ℝ) × F) = Ξ ρ := by
  cases nonempty_fintype ι
  -- The closed orthant is the closure of the open one.
  have hS : {s : (ι → ℝ) × F | ∀ i, 0 ≤ s.1 i} ⊆ closure {s | ∀ i, 0 < s.1 i} := by
    have h : {s : (ι → ℝ) × F | ∀ i, 0 < s.1 i} = (Set.univ.pi fun _ ↦ Ioi 0) ×ˢ univ := by
      ext s
      simp
    rw [h, closure_prod_eq, closure_pi_set, closure_univ]
    exact fun s hs ↦ ⟨fun i _ ↦ by simpa using hs i, mem_univ _⟩
  rw [← hw0] at hΛ hΞΛ
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ :=
    exists_homeomorph_inter_ball_of_injOn hS hNw hNc hcont hinj hnonneg hΛ hΞΛ
  have hset : {s : (ι → ℝ) × F | ∀ i, 0 ≤ s.1 i} ∩ ball (Ξ w) δ = cornerBall ι F δ := by
    rw [hw0, ← Prod.mk_zero_zero, ← ball_prod_same, cornerBall_def,
      ← setOf_forall_nonneg_inter_ball_zero_eq_pi_univ_Ico hδ]
    ext s
    simp only [mem_inter_iff, mem_prod]
    tauto
  refine ⟨O, δ, χ.trans (Homeomorph.setCongr hset), hO, hwO, hON, hδ, fun ρ ↦ ?_⟩
  rw [Homeomorph.trans_apply, Homeomorph.setCongr_apply]
  exact hχ ρ

end TauCeti
