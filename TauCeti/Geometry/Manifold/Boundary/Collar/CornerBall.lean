/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Global
public import TauCeti.Geometry.Manifold.Boundary.Collar.InjOnChart
public import TauCeti.Topology.Instances.Real.NonnegBall
import Mathlib.Topology.Order.Lattice

/-!
# Corner-ball charts and local collars at corners

Let `F` be a normed group and `ι` a nonempty finite type. The *corner ball* of radius `δ` is
`[0, δ)^ι × B(0, δ) ⊆ (ι → ℝ) × F` (`TauCeti.cornerBall`), and its points with some vanishing
coordinate in `ι` form its *faces*. It is the local model of a space with corners of codimension
`|ι|` along a stratum modelled on `F`, such as a compactified space of trajectories at a trajectory
broken `|ι|` times, where the coordinates in `ι` are the gluing parameters at the breaks. For `ι`
a singleton it is the half-ball of `TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall`. This file
proves the two facts of that file for the corner ball.

* **Charts from compactness.** Let `L` be a locally compact space and `Ξ : L → (ι → ℝ) × F` a
  map that is continuous and injective on an open neighbourhood of `w`, with nonnegative
  coordinates in `ι` there and `Ξ w = 0`. If the points near `0` with positive coordinates in `ι`
  are hit, `Ξ (Λ s) = s`, by points `Λ s` that converge to `w` as `s` tends to `0`, then `Ξ`
  restricts to a homeomorphism from an open neighbourhood of `w` onto a corner ball
  (`TauCeti.exists_homeomorph_cornerBall_of_injOn`). This is the case of the nonnegative orthant,
  the positive orthant and the diagonal vector `e = 1` of
  `TauCeti.exists_homeomorph_inter_ball_prod_ball_of_injOn`.
* **Collars from charts.** The union of the faces of the corner ball is collared in it: a face
  point `(a, v)`, with `min a = 0`, is pushed into the corner ball along the diagonal,
  `(a + τ, v)` with `τ = t (δ - max a)` at depth `t ∈ [0, 1)`; conversely a point `(a', v)` has
  depth `m / (δ - max a' + m)` over the face point `(a' - m, v)`, where `m = min a'`. This is the
  bounded form of the diagonal collar of the quadrant
  (`TauCeti.euclideanQuadrantBoundaryProdHomeomorph`). So if a subset `B` of a space corresponds,
  under a homeomorphism `χ` from an open set `O` onto the corner ball, to the union of its faces,
  then the points of `B` in `O` have a collar, in the sense of `TauCeti.IsCollar`, whose points of
  positive depth lie outside `B` (`TauCeti.exists_isCollar_of_homeomorph_cornerBall`). This is the
  local collar of M. Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at a corner.

Together they produce local collars of a boundary at its corners from an injective reading of a
locally compact space by depth coordinates and a transverse coordinate.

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

open Function Set Topology Filter Metric Finset

namespace TauCeti

variable {L ι F : Type*} [TopologicalSpace L] [NormedAddCommGroup F]

variable (ι F) in
/-- The *corner ball* `[0, δ)^ι × B(0, δ)` in `(ι → ℝ) × F`. -/
def cornerBall (δ : ℝ) : Set ((ι → ℝ) × F) :=
  (Set.univ.pi fun _ ↦ Ico 0 δ) ×ˢ ball 0 δ

theorem cornerBall_eq (δ : ℝ) :
    cornerBall ι F δ = (Set.univ.pi fun _ ↦ Ico 0 δ) ×ˢ ball 0 δ :=
  (rfl)

@[simp]
theorem mem_cornerBall {δ : ℝ} {s : (ι → ℝ) × F} :
    s ∈ cornerBall ι F δ ↔ (∀ i, 0 ≤ s.1 i ∧ s.1 i < δ) ∧ ‖s.2‖ < δ := by
  simp [cornerBall_eq]

variable [Fintype ι] [Nonempty ι]

/-- The largest coordinate. -/
private noncomputable def cmax (a : ι → ℝ) : ℝ := univ.sup' univ_nonempty a

/-- The smallest coordinate. -/
private noncomputable def cmin (a : ι → ℝ) : ℝ := univ.inf' univ_nonempty a

private theorem le_cmax (a : ι → ℝ) (i : ι) : a i ≤ cmax a := le_sup' a (mem_univ i)

private theorem cmin_le (a : ι → ℝ) (i : ι) : cmin a ≤ a i := inf'_le a (mem_univ i)

private theorem cmax_add (a : ι → ℝ) (c : ℝ) : cmax (fun i ↦ a i + c) = cmax a + c :=
  (map_finset_sup' (OrderIso.addRight c) univ_nonempty a).symm

private theorem cmin_add (a : ι → ℝ) (c : ℝ) : cmin (fun i ↦ a i + c) = cmin a + c :=
  (map_finset_inf' (OrderIso.addRight c) univ_nonempty a).symm

private theorem cmax_sub (a : ι → ℝ) (c : ℝ) : cmax (fun i ↦ a i - c) = cmax a - c := by
  simpa [sub_eq_add_neg] using cmax_add a (-c)

private theorem continuous_cmax : Continuous (cmax : (ι → ℝ) → ℝ) :=
  Continuous.finset_sup'_apply univ_nonempty fun i _ ↦ continuous_apply i

private theorem continuous_cmin : Continuous (cmin : (ι → ℝ) → ℝ) :=
  Continuous.finset_inf'_apply univ_nonempty fun i _ ↦ continuous_apply i

/-- The coordinates in `ι` of a point of the corner ball stay below `δ`. -/
private theorem cmax_lt {δ : ℝ} (s : cornerBall ι F δ) : cmax (s : (ι → ℝ) × F).1 < δ :=
  (sup'_lt_iff _).2 fun i _ ↦ ((mem_cornerBall.1 s.property).1 i).2

/-- The coordinates in `ι` of a point of the corner ball are nonnegative. -/
private theorem cmin_nonneg {δ : ℝ} (s : cornerBall ι F δ) : 0 ≤ cmin (s : (ι → ℝ) × F).1 :=
  le_inf' _ _ fun i _ ↦ ((mem_cornerBall.1 s.property).1 i).1

/-- The denominator `δ - max a + min a` of the depth of a point `(a, v)` of the corner ball is
positive. -/
private theorem depth_denom_pos {δ : ℝ} (s : cornerBall ι F δ) :
    0 < δ - cmax (s : (ι → ℝ) × F).1 + cmin (s : (ι → ℝ) × F).1 := by
  linarith [cmax_lt s, cmin_nonneg s]

variable (ι F) in
/-- The faces of the corner ball: its points with some vanishing coordinate in `ι`. -/
private def cornerBallFaces (δ : ℝ) : Set (cornerBall ι F δ) :=
  {s | ∃ i, (s : (ι → ℝ) × F).1 i = 0}

/-- On the faces of the corner ball the smallest coordinate in `ι` vanishes. -/
private theorem cmin_eq_zero {δ : ℝ} {s : cornerBall ι F δ} (hs : s ∈ cornerBallFaces ι F δ) :
    cmin (s : (ι → ℝ) × F).1 = 0 := by
  obtain ⟨i, hi⟩ := hs
  exact le_antisymm (hi ▸ cmin_le _ i) (cmin_nonneg s)

/-- The push of a face point `(a, v)` to depth `t`: `(a + t (δ - max a), v)`. -/
private theorem push_mem {δ : ℝ} (s : cornerBall ι F δ) (t : Ico (0 : ℝ) 1) :
    ((fun i ↦ (s : (ι → ℝ) × F).1 i + t * (δ - cmax (s : (ι → ℝ) × F).1)),
      (s : (ι → ℝ) × F).2) ∈ cornerBall ι F δ := by
  have hg : 0 < δ - cmax (s : (ι → ℝ) × F).1 := sub_pos.2 (cmax_lt s)
  have hτ := mul_lt_of_lt_one_left hg t.property.2
  refine mem_cornerBall.2 ⟨fun i ↦ ⟨add_nonneg ((mem_cornerBall.1 s.property).1 i).1
    (mul_nonneg t.property.1 hg.le), ?_⟩, (mem_cornerBall.1 s.property).2⟩
  linarith [le_cmax (s : (ι → ℝ) × F).1 i]

/-- The face point `(a - min a, v)` below a point `(a, v)` of the corner ball. -/
private theorem drop_mem {δ : ℝ} (s : cornerBall ι F δ) :
    ((fun i ↦ (s : (ι → ℝ) × F).1 i - cmin (s : (ι → ℝ) × F).1), (s : (ι → ℝ) × F).2) ∈
      cornerBall ι F δ :=
  mem_cornerBall.2 ⟨fun i ↦ ⟨sub_nonneg.2 (cmin_le _ i), by
    linarith [((mem_cornerBall.1 s.property).1 i).2, cmin_nonneg s]⟩,
    (mem_cornerBall.1 s.property).2⟩

variable (ι F) in
/-- **The diagonal collar of the faces of the corner ball.** A face point `(a, v)` at depth
`t ∈ [0, 1)` goes to `(a + τ, v)` with `τ = t (δ - max a)`; a point `(a', v)` comes from the face
point `(a' - m, v)` at depth `m / (δ - max a' + m)`, where `m = min a'`. -/
private noncomputable def cornerBallFacesCollar (δ : ℝ) :
    cornerBallFaces ι F δ × Ico (0 : ℝ) 1 ≃ₜ cornerBall ι F δ where
  toFun q := ⟨_, push_mem q.1.val q.2⟩
  invFun s :=
    (⟨⟨_, drop_mem s⟩, by
        obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' univ_nonempty (s : (ι → ℝ) × F).1
        exact ⟨i, by simp only [cmin, hi, sub_self]⟩⟩,
      ⟨cmin (s : (ι → ℝ) × F).1 / (δ - cmax (s : (ι → ℝ) × F).1 + cmin (s : (ι → ℝ) × F).1),
        div_nonneg (cmin_nonneg s) (depth_denom_pos s).le,
        (div_lt_one (depth_denom_pos s)).2
          (lt_add_of_pos_left _ (sub_pos.2 (cmax_lt s)))⟩)
  left_inv q := by
    obtain ⟨⟨⟨⟨a, v⟩, hs⟩, ha⟩, t⟩ := q
    have h0 : cmin a = 0 := cmin_eq_zero ha
    have hg : δ - cmax a ≠ 0 := (sub_pos.2 (cmax_lt ⟨(a, v), hs⟩)).ne'
    -- Pushing every coordinate by `τ` adds `τ` to the smallest and to the largest one.
    refine Prod.ext (Subtype.ext (Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl))) (Subtype.ext ?_)
    · simp only [cmin_add, h0, zero_add, add_sub_cancel_right]
    · simp only [cmin_add, cmax_add, h0, zero_add, sub_add_eq_sub_sub, sub_add_cancel]
      exact mul_div_cancel_right₀ _ hg
  right_inv s := by
    obtain ⟨⟨a, v⟩, hs⟩ := s
    have hd := depth_denom_pos ⟨(a, v), hs⟩
    -- The face point has largest coordinate `max a - min a`, so the push recovers `min a`.
    have hτ : cmin a / (δ - cmax a + cmin a) * (δ - cmax fun i ↦ a i - cmin a) = cmin a := by
      rw [cmax_sub]
      field_simp
      ring
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl)
    simp only [hτ, sub_add_cancel]
  continuous_toFun := by
    have h : Continuous fun q : cornerBallFaces ι F δ × Ico (0 : ℝ) 1 ↦
        (q.1.val : (ι → ℝ) × F) :=
      continuous_subtypeVal.comp (continuous_subtypeVal.comp continuous_fst)
    have hτ : Continuous fun q : cornerBallFaces ι F δ × Ico (0 : ℝ) 1 ↦
        (q.2 : ℝ) * (δ - cmax (q.1.val : (ι → ℝ) × F).1) :=
      (continuous_subtypeVal.comp continuous_snd).mul
        (continuous_const.sub (continuous_cmax.comp (continuous_fst.comp h)))
    exact ((continuous_pi fun i ↦ ((continuous_apply i).comp (continuous_fst.comp h)).add hτ)
      |>.prodMk (continuous_snd.comp h)).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun s : cornerBall ι F δ ↦ (s : (ι → ℝ) × F).1 :=
      continuous_fst.comp continuous_subtypeVal
    have hm := continuous_cmin.comp h
    refine Continuous.prodMk ((((continuous_pi fun i ↦ ((continuous_apply i).comp h).sub hm)
      |>.prodMk (continuous_snd.comp continuous_subtypeVal)).subtype_mk _).subtype_mk _) ?_
    exact (hm.div ((continuous_const.sub (continuous_cmax.comp h)).add hm)
      fun s ↦ (depth_denom_pos s).ne').subtype_mk _

/-- The diagonal collar is the push `(a, v) ↦ (a + t (δ - max a), v)`. -/
private theorem coe_cornerBallFacesCollar_apply {δ : ℝ}
    (q : cornerBallFaces ι F δ × Ico (0 : ℝ) 1) :
    (cornerBallFacesCollar ι F δ q : (ι → ℝ) × F) =
      ((fun i ↦ (q.1.val : (ι → ℝ) × F).1 i + q.2 * (δ - cmax (q.1.val : (ι → ℝ) × F).1)),
        (q.1.val : (ι → ℝ) × F).2) :=
  rfl

omit [Fintype ι] [Nonempty ι] in
/-- **A local collar from a corner-ball chart.** Let `χ` be a homeomorphism from an open set `O` of
`L` onto the corner ball `[0, δ)^ι × B(0, δ)` that carries the points of `B` in `O` onto its faces,
the points with some vanishing coordinate in `ι`. Then the points of `B` in `O` have a collar in
`L`, pushing the faces into the corner ball along the diagonal of the coordinates in `ι`, whose
points of positive depth lie outside `B`. -/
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

variable [LocallyCompactSpace L]

omit [Fintype ι] [Nonempty ι] in
/-- **A corner-ball chart from a locally injective map of a locally compact space.** Let `L` be
locally compact and `Ξ : L → (ι → ℝ) × F` continuous and injective on an open neighbourhood `O₁`
of `w`, with nonnegative coordinates in `ι` on `O₁` and `Ξ w = 0`. If the points `s` near `0` with
positive coordinates in `ι` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to
`0`, then `Ξ` maps an open neighbourhood of `w` inside `O₁` homeomorphically onto a corner ball
`[0, δ)^ι × B(0, δ)`. -/
theorem exists_homeomorph_cornerBall_of_injOn [Finite ι] {Ξ : L → (ι → ℝ) × F} {w : L} {O₁ : Set L}
    (hO₁ : IsOpen O₁) (hw : w ∈ O₁) (hcont : ContinuousOn Ξ O₁) (hinj : InjOn Ξ O₁)
    (hnonneg : ∀ ρ ∈ O₁, ∀ i, 0 ≤ (Ξ ρ).1 i) (hw0 : Ξ w = 0) {Λ : (ι → ℝ) × F → L}
    (hΛ : Tendsto Λ (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ cornerBall ι F δ),
      IsOpen O ∧ w ∈ O ∧ O ⊆ O₁ ∧ 0 < δ ∧ ∀ ρ, (χ ρ : (ι → ℝ) × F) = Ξ ρ := by
  cases nonempty_fintype ι
  -- Pushing along the diagonal `1` makes every coordinate positive.
  have hC (a : ι → ℝ) (ha : a ∈ {a : ι → ℝ | ∀ i, 0 ≤ a i}) (t : ℝ) (ht : 0 < t) :
      a + t • (1 : ι → ℝ) ∈ {a : ι → ℝ | ∀ i, 0 < a i} :=
    fun i ↦ by simpa using add_pos_of_nonneg_of_pos (ha i) ht
  obtain ⟨O, δ, χ, hO, hwO, hOO₁, hδ, hχ⟩ :=
    exists_homeomorph_inter_ball_prod_ball_of_injOn hC hO₁ hw hcont hinj hnonneg hw0 hΛ hΞΛ
  exact ⟨O, δ, χ.trans (Homeomorph.setCongr (by
    rw [setOf_forall_nonneg_inter_ball_zero_eq_pi hδ, cornerBall_eq])), hO, hwO, hOO₁, hδ, hχ⟩

end TauCeti
