/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Corner
public import TauCeti.Geometry.Manifold.Corners.Boundary
public import TauCeti.Topology.Compactness.InjOnChart
public import TauCeti.Topology.Instances.Real.NonnegBall

/-!
# Corner-ball charts, local collars and boundary charts at corners

Let `F` be a pseudometric space with a point `0` (a metric space for the chart theorem) and `ι`
a finite type. The *corner ball* of radius `δ` is
`[0, δ)^ι × B(0, δ) ⊆ (ι → ℝ) × F` (`TauCeti.cornerBall`), and its points with some vanishing
coordinate in `ι` form its *faces* (`TauCeti.cornerFaces`). It is the local model of a space
with corners of codimension `|ι|` along a stratum modelled on `F`, such as a compactified space of
trajectories at a trajectory broken `|ι|` times, where the coordinates in `ι` are the gluing
parameters at the breaks. For `ι` a singleton it is the half-ball of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall`. This file proves three facts about spaces
locally modelled on a corner ball.

* **Charts from compactness.** Let `Ξ : L → (ι → ℝ) × F` be a map that is continuous and
  injective on a compact neighbourhood of `w`, with nonnegative coordinates in `ι` there. If the
  points near `0` with positive coordinates in `ι` are hit, `Ξ (Λ s) = s`, by points `Λ s` that
  converge to `w` as `s` tends to `0` (so that `Ξ w = 0`), then `Ξ` restricts to a homeomorphism
  from an open neighbourhood of `w` onto a corner ball
  (`TauCeti.exists_homeomorph_cornerBall_of_injOn`). This is the case of the closed orthant, the
  closure of the open one, of `TauCeti.exists_homeomorph_inter_ball_of_injOn`.
* **Collars from charts.** The points of the corner ball with some vanishing coordinate in `ι`
  are collared in it by the diagonal collar `TauCeti.cornerFacesCollar` of the faces of the corner
  `[0, δ)^ι × B(0, δ)`. So if a subset `B` of a space corresponds, under a homeomorphism `χ` from
  an open set `O` onto the corner ball, to these faces, then the points of `B` in `O` have a
  collar, in the sense of `TauCeti.IsCollar`, whose points of positive depth lie outside `B`
  (`IsOpen.exists_isCollar_of_homeomorph_cornerBall`). This is the local collar of M. Brown's
  collaring theorem (`TauCeti.IsLocallyCollared`) at a corner.
* **Boundary charts from charts.** For `ι` with `m + 1` elements, the faces of `[0, δ)^ι × T`, with
  `T` open in `N`, embed as an open subset of `ℝ^m × N`
  (`TauCeti.exists_isOpenEmbedding_cornerFaces`): the projection of `[0, ∞)^ι` along its diagonal
  maps its boundary homeomorphically onto `ℝ^m` (`TauCeti.euclideanQuadrantBoundaryProj`). So, for
  `B` as above and `F` a finite-dimensional normed space, `B` is near its points in `O` a manifold
  of dimension `|ι| + dim F - 1`
  (`IsOpen.exists_openPartialHomeomorph_of_homeomorph_cornerBall`).

Together they produce local collars and charts of a boundary at its corners from an injective
reading of a compact neighbourhood by depth coordinates and a transverse coordinate.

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

section PseudoMetric

variable {L ι F : Type*} [TopologicalSpace L] [PseudoMetricSpace F] [Zero F]

variable (ι F) in
/-- The *corner ball* `[0, δ)^ι × B(0, δ)` in `(ι → ℝ) × F`. -/
def cornerBall (δ : ℝ) : Set ((ι → ℝ) × F) :=
  (Set.univ.pi fun _ ↦ Ico 0 δ) ×ˢ ball 0 δ

theorem cornerBall_def (δ : ℝ) :
    cornerBall ι F δ = (Set.univ.pi fun _ ↦ Ico 0 δ) ×ˢ ball 0 δ :=
  (rfl)

@[simp]
theorem mem_cornerBall {δ : ℝ} {s : (ι → ℝ) × F} :
    s ∈ cornerBall ι F δ ↔ (∀ i, 0 ≤ s.1 i ∧ s.1 i < δ) ∧ dist s.2 0 < δ := by
  simp [cornerBall_def]

/-- **A local collar from a corner-ball chart.** Let `χ` be a homeomorphism from an open set `O` of
`L` onto the corner ball `[0, δ)^ι × B(0, δ)` that carries the points of `B` in `O` onto its faces,
the points with some vanishing coordinate in `ι`. Then the points of `B` in `O` have a collar in
`L` whose points of positive depth lie outside `B`. -/
theorem _root_.IsOpen.exists_isCollar_of_homeomorph_cornerBall [Finite ι] {B O : Set L}
    (hO : IsOpen O) {δ : ℝ}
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
  exact hO.exists_isCollar_of_homeomorph χ (fun ρ ↦ (hB ρ).trans mem_cornerFaces.symm)
    (isCollar_cornerFacesCollar ι δ (ball (0 : F) δ))

end PseudoMetric

section Faces

variable {ι N : Type*} [TopologicalSpace N] {m : ℕ}

/-- The faces of the unbounded corner `[0, ∞)^ι × N`, for `ι` with `m + 1` elements, are
homeomorphic to `ℝ^m × N`, through the boundary coordinates of the quadrant. -/
private noncomputable def orthantFacesHomeomorph (e : ι ≃ Fin (m + 1)) :
    {s : (ι → ℝ) × N // (∀ i, 0 ≤ s.1 i) ∧ ∃ i, s.1 i = 0} ≃ₜ EuclideanSpace ℝ (Fin m) × N where
  toFun s := (euclideanQuadrantBoundaryProj m (WithLp.toLp 2 fun j ↦ s.val.1 (e.symm j)), s.val.2)
  invFun y := ⟨(fun i ↦ (euclideanQuadrantBoundaryParam m y.1).val (e i), y.2),
    fun i ↦ (euclideanQuadrantBoundaryParam m y.1).property (e i),
    let ⟨j, hj⟩ := exists_euclideanQuadrantBoundaryParam_eq_zero y.1
    ⟨e.symm j, by simpa only [e.apply_symm_apply] using hj⟩⟩
  left_inv := by
    rintro ⟨⟨a, v⟩, ha, i, hi⟩
    have h := euclideanQuadrantBoundaryParam_euclideanQuadrantBoundaryProj
      (z := ⟨WithLp.toLp 2 fun j ↦ a (e.symm j), fun j ↦ ha (e.symm j)⟩)
      ⟨e i, by simpa only [e.symm_apply_apply] using hi⟩
    refine Subtype.ext (Prod.ext (funext fun i ↦ ?_) rfl)
    simpa only [e.symm_apply_apply] using congrArg (fun z ↦ z.val (e i)) h
  right_inv y := by
    refine Prod.ext ?_ rfl
    simp only [e.apply_symm_apply]
    exact euclideanQuadrantBoundaryProj_euclideanQuadrantBoundaryParam y.1
  continuous_toFun := by fun_prop
  continuous_invFun := by
    have := continuous_euclideanQuadrantBoundaryParam (m := m)
    fun_prop

/-- **The faces of a corner are an open subset of a product.** Let `ι` have `m + 1` elements and
let `T` be an open subset of a space `N`. The faces of the corner `[0, δ)^ι × T`, its points with
some vanishing coordinate in `ι`, embed as an open subset of `ℝ^m × N`: projecting `[0, ∞)^ι` along
its diagonal straightens its boundary. -/
theorem exists_isOpenEmbedding_cornerFaces (hm : Nat.card ι = m + 1) (δ : ℝ) {T : Set N}
    (hT : IsOpen T) :
    ∃ g : cornerFaces ι δ T → EuclideanSpace ℝ (Fin m) × N, IsOpenEmbedding g := by
  have : Finite ι := Nat.finite_of_card_ne_zero (by omega)
  let j (s : cornerFaces ι δ T) :
      {s : (ι → ℝ) × N // (∀ i, 0 ≤ s.1 i) ∧ ∃ i, s.1 i = 0} :=
    ⟨s.val.val, fun i ↦ (s.val.property.1 i (mem_univ i)).1, mem_cornerFaces.1 s.property⟩
  have hj : IsOpenEmbedding j := by
    have hval : IsEmbedding fun s : cornerFaces ι δ T ↦ s.val.val :=
      .comp (g := Subtype.val) (f := Subtype.val) .subtypeVal .subtypeVal
    refine ⟨.of_comp (g := Subtype.val) (by fun_prop) continuous_subtypeVal hval, ?_⟩
    have hrange : range j = Subtype.val ⁻¹' ((univ.pi fun _ ↦ Iio δ) ×ˢ T) := by
      ext s
      refine ⟨?_, fun hs ↦ ⟨⟨⟨s.val, fun i _ ↦ ⟨s.property.1 i, hs.1 i (mem_univ i)⟩, hs.2⟩,
        mem_cornerFaces.2 s.property.2⟩, rfl⟩⟩
      rintro ⟨s, rfl⟩
      exact ⟨fun i _ ↦ (s.val.property.1 i (mem_univ i)).2, s.val.property.2⟩
    rw [hrange]
    exact ((isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Iio).prod hT).preimage continuous_subtypeVal
  exact ⟨_, (orthantFacesHomeomorph (Finite.equivFinOfCardEq hm)).isOpenEmbedding.comp hj⟩

/-- **A chart of the boundary from a corner-ball chart.** Let `χ` be a homeomorphism from an open
set `O` of `L` onto the corner ball `[0, δ)^ι × B(0, δ)` in `(ι → ℝ) × F` that carries the points of
`B` in `O` onto its faces, the points with some vanishing coordinate in `ι`. If
`|ι| + dim F = d + 1`, then every point of `B` in `O` lies in the source of an open partial
homeomorphism from `B` to `ℝ^d`. So the boundary of a space with corners is a topological manifold,
also at the corners. -/
theorem _root_.IsOpen.exists_openPartialHomeomorph_of_homeomorph_cornerBall {L F : Type*}
    [TopologicalSpace L] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Finite ι]
    {B O : Set L} (hO : IsOpen O) {δ : ℝ} (χ : O ≃ₜ cornerBall ι F δ)
    (hB : ∀ ρ : O, (ρ : L) ∈ B ↔ ∃ i, (χ ρ : (ι → ℝ) × F).1 i = 0) {d : ℕ}
    (hd : Nat.card ι + Module.finrank ℝ F = d + 1) {b : B} (hb : (b : L) ∈ O) :
    ∃ e : OpenPartialHomeomorph B (EuclideanSpace ℝ (Fin d)), b ∈ e.source := by
  have : Nonempty ι := let ⟨i, _⟩ := (hB ⟨b, hb⟩).1 b.property; ⟨i⟩
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_one.2 (Nat.card_pos (α := ι))
  obtain ⟨g, hg⟩ := exists_isOpenEmbedding_cornerFaces hm δ (isOpen_ball (x := (0 : F)) (ε := δ))
  -- The points of `B` in `O` are the faces of the corner ball.
  let φ : (Subtype.val ⁻¹' O : Set B) ≃ₜ cornerFaces ι δ (ball (0 : F) δ) :=
    Homeomorph.trans
      { toFun u := (⟨⟨u.val, u.property⟩, u.val.property⟩ : {ρ : O // (ρ : L) ∈ B})
        invFun ρ := ⟨⟨ρ.val, ρ.property⟩, ρ.val.property⟩
        left_inv _ := rfl
        right_inv _ := rfl }
      (χ.subtype fun ρ ↦ (hB ρ).trans mem_cornerFaces.symm)
  let l : (EuclideanSpace ℝ (Fin m) × F) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    .ofFinrankEq (by simp only [Module.finrank_prod, finrank_euclideanSpace_fin]; omega)
  have : Nonempty (Subtype.val ⁻¹' O : Set B) := ⟨⟨b, hb⟩⟩
  exact ⟨((l.toHomeomorph.isOpenEmbedding.comp hg).comp φ.isOpenEmbedding
      |>.toOpenPartialHomeomorph _).liftOpenEmbedding
        (hO.preimage continuous_subtypeVal).isOpenEmbedding_subtypeVal, ⟨b, hb⟩, mem_univ _, rfl⟩

end Faces

variable {L ι F : Type*} [TopologicalSpace L] [MetricSpace F] [Zero F]

/-- **A corner-ball chart from a map injective on a compact neighbourhood.** Let
`Ξ : L → (ι → ℝ) × F` be continuous and injective on a compact neighbourhood `N` of `w`, with
nonnegative coordinates in `ι` on `N`. If the points `s` near `0` with positive coordinates in `ι`
are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0` (so that `Ξ w = 0`), then `Ξ`
maps an open neighbourhood of `w` inside `N` homeomorphically onto a corner ball
`[0, δ)^ι × B(0, δ)`. -/
theorem exists_homeomorph_cornerBall_of_injOn [Finite ι] {Ξ : L → (ι → ℝ) × F} {w : L} {N : Set L}
    (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hnonneg : ∀ ρ ∈ N, ∀ i, 0 ≤ (Ξ ρ).1 i) {Λ : (ι → ℝ) × F → L}
    (hΛ : Tendsto Λ (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | ∀ i, 0 < s.1 i}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ cornerBall ι F δ),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧ ∀ ρ, (χ ρ : (ι → ℝ) × F) = Ξ ρ := by
  cases nonempty_fintype ι
  exact exists_homeomorph_of_injOn_of_inter_ball_eq setOf_forall_nonneg_fst_subset_closure
    (fun δ _ ↦ (setOf_forall_nonneg_fst_inter_ball_zero_eq_pi_prod_ball δ).trans
      (cornerBall_def δ).symm)
    hNw hNc hcont hinj hnonneg (setOf_forall_nonneg_fst_subset_closure fun _ ↦ le_rfl) hΛ hΞΛ

end TauCeti
