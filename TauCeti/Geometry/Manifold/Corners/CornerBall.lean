/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.Corner
public import TauCeti.Topology.Compactness.InjOnChart
public import TauCeti.Topology.Instances.Real.NonnegBall

/-!
# Corner-ball charts and local collars at corners

Let `F` be a pseudometric space with a point `0` (a metric space for the chart theorem) and `ι`
a finite type. The *corner ball* of radius `δ` is
`[0, δ)^ι × B(0, δ) ⊆ (ι → ℝ) × F` (`TauCeti.cornerBall`), and its points with some vanishing
coordinate in `ι` form its *faces* (`TauCeti.cornerFaces`). It is the local model of a space
with corners of codimension `|ι|` along a stratum modelled on `F`, such as a compactified space of
trajectories at a trajectory broken `|ι|` times, where the coordinates in `ι` are the gluing
parameters at the breaks. For `ι` a singleton it is the half-ball of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall`. This file proves two facts about spaces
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

/-- **A corner-ball chart with reindexed depth coordinates.** The criterion
`TauCeti.exists_homeomorph_cornerBall_of_injOn` for a map `Ξ : L → (κ → ℝ) × F` whose depth
coordinates are indexed by `κ`, transported along an equivalence `e : κ ≃ ι`: the chart takes values
in the corner ball indexed by `ι`, and its coordinate at `i` is the coordinate of `Ξ` at
`e.symm i`. -/
theorem exists_homeomorph_cornerBall_of_injOn_of_equiv {κ : Type*} [Finite ι] (e : κ ≃ ι)
    {Ξ : L → (κ → ℝ) × F} {w : L} {N : Set L}
    (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hnonneg : ∀ ρ ∈ N, ∀ j, 0 ≤ (Ξ ρ).1 j) {Λ : (κ → ℝ) × F → L}
    (hΛ : Tendsto Λ (𝓝[{s | ∀ j, 0 < s.1 j}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | ∀ j, 0 < s.1 j}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ cornerBall ι F δ),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧
        ∀ ρ, (χ ρ : (ι → ℝ) × F) = ((Ξ ρ).1 ∘ e.symm, (Ξ ρ).2) := by
  -- Reindex the depth coordinates by `e`.
  let σ : (κ → ℝ) × F ≃ₜ (ι → ℝ) × F :=
    (Homeomorph.piCongrLeft (Y := fun _ ↦ ℝ) e).prodCongr (Homeomorph.refl _)
  have hσ (s : (κ → ℝ) × F) : σ s = (s.1 ∘ e.symm, s.2) := by
    refine Prod.ext (funext fun i ↦ ?_) rfl
    obtain ⟨j, rfl⟩ := e.surjective i
    simp only [comp_apply, e.symm_apply_apply]
    exact Homeomorph.piCongrLeft_apply_apply (Y := fun _ ↦ ℝ) e s.1 j
  have hσ0 : Tendsto σ.symm (𝓝[{s | ∀ i, 0 < s.1 i}] 0) (𝓝[{s | ∀ j, 0 < s.1 j}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨(σ.symm.continuous.tendsto' 0 0 ?_).mono_left
      nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs j ↦ ?_⟩
    · rw [σ.symm_apply_eq, hσ]
      ext <;> simp
    · have := congrArg (fun s ↦ s.1 (e j)) (hσ (σ.symm s))
      simp only [σ.apply_symm_apply, comp_apply, e.symm_apply_apply] at this
      exact this ▸ hs (e j)
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ := exists_homeomorph_cornerBall_of_injOn hNw hNc
    (σ.continuous.comp_continuousOn hcont) (σ.injective.comp_injOn hinj)
    (fun ρ hρ i ↦ by simpa only [comp_apply, hσ] using hnonneg ρ hρ (e.symm i)) (hΛ.comp hσ0)
    ((hσ0.eventually hΞΛ).mono fun s hs ↦ (congrArg σ hs).trans (σ.apply_symm_apply s))
  exact ⟨O, δ, χ, hO, hwO, hON, hδ, fun ρ ↦ (hχ ρ).trans (hσ _)⟩

end TauCeti
