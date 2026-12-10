/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.Collar.CornerBall

/-!
# Half-ball charts and local collars

Let `F` be a normed group. The *half-ball* of radius `δ` is `[0, δ) × B(0, δ) ⊆ ℝ × F`, and its
points of first coordinate `0` form its *face* `{0} × B(0, δ)`. It is the corner ball of
`TauCeti.Geometry.Manifold.Boundary.Collar.CornerBall` with a single depth coordinate, and this
file states the two facts proved there in this case, the one that once-broken trajectories use.

* **Charts from compactness.** Let `L` be a locally compact space, `w ∈ L` and `Ξ : L → ℝ × F`
  a map that is continuous and injective on an open neighbourhood of `w`, with nonnegative first
  coordinate there and `Ξ w = 0`. If the points of positive first coordinate near `0` are hit,
  `Ξ (Λ s) = s`, by points `Λ s` that converge to `w` as `s` tends to `0`, then `Ξ` restricts to a
  homeomorphism from an open neighbourhood of `w` onto a half-ball
  (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`). This is the case `C = [0, ∞)`,
  `C' = (0, ∞)` and `e = 1` of `TauCeti.exists_homeomorph_inter_ball_prod_ball_of_injOn`.
* **Collars from charts.** If a subset `B` of a space corresponds, under a homeomorphism from an
  open set onto a half-ball, to the face of the half-ball, then the points of `B` there have a
  collar, in the sense of `TauCeti.IsCollar`, whose points of positive depth lie outside `B`: push
  the face into the half-ball along the first coordinate
  (`TauCeti.exists_isCollar_of_homeomorph_Ico_prod_ball`, the case `ι = Unit` of
  `TauCeti.exists_isCollar_of_homeomorph_cornerBall`). This is the local collar of M. Brown's
  collaring theorem (`TauCeti.IsLocallyCollared`).

Together they produce local collars of a boundary from an injective reading of a locally compact
space by coordinates near a point of the boundary, which is how compactified spaces of trajectories
are shown to be collared along their once-broken trajectories.

## References

* M. Brown, *Locally flat imbeddings of topological manifolds*, Ann. of Math. 75 (1962), 331–341
  (local collars).
* J.-F. Barraud, O. Cornea, *Lagrangian intersections and the Serre spectral sequence*, Ann. of
  Math. 166 (2007), 657–722, Appendix A (the compactified spaces of trajectories as manifolds with
  boundary and corners).
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Theorem 5.2.1.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

variable {L F : Type*} [TopologicalSpace L] [NormedAddCommGroup F]

/-- **A local collar from a half-ball chart.** Let `χ` be a homeomorphism from an open set `O` of
`L` onto the half-ball `[0, δ) × B(0, δ)` that carries the points of `B` in `O` onto its face
`{0} × B(0, δ)`. Then the points of `B` in `O` have a collar in `L`, pushing the face into the
half-ball along the first coordinate, whose points of positive depth lie outside `B`. -/
theorem exists_isCollar_of_homeomorph_Ico_prod_ball {B O : Set L} (hO : IsOpen O) {δ : ℝ}
    (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)))
    (hB : ∀ ρ : O, (ρ : L) ∈ B ↔ (χ ρ : ℝ × F).1 = 0) :
    ∃ col : (Subtype.val ⁻¹' O : Set B) × Ico (0 : ℝ) 1 → L,
      IsCollar ((Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  -- The half-ball is the corner ball with a single depth coordinate.
  let e : (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)) ≃ₜ cornerBall Unit F δ :=
    ((Homeomorph.funUnique Unit ℝ).symm.prodCongr (.refl F)).subtype fun _ ↦ by simp
  exact exists_isCollar_of_homeomorph_cornerBall hO (χ.trans e) fun ρ ↦ by simp [hB, e]

variable [LocallyCompactSpace L]

/-- **A half-ball chart from a locally injective map of a locally compact space.** Let `L` be
locally compact and `Ξ : L → ℝ × F` continuous and injective on an open neighbourhood `O₁` of
`w`, with nonnegative first coordinate on `O₁` and `Ξ w = 0`. If the points `s` of positive first
coordinate near `0` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0`, then
`Ξ` maps an open neighbourhood of `w` inside `O₁` homeomorphically onto a half-ball
`[0, δ) × B(0, δ)`. -/
theorem exists_homeomorph_Ico_prod_ball_of_injOn {Ξ : L → ℝ × F} {w : L} {O₁ : Set L}
    (hO₁ : IsOpen O₁) (hw : w ∈ O₁) (hcont : ContinuousOn Ξ O₁) (hinj : InjOn Ξ O₁)
    (hnonneg : ∀ ρ ∈ O₁, 0 ≤ (Ξ ρ).1) (hw0 : Ξ w = 0) {Λ : ℝ × F → L}
    (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ O₁ ∧ 0 < δ ∧ ∀ ρ, (χ ρ : ℝ × F) = Ξ ρ := by
  have hC (s : ℝ) (hs : s ∈ Ici 0) (t : ℝ) (ht : 0 < t) : s + t • (1 : ℝ) ∈ Ioi 0 := by
    simpa using add_pos_of_nonneg_of_pos (mem_Ici.1 hs) ht
  obtain ⟨O, δ, χ, hO, hwO, hOO₁, hδ, hχ⟩ :=
    exists_homeomorph_inter_ball_prod_ball_of_injOn hC hO₁ hw hcont hinj hnonneg hw0 hΛ hΞΛ
  exact ⟨O, δ, χ.trans (Homeomorph.setCongr (by rw [Ici_inter_ball_zero_eq_Ico])), hO, hwO, hOO₁,
    hδ, hχ⟩

end TauCeti
