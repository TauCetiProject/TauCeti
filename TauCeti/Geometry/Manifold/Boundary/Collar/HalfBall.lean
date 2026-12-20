/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Corners.CornerBall

/-!
# Half-ball charts and local collars

Let `F` be a pseudometric space with a point `0` (a metric space for the chart theorem). The
*half-ball* of radius `δ` is `[0, δ) × B(0, δ) ⊆ ℝ × F`, and its points of first coordinate `0`
form its *face* `{0} × B(0, δ)`. It is the corner ball of
`TauCeti.Geometry.Manifold.Corners.CornerBall` with a single depth coordinate, and this
file states the two facts proved there in this case, the one that once-broken trajectories use,
and combines them.

* **Charts from compactness.** Let `Ξ : L → ℝ × F` be a map that is continuous and injective on a
  compact neighbourhood of `w ∈ L`, with nonnegative first coordinate there. If the points of
  positive first coordinate near `0` are hit, `Ξ (Λ s) = s`, by points `Λ s` that converge to `w`
  as `s` tends to `0`, so that `Ξ w = 0`, then `Ξ` restricts to a homeomorphism from an open
  neighbourhood of `w` onto a half-ball (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn`). This
  is the case of the closed half-space `{s | 0 ≤ s.1}`, the closure of the open one, of
  `TauCeti.exists_homeomorph_inter_ball_of_injOn`.
* **Collars from charts.** If a subset `B` of a space corresponds, under a homeomorphism from an
  open set onto a half-ball, to the face of the half-ball, then the points of `B` there have a
  collar, in the sense of `TauCeti.IsCollar`, whose points of positive depth lie outside `B`. The
  proof pushes the face into the half-ball along the first coordinate
  (`IsOpen.exists_isCollar_of_homeomorph_Ico_prod_ball`, the case `ι = Unit` of
  `IsOpen.exists_isCollar_of_homeomorph_cornerBall`). This is the local collar of M. Brown's
  collaring theorem (`TauCeti.IsLocallyCollared`).

Together they produce local collars of a boundary from an injective reading of a compact
neighbourhood of a point of the boundary by coordinates, which is how compactified spaces of
trajectories are shown to be collared along their once-broken trajectories. The combination is
stated as `TauCeti.exists_isCollar_of_injOn`, which collars the Latour cells at the
half-trajectories stopping at a critical point
(`TauCeti.Geometry.Manifold.Morse.Stable.LatourCell.Centre`).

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

section PseudoMetric

variable {L F : Type*} [TopologicalSpace L] [PseudoMetricSpace F] [Zero F]

/-- **A local collar from a half-ball chart.** Let `χ` be a homeomorphism from an open set `O` of
`L` onto the half-ball `[0, δ) × B(0, δ)` that carries the points of `B` in `O` onto its face
`{0} × B(0, δ)`. Then the points of `B` in `O` have a collar in `L` whose points of positive depth
lie outside `B`. This is `IsOpen.exists_isCollar_of_homeomorph_cornerBall` for a single depth
coordinate. -/
theorem _root_.IsOpen.exists_isCollar_of_homeomorph_Ico_prod_ball {B O : Set L} (hO : IsOpen O)
    {δ : ℝ}
    (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)))
    (hB : ∀ ρ : O, (ρ : L) ∈ B ↔ (χ ρ : ℝ × F).1 = 0) :
    ∃ col : (Subtype.val ⁻¹' O : Set B) × Ico (0 : ℝ) 1 → L,
      IsCollar ((Subtype.val : B → L) ∘ ((↑) : (Subtype.val ⁻¹' O : Set B) → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  -- The half-ball is the corner ball with a single depth coordinate.
  let e : (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F)) ≃ₜ cornerBall Unit F δ :=
    ((Homeomorph.funUnique Unit ℝ).symm.prodCongr (.refl F)).subtype fun _ ↦ by simp
  exact hO.exists_isCollar_of_homeomorph_cornerBall (χ.trans e) fun ρ ↦ by simp [hB, e]

end PseudoMetric

variable {L F : Type*} [TopologicalSpace L] [MetricSpace F] [Zero F]

/-- **A half-ball chart from a map injective on a compact neighbourhood.** Let `Ξ : L → ℝ × F` be
continuous and injective on a compact neighbourhood `N` of `w`, with nonnegative first coordinate
on `N`. If the points `s` of positive first coordinate near `0` are values `Ξ (Λ s) = s`, where
`Λ s` tends to `w` as `s` tends to `0` (so that `Ξ w = 0`), then `Ξ` maps an open neighbourhood of
`w` inside `N` homeomorphically onto a half-ball `[0, δ) × B(0, δ)`. -/
theorem exists_homeomorph_Ico_prod_ball_of_injOn {Ξ : L → ℝ × F} {w : L} {N : Set L}
    (hNw : N ∈ 𝓝 w) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hnonneg : ∀ ρ ∈ N, 0 ≤ (Ξ ρ).1) {Λ : ℝ × F → L}
    (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : F) δ : Set (ℝ × F))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ N ∧ 0 < δ ∧ ∀ ρ, (χ ρ : ℝ × F) = Ξ ρ := by
  -- `Ξ w = 0`: `Ξ (Λ s) = s` tends both to `Ξ w` and to `0`, since the open half-space accumulates
  -- at `0`, along the points `(t, 0)` with `t > 0`.
  have : (𝓝[{s : ℝ × F | 0 < s.1}] 0).NeBot :=
    (tendsto_nhdsWithin_iff.2 ⟨((by fun_prop : Continuous fun t : ℝ ↦ ((t, 0) : ℝ × F)).tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ht⟩ :
        Tendsto (fun t : ℝ ↦ ((t, 0) : ℝ × F)) (𝓝[>] 0) _).neBot
  have hw0 : Ξ w = 0 :=
    tendsto_nhds_unique (((hcont w (mem_of_mem_nhds hNw)).continuousAt hNw).tendsto.comp hΛ)
      ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hΞΛ.mono fun _ h ↦ h.symm))
  exact exists_homeomorph_of_injOn_of_inter_ball_eq setOf_nonneg_fst_subset_closure
    (fun δ _ ↦ setOf_nonneg_fst_inter_ball_zero_eq_Ico_prod_ball δ) hNw hNc hcont hinj hnonneg hw0
    hΛ hΞΛ

/-- **Local collars from a half-ball reading.** Let `B ⊆ L`, `w` a point of `B`, and
`Ξ : L → ℝ × F` continuous and injective on a compact neighbourhood `N` of `w`, with nonnegative
first coordinate on `N`, such that a point of `N` lies in `B` exactly when the first coordinate of
`Ξ` vanishes there. If the points `s` of positive first coordinate near `0` are values
`Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0`, then `w` has an open neighbourhood `U`
in `B` with a collar `U × [0, 1) → L`, in the sense of `TauCeti.IsCollar`, whose points of
positive depth lie outside `B`. This is the condition of M. Brown's local collars
(`TauCeti.IsLocallyCollared`) at `w`. -/
theorem exists_isCollar_of_injOn {B : Set L} {Ξ : L → ℝ × F} {w : B} {N : Set L}
    (hNw : N ∈ 𝓝 (w : L)) (hNc : IsCompact N) (hcont : ContinuousOn Ξ N) (hinj : InjOn Ξ N)
    (hnonneg : ∀ ρ ∈ N, 0 ≤ (Ξ ρ).1) (hB : ∀ ρ ∈ N, ρ ∈ B ↔ (Ξ ρ).1 = 0)
    {Λ : ℝ × F → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1}] 0, Ξ (Λ s) = s) :
    ∃ U : Set B, IsOpen U ∧ w ∈ U ∧
      ∃ col : U × Ico (0 : ℝ) 1 → L, IsCollar (Subtype.val ∘ ((↑) : U → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  obtain ⟨O, δ, χ, hO, hwO, hON, -, hχ⟩ :=
    exists_homeomorph_Ico_prod_ball_of_injOn hNw hNc hcont hinj hnonneg hΛ hΞΛ
  obtain ⟨col, hcol, hpos⟩ := hO.exists_isCollar_of_homeomorph_Ico_prod_ball χ
    fun ρ ↦ (hB ρ (hON ρ.property)).trans (by rw [hχ])
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO, col, hcol, hpos⟩

end TauCeti
