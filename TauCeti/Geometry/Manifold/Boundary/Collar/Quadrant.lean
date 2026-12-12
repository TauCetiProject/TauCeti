/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Group.Real
public import TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall

/-!
# Quadrant charts and local collars at corners

Let `F` be a normed group. A space locally modelled on the *quadrant* `[0, ∞) × [0, ∞) × F` near
a point has a *corner* there: its boundary, the points where one of the two first coordinates
vanishes, is the union of the two faces `{0} × [0, ∞) × F` and `[0, ∞) × {0} × F`, which meet in
`{0} × {0} × F`. Topologically a corner is no different from a point of a face. The map

`(a, b, z) ↦ (min a b, a - b, z)`

is a homeomorphism of `ℝ × ℝ × F`, with inverse `(u, v, z) ↦ (u + max v 0, u + max (-v) 0, z)`,
which carries the closed quadrant onto the closed half-space `[0, ∞) × ℝ × F`, its boundary onto
the face `{0} × ℝ × F`, and the open quadrant onto the open half-space
(`TauCeti.quadrantFoldHomeomorph`). This file uses it to transfer the two facts of
`TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` from half-balls to quadrants.

* **Charts from compactness at a corner.** Let `L` be a compact Hausdorff space, `w ∈ L` and
  `Ξ : L → ℝ × ℝ × F` a map that is continuous and injective on an open neighbourhood of `w`,
  with both of its first two coordinates nonnegative there. Suppose that the points `s` of the open
  quadrant near `0` are hit, `Ξ (Λ s) = s`, by points `Λ s` that converge to `w` as `s` tends to
  `0`. Then an open neighbourhood of `w` is homeomorphic to a half-ball
  `[0, δ) × B(0, δ)` of `ℝ × (ℝ × F)`, by the folded map
  `ρ ↦ (min (Ξ ρ)₁ (Ξ ρ)₂, (Ξ ρ)₁ - (Ξ ρ)₂, (Ξ ρ)₃)`, whose first coordinate vanishes exactly where
  one of the first two coordinates of `Ξ` does
  (`TauCeti.exists_homeomorph_Ico_prod_ball_of_injOn_quadrant`).
* **Collars at a corner.** If moreover a subset `B` of `L` is cut out near `w` by the vanishing of
  one of the first two coordinates of `Ξ`, as the boundary of a compactified space of trajectories
  is near a trajectory broken twice, then the points of `B` near `w` have a collar in `L` whose
  points of positive depth lie outside `B` (`TauCeti.exists_isCollar_of_injOn_quadrant`). This is
  the local collar of M. Brown's collaring theorem (`TauCeti.IsLocallyCollared`) at a corner.

The two nonnegative coordinates are meant to be gluing parameters: near a trajectory broken twice,
a compactified space of Morse trajectories is read by the gluing parameters at the two breaks and
by coordinates on the twice-broken trajectories nearby.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

/-- **Folding the quadrant onto the half-space.** The homeomorphism
`(a, b, z) ↦ (min a b, a - b, z)` of `ℝ × (ℝ × E)`, with inverse
`(u, v, z) ↦ (u + max v 0, u + max (-v) 0, z)`. It carries the open quadrant `0 < a, 0 < b` onto
the open half-space `0 < u` (`TauCeti.preimage_quadrantFoldHomeomorph_setOf_pos`). -/
def quadrantFoldHomeomorph (E : Type*) [TopologicalSpace E] : ℝ × (ℝ × E) ≃ₜ ℝ × (ℝ × E) where
  toFun s := (min s.1 s.2.1, s.1 - s.2.1, s.2.2)
  invFun s := (s.1 + max s.2.1 0, s.1 + max (-s.2.1) 0, s.2.2)
  left_inv s := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rcases le_total s.1 s.2.1 with h | h <;> simp [h]
  right_inv s := by
    refine Prod.ext ?_ (Prod.ext ?_ rfl) <;> rcases le_total s.2.1 0 with h | h <;> simp [h]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- `TauCeti.quadrantFoldHomeomorph` sends `(a, b, z)` to `(min a b, a - b, z)`. -/
@[simp]
theorem quadrantFoldHomeomorph_apply {E : Type*} [TopologicalSpace E] (s : ℝ × (ℝ × E)) :
    quadrantFoldHomeomorph E s = (min s.1 s.2.1, s.1 - s.2.1, s.2.2) :=
  (rfl)

/-- The inverse of `TauCeti.quadrantFoldHomeomorph` sends `(u, v, z)` to
`(u + max v 0, u + max (-v) 0, z)`. -/
@[simp]
theorem quadrantFoldHomeomorph_symm_apply {E : Type*} [TopologicalSpace E] (s : ℝ × (ℝ × E)) :
    (quadrantFoldHomeomorph E).symm s = (s.1 + max s.2.1 0, s.1 + max (-s.2.1) 0, s.2.2) :=
  (rfl)

/-- `TauCeti.quadrantFoldHomeomorph` carries the open quadrant `0 < a, 0 < b` onto the open
half-space `0 < u`. -/
theorem preimage_quadrantFoldHomeomorph_setOf_pos {E : Type*} [TopologicalSpace E] :
    quadrantFoldHomeomorph E ⁻¹' {s | 0 < s.1} = {s | 0 < s.1 ∧ 0 < s.2.1} := by
  ext s
  simp [lt_min_iff]

variable {L F : Type*} [TopologicalSpace L] [CompactSpace L] [T2Space L] [NormedAddCommGroup F]

/-- **A half-ball chart at a corner, from a locally injective map of a compact space.** Let `L` be
compact Hausdorff and `Ξ : L → ℝ × (ℝ × F)` continuous and injective on an open neighbourhood `O₁`
of `w`, with nonnegative first two coordinates on `O₁`. If the points `s` of the open quadrant
`0 < s₁, 0 < s₂` near `0` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0`
(so that `Ξ w = 0`), then the folded map

`ρ ↦ (min (Ξ ρ)₁ (Ξ ρ)₂, (Ξ ρ)₁ - (Ξ ρ)₂, (Ξ ρ)₃)`

maps an open neighbourhood of `w` inside `O₁` homeomorphically onto a half-ball
`[0, δ) × B(0, δ)`, and its first coordinate vanishes exactly where one of the first two
coordinates of `Ξ` does. -/
theorem exists_homeomorph_Ico_prod_ball_of_injOn_quadrant {Ξ : L → ℝ × (ℝ × F)} {w : L}
    {O₁ : Set L} (hO₁ : IsOpen O₁) (hw : w ∈ O₁) (hcont : ContinuousOn Ξ O₁) (hinj : InjOn Ξ O₁)
    (hnonneg : ∀ ρ ∈ O₁, 0 ≤ (Ξ ρ).1 ∧ 0 ≤ (Ξ ρ).2.1)
    {Λ : ℝ × (ℝ × F) → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ (Ico 0 δ ×ˢ ball (0 : ℝ × F) δ : Set (ℝ × (ℝ × F)))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ O₁ ∧ 0 < δ ∧
      (∀ ρ, (χ ρ : ℝ × (ℝ × F)) = (min (Ξ ρ).1 (Ξ ρ).2.1, (Ξ ρ).1 - (Ξ ρ).2.1, (Ξ ρ).2.2)) ∧
      ∀ ρ, (χ ρ : ℝ × (ℝ × F)).1 = 0 ↔ (Ξ ρ).1 = 0 ∨ (Ξ ρ).2.1 = 0 := by
  -- `Ξ w = 0`: `Ξ (Λ s) = s` tends both to `Ξ w` and to `0`, since the open quadrant accumulates
  -- at `0`, along the points `(t, t, 0)` with `t > 0`.
  have : (𝓝[{s : ℝ × (ℝ × F) | 0 < s.1 ∧ 0 < s.2.1}] 0).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot]
    refine mem_closure_of_tendsto (f := fun t : ℝ ↦ ((t, t, 0) : ℝ × (ℝ × F))) (b := 𝓝[>] 0)
      (((by fun_prop : Continuous fun t : ℝ ↦ ((t, t, 0) : ℝ × (ℝ × F))).tendsto' 0 0
        (by simp)).mono_left nhdsWithin_le_nhds) ?_
    exact eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ ⟨ht, ht⟩
  have hw0 : Ξ w = 0 :=
    tendsto_nhds_unique (((hcont w hw).continuousAt (hO₁.mem_nhds hw)).tendsto.comp hΛ)
      ((tendsto_id.mono_left nhdsWithin_le_nhds).congr' (hΞΛ.mono fun _ h ↦ h.symm))
  -- Fold the quadrant onto the half-space, and read `Ξ` through the fold. The unfolding carries
  -- the open half-space near `0` into the open quadrant near `0`.
  have hU : Tendsto (quadrantFoldHomeomorph F).symm (𝓝[{s | 0 < s.1}] 0)
      (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨((quadrantFoldHomeomorph F).symm.continuous.tendsto' 0 0
      (by simp)).mono_left nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs ↦ ?_⟩
    rw [← preimage_quadrantFoldHomeomorph_setOf_pos, mem_preimage, Homeomorph.apply_symm_apply]
    exact hs
  -- Work on a compact neighbourhood `N ⊆ O₁` of `w`.
  obtain ⟨N, hNw, hNO₁, hNc⟩ := local_compact_nhds (hO₁.mem_nhds hw)
  obtain ⟨O, δ, χ, hO, hwO, hON, hδ, hχ⟩ := exists_homeomorph_Ico_prod_ball_of_injOn
    (Ξ := quadrantFoldHomeomorph F ∘ Ξ) hNw hNc
    ((quadrantFoldHomeomorph F).continuous.comp_continuousOn (hcont.mono hNO₁))
    ((quadrantFoldHomeomorph F).injective.comp_injOn (hinj.mono hNO₁))
    (fun ρ hρ ↦ le_min (hnonneg ρ (hNO₁ hρ)).1 (hnonneg ρ (hNO₁ hρ)).2) (by simp [hw0])
    (Λ := Λ ∘ (quadrantFoldHomeomorph F).symm) (hΛ.comp hU)
    ((hU.eventually hΞΛ).mono fun s hs ↦ by simp only [comp_apply, hs, Homeomorph.apply_symm_apply])
  have hOO₁ : O ⊆ O₁ := hON.trans hNO₁
  refine ⟨O, δ, χ, hO, hwO, hOO₁, hδ, hχ, fun ρ ↦ ?_⟩
  -- On the closed quadrant, `min a b` vanishes exactly on the two faces.
  obtain ⟨ha, hb⟩ := hnonneg ρ (hOO₁ ρ.property)
  rw [hχ]
  exact min_eq_iff.trans ⟨Or.imp And.left And.left,
    Or.imp (fun h ↦ ⟨h, h ▸ hb⟩) (fun h ↦ ⟨h, h ▸ ha⟩)⟩

/-- **Local collars at a corner.** Let `L` be compact Hausdorff, `B ⊆ L`, `w` a point of `B`, and
`Ξ : L → ℝ × (ℝ × F)` continuous and injective on an open neighbourhood `O₁` of `w`, with
nonnegative first two coordinates on `O₁`, such that a point of `O₁` lies in `B` exactly when one
of the first two coordinates of `Ξ` vanishes there. If the points `s` of the open
quadrant near `0` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s` tends to `0`, then `w`
has an open neighbourhood `U` in `B` with a collar `U × [0, 1) → L`, in the sense of
`TauCeti.IsCollar`, whose points of positive depth lie outside `B`. This is the condition of
M. Brown's local collars (`TauCeti.IsLocallyCollared`) at `w`. -/
theorem exists_isCollar_of_injOn_quadrant {B : Set L} {Ξ : L → ℝ × (ℝ × F)} {w : B}
    {O₁ : Set L} (hO₁ : IsOpen O₁) (hw : (w : L) ∈ O₁) (hcont : ContinuousOn Ξ O₁)
    (hinj : InjOn Ξ O₁) (hnonneg : ∀ ρ ∈ O₁, 0 ≤ (Ξ ρ).1 ∧ 0 ≤ (Ξ ρ).2.1)
    (hB : ∀ ρ ∈ O₁, ρ ∈ B ↔ (Ξ ρ).1 = 0 ∨ (Ξ ρ).2.1 = 0)
    {Λ : ℝ × (ℝ × F) → L} (hΛ : Tendsto Λ (𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[{s | 0 < s.1 ∧ 0 < s.2.1}] 0, Ξ (Λ s) = s) :
    ∃ U : Set B, IsOpen U ∧ w ∈ U ∧
      ∃ col : U × Ico (0 : ℝ) 1 → L, IsCollar (Subtype.val ∘ ((↑) : U → B)) col ∧
        ∀ q, col q ∈ range (Subtype.val : B → L) → (q.2 : ℝ) = 0 := by
  obtain ⟨O, δ, χ, hO, hwO, hOO₁, -, -, hface⟩ :=
    exists_homeomorph_Ico_prod_ball_of_injOn_quadrant hO₁ hw hcont hinj hnonneg hΛ hΞΛ
  obtain ⟨col, hcol, hpos⟩ := exists_isCollar_of_homeomorph_Ico_prod_ball hO χ
    fun ρ ↦ (hB ρ (hOO₁ ρ.property)).trans (hface ρ).symm
  exact ⟨_, hO.preimage continuous_subtypeVal, hwO, col, hcol, hpos⟩

end TauCeti
