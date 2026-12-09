/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Charts from locally injective maps of compact spaces

Let `L` be a compact Hausdorff space, `w ∈ L` and `Ξ : L → W × F` a map that is continuous and
injective on an open neighbourhood of `w`, with `Ξ w = 0`, whose first coordinate lies there in a
set `C` of a real normed space `W`. Suppose that pushing a point of `C` along a fixed vector `e`
for a positive time lands in a set `C'`, and that the points `s` near `0` with first coordinate in
`C'` are hit, `Ξ (Λ s) = s`, by points `Λ s` that converge to `w` as `s` tends to `0`. Then `Ξ`
restricts to a homeomorphism from an open neighbourhood of `w` onto `(C ∩ B(0, δ)) × B(0, δ)`
(`TauCeti.exists_homeomorph_inter_ball_prod_ball_of_injOn`).

Compactness turns the continuous injection into an embedding
(`TauCeti.exists_pos_forall_norm_lt_mem_interior` keeps the chart inside a compact neighbourhood),
and the convergence of `Λ` shows that its image fills a neighbourhood of `0` in `C × F`: the points
over `C'` are hit, and the others are limits of their pushes along `e`
(`TauCeti.mem_of_isClosed_of_add_smul_mem`). The half-ball `[0, δ) × B(0, δ)` and the corner balls
`[0, δ)^ι × B(0, δ)` of `TauCeti.Geometry.Manifold.Boundary.Collar.HalfBall` and
`TauCeti.Geometry.Manifold.Boundary.Collar.CornerBall` are the cases of a half-line and of an
orthant, pushed along `1`.
-/

public section

open Function Set Topology Filter Metric

namespace TauCeti

variable {L F : Type*} [TopologicalSpace L] [NormedAddCommGroup F]

/-- **Filling from a cone of directions.** If `s + t • e ∈ C'` for `s ∈ C` and `t > 0`, a closed
set containing the points of norm `< η` over `C'` contains those over `C`: each is the limit of
its pushes along `e`. -/
theorem mem_of_isClosed_of_add_smul_mem {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {C C' : Set W} {e : W} (hC : ∀ s ∈ C, ∀ t : ℝ, 0 < t → s + t • e ∈ C')
    {T : Set (W × F)} (hT : IsClosed T) {η : ℝ}
    (hη : ∀ s : W × F, s.1 ∈ C' → ‖s‖ < η → s ∈ T) {s : W × F} (hs : s.1 ∈ C) (hsη : ‖s‖ < η) :
    s ∈ T := by
  have ht : Tendsto (fun t : ℝ ↦ (s.1 + t • e, s.2)) (𝓝[>] 0) (𝓝 s) := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    have : Continuous fun t : ℝ ↦ (s.1 + t • e, s.2) := by fun_prop
    simpa using this.tendsto 0
  refine hT.mem_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin, ht.eventually (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hsη))] with t ht₀ htη
  exact hη _ (hC s.1 hs t ht₀) (mem_ball_zero_iff.1 htη)

/-- If `Ξ` is continuous and injective on `O₁`, vanishes at `w`, and `N ⊆ O₁` is a closed
neighbourhood of `w`, then the points of `N` where `Ξ` is near `0` lie in the interior of `N`: the
image of the compact set `N \ interior N` is closed and misses `0`. -/
theorem exists_pos_forall_norm_lt_mem_interior [CompactSpace L] {V : Type*}
    [NormedAddCommGroup V] {Ξ : L → V} {w : L} {O₁ N : Set L} (hw : w ∈ O₁) (hNw : N ∈ 𝓝 w)
    (hNc : IsClosed N) (hNO : N ⊆ O₁) (hcont : ContinuousOn Ξ O₁) (hinj : InjOn Ξ O₁)
    (hw0 : Ξ w = 0) :
    ∃ η > 0, ∀ ρ ∈ N, ‖Ξ ρ‖ < η → ρ ∈ interior N := by
  have hK := ((hNc.sdiff (isOpen_interior (s := N))).isCompact.image_of_continuousOn
    ((hcont.mono hNO).mono sdiff_subset)).isClosed
  have h0 : (0 : V) ∉ Ξ '' (N \ interior N) := by
    rintro ⟨ρ, hρ, hρ0⟩
    exact hρ.2 (hinj (hNO hρ.1) hw (hρ0.trans hw0.symm) ▸ mem_interior_iff_mem_nhds.2 hNw)
  obtain ⟨η, hη, h⟩ := Metric.isOpen_iff.1 hK.isOpen_compl 0 h0
  exact ⟨η, hη, fun ρ hρ hρη ↦ by_contra fun h' ↦ h (mem_ball_zero_iff.2 hρη) ⟨ρ, ⟨hρ, h'⟩, rfl⟩⟩

variable [CompactSpace L] [T2Space L]

/-- **A chart onto `(C ∩ B(0, δ)) × B(0, δ)` from a locally injective map of a compact space.**
Let `L` be compact Hausdorff, `C` and `C'` sets of a real normed space `W` such that
`s + t • e ∈ C'` for `s ∈ C` and `t > 0`, and `Ξ : L → W × F` continuous and injective on an open
neighbourhood `O₁` of `w`, with first coordinate in `C` on `O₁` and `Ξ w = 0`. If the points `s`
near `0` with first coordinate in `C'` are values `Ξ (Λ s) = s`, where `Λ s` tends to `w` as `s`
tends to `0`, then `Ξ` maps an open neighbourhood of `w` inside `O₁` homeomorphically onto
`(C ∩ B(0, δ)) × B(0, δ)` for some `δ > 0`. -/
theorem exists_homeomorph_inter_ball_prod_ball_of_injOn {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {C C' : Set W} {e : W} (hC : ∀ s ∈ C, ∀ t : ℝ, 0 < t → s + t • e ∈ C')
    {Ξ : L → W × F} {w : L} {O₁ : Set L} (hO₁ : IsOpen O₁) (hw : w ∈ O₁)
    (hcont : ContinuousOn Ξ O₁) (hinj : InjOn Ξ O₁) (hmem : ∀ ρ ∈ O₁, (Ξ ρ).1 ∈ C)
    (hw0 : Ξ w = 0) {Λ : W × F → L} (hΛ : Tendsto Λ (𝓝[Prod.fst ⁻¹' C'] 0) (𝓝 w))
    (hΞΛ : ∀ᶠ s in 𝓝[Prod.fst ⁻¹' C'] 0, Ξ (Λ s) = s) :
    ∃ (O : Set L) (δ : ℝ) (χ : O ≃ₜ ((C ∩ ball 0 δ) ×ˢ ball (0 : F) δ : Set (W × F))),
      IsOpen O ∧ w ∈ O ∧ O ⊆ O₁ ∧ 0 < δ ∧ ∀ ρ, (χ ρ : W × F) = Ξ ρ := by
  -- A compact neighbourhood `N` of `w` inside `O₁`, on which `Ξ` is a closed embedding.
  obtain ⟨N, hNw, hNc, hNO⟩ := exists_mem_nhds_isClosed_subset (hO₁.mem_nhds hw)
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc.isCompact
  have hemb : IsEmbedding (N.domRestrict Ξ) :=
    ((hcont.mono hNO).domRestrict).isClosedEmbedding (hinj.mono hNO).injective |>.isEmbedding
  -- The points over `C'` near `0` are hit from the interior of `N`.
  obtain ⟨η, hη, hηN⟩ : ∃ η > 0, ∀ s : W × F, s.1 ∈ C' → ‖s‖ < η →
      Λ s ∈ interior N ∧ Ξ (Λ s) = s := by
    have := (hΛ.eventually (interior_mem_nhds.2 hNw)).and hΞΛ
    obtain ⟨η, hη, h⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 this)
    exact ⟨η, hη, fun s hs hsη ↦ h (by rwa [dist_zero_right]) hs⟩
  -- So are those over `C` near `0`, since the image of `N` is compact.
  have hfill (s : W × F) (hs : s.1 ∈ C) (hsη : ‖s‖ < η) : s ∈ Ξ '' N :=
    mem_of_isClosed_of_add_smul_mem hC
      (hNc.isCompact.image_of_continuousOn (hcont.mono hNO)).isClosed
      (fun s' hs' hs'η ↦ ⟨_, interior_subset (hηN s' hs' hs'η).1, (hηN s' hs' hs'η).2⟩) hs hsη
  -- The points of `N` off its interior stay away from `0`.
  obtain ⟨η₂, hη₂, hη₂N⟩ :=
    exists_pos_forall_norm_lt_mem_interior hw hNw hNc hNO hcont hinj hw0
  set δ := min η η₂
  have hδ : 0 < δ := lt_min hη hη₂
  have hball (s : W × F) : s ∈ (C ∩ ball 0 δ) ×ˢ ball (0 : F) δ ↔ s.1 ∈ C ∧ ‖s‖ < δ := by
    rw [← mem_ball_zero_iff, ← Prod.mk_zero_zero, ← ball_prod_same]
    exact ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  -- The chart: the points of the interior of `N` whose image lies in `B(0, δ)`.
  set O := interior N ∩ Ξ ⁻¹' ball 0 δ
  have hOopen : IsOpen O := (hcont.mono (interior_subset.trans hNO)).isOpen_inter_preimage
    isOpen_interior isOpen_ball
  have hmaps (ρ : O) : Ξ ρ ∈ (C ∩ ball 0 δ) ×ˢ ball (0 : F) δ :=
    (hball _).2 ⟨hmem _ (hNO (interior_subset ρ.property.1)), mem_ball_zero_iff.1 ρ.property.2⟩
  have hsurj : Surjective fun ρ : O ↦
      (⟨Ξ ρ, hmaps ρ⟩ : ((C ∩ ball 0 δ) ×ˢ ball (0 : F) δ : Set (W × F))) := by
    rintro ⟨s, hs⟩
    obtain ⟨hsC, hsδ⟩ := (hball s).1 hs
    obtain ⟨ρ, hρN, rfl⟩ := hfill s hsC (hsδ.trans_le (min_le_left _ _))
    exact ⟨⟨ρ, hη₂N ρ hρN (hsδ.trans_le (min_le_right _ _)), mem_ball_zero_iff.2 hsδ⟩, rfl⟩
  have hembO : IsEmbedding fun ρ : O ↦
      (⟨Ξ ρ, hmaps ρ⟩ : ((C ∩ ball 0 δ) ×ˢ ball (0 : F) δ : Set (W × F))) :=
    (hemb.comp (IsEmbedding.inclusion (s := O) (t := N) fun _ h ↦ interior_subset h.1)).codRestrict
      _ hmaps
  exact ⟨O, δ, hembO.toHomeomorphOfSurjective hsurj, hOopen,
    ⟨mem_interior_iff_mem_nhds.2 hNw, by simp [hw0, hδ]⟩, fun _ h ↦ hNO (interior_subset h.1), hδ,
    fun ρ ↦ congrArg Subtype.val (IsEmbedding.toHomeomorphOfSurjective_apply _ _ ρ)⟩

end TauCeti
