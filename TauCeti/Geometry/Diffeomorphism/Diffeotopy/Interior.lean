/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.DiscConfiguration
public import TauCeti.Geometry.Manifold.Boundary.Interior

/-!
# Moving points and discs in the interior of a manifold with boundary

In real dimension greater than one, match two finite ordered configurations of distinct
points or of disjoint oriented discs by an ambient diffeotopy. Its support lies in a
compact subset of a prescribed preconnected open region of the interior containing
both configurations. For discs we match on any prescribed compact coordinate set.

The manifold need not be preconnected or have compact boundary. The orientations of
the discs are specified in the boundaryless interior. The motions there come from
`TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected` and
`TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint`.
We extend them along the interior inclusion using
`TauCeti.Diffeotopy.exists_extend_of_isCompact`.
-/

public section

open Set Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

private theorem extend_interior_motion {m : ℕ∞ω} [IsManifold I m M]
    {U : Set M} (Ψ : Diffeotopy 𝓘(ℝ, E) m (I.interior M)) {L : Set (I.interior M)}
    (hL : IsCompact L) (hLU : L ⊆ Subtype.val ⁻¹' U)
    (hΨ : ∀ t, ∀ z ∉ L, Ψ (t, z) = z) :
    ∃ (Φ : Diffeotopy I m M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧ ∀ z : I.interior M, Φ.final z = Ψ.final z := by
  obtain ⟨Φ, hΦ, hfix⟩ := Ψ.exists_extend_of_isCompact I.isLocalDiffeomorph_subtypeVal_interior
    (I.isOpen_interior_of_finiteDimensional M).isOpenEmbedding_subtypeVal hL hΨ
  refine ⟨Φ, Subtype.val '' L, hL.image continuous_subtypeVal, image_subset_iff.mpr hLU,
    hfix, fun z ↦ ?_⟩
  rw [Diffeotopy.final_apply, Diffeotopy.final_apply, hΦ]

variable [Finite ι]

/-- Match two ordered configurations of distinct points in a preconnected open subset
`U` of the interior by an ambient diffeotopy with compact support in `U`. -/
theorem exists_diffeotopy_final_comp_eq_of_isPreconnected_of_subset_interior
    {n : ℕ∞ω} [IsManifold I n M] {m : ℕ∞}
    (hdim : 1 < Module.rank ℝ E) (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n)
    {U : Set M} (hU : IsOpen U) (hUi : U ⊆ I.interior M) (hUc : IsPreconnected U)
    {f g : ι → M} (hf : Function.Injective f) (hg : Function.Injective g)
    (hfU : ∀ i, f i ∈ U) (hgU : ∀ i, g i ∈ U) :
    ∃ (Φ : Diffeotopy I m M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧ Φ.final ∘ f = g := by
  have hVc : IsPreconnected ((Subtype.val : I.interior M → M) ⁻¹' U) := by
    rwa [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hUi]
  let F : ι → I.interior M := fun i ↦ ⟨f i, hUi (hfU i)⟩
  let G : ι → I.interior M := fun i ↦ ⟨g i, hUi (hgU i)⟩
  obtain ⟨Ψ, L, hL, hLU, hfix, hΨ⟩ :=
    exists_diffeotopy_final_comp_eq_of_isPreconnected (f := F) (g := G) hdim hm hmn
      (hU.preimage continuous_subtypeVal) hVc
      (fun _ _ h ↦ hf (congrArg Subtype.val h)) (fun _ _ h ↦ hg (congrArg Subtype.val h))
      hfU hgU
  have : IsManifold I m M := IsManifold.of_le (le_self_add.trans hmn)
  obtain ⟨Φ, K, hK, hKU, hΦK, hΦ⟩ := extend_interior_motion Ψ hL hLU (fun t _ h ↦ hfix t h)
  exact ⟨Φ, K, hK, hKU, hΦK, funext fun i ↦
    (hΦ (F i)).trans (congrArg Subtype.val (congrFun hΨ i))⟩

/-- Match two ordered families of oriented discs in a preconnected open subset `U` of
the interior on any prescribed compact coordinate set. The ambient diffeotopy has
compact support in `U`. -/
theorem SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint_of_subset_interior
    [IsManifold I ∞ M] {ι' : Type*} [Fintype ι'] (hdim : 1 < Module.rank ℝ E)
    {U : Set M} (hU : IsOpen U) (hUi : U ⊆ I.interior M) (hUc : IsPreconnected U)
    (f g : ι → SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ E (I.interior M))
    (hfd : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
    (hgd : Pairwise fun i j ↦ Disjoint (range (g i)) (range (g j)))
    (hfU : ∀ i, range (f i) ⊆ Subtype.val ⁻¹' U) (hgU : ∀ i, range (g i) ⊆ Subtype.val ⁻¹' U)
    (o : Manifold.Orientation 𝓘(ℝ, E) E ι')
    (oM : Manifold.Orientation 𝓘(ℝ, E) (I.interior M) ι')
    (hfo : ∀ i, o.IsOrientationPreservingAt oM (f i) 0)
    (hgo : ∀ i, o.IsOrientationPreservingAt oM (g i) 0) {A : Set E} (hA : IsCompact A) :
    ∃ (Φ : Diffeotopy I ∞ M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      ∀ i, EqOn (Φ.final ∘ Subtype.val ∘ f i) (Subtype.val ∘ g i) A := by
  have hVc : IsPreconnected ((Subtype.val : I.interior M → M) ⁻¹' U) := by
    rwa [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_self_of_subset_right hUi]
  obtain ⟨Ψ, L, hL, hLU, hfix, hΨ⟩ :=
    SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint hdim
      (hU.preimage continuous_subtypeVal) hVc f g hfd hgd hfU hgU o oM hfo hgo hA
  obtain ⟨Φ, K, hK, hKU, hΦK, hΦ⟩ := extend_interior_motion Ψ hL hLU hfix
  exact ⟨Φ, K, hK, hKU, hΦK, fun i x hx ↦
    (hΦ (f i x)).trans (congrArg Subtype.val (hΨ i hx))⟩

end TauCeti
