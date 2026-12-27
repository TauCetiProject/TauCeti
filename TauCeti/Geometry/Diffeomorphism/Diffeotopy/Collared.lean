/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.DiscConfiguration
public import TauCeti.Geometry.Manifold.Boundary.Collar.Protected
import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Extend

/-!
# Moving points and discs relative to a boundary collar

On a preconnected manifold of real dimension greater than one, match ordered points or
oriented coordinate discs while protecting a closed band of a given boundary collar,
pairwise disjoint closed discs and a closed discrete set of marks. The ambient motion has
compact support in their common complement, so a single neighborhood of the protected
sets stays fixed throughout. We assume compactness only for the boundary.

More generally, the ambient motions can be supported in any preconnected open subset
of the interior, without assuming compact boundary or preconnectedness of the manifold.
Only the moving discs need smooth coordinates, and their orientations are specified in
the boundaryless interior. The motions there come from
`TauCeti.exists_diffeotopy_final_comp_eq_of_isPreconnected` and
`TauCeti.SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint`.
We extend them along the interior inclusion using
`TauCeti.Diffeotopy.exists_extend_of_isCompact`.
-/

public section

open Set Metric Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

variable [PreconnectedSpace M] [Finite κ] [CompactSpace (I.boundary M)]
  {c : I.boundary M × Ico (0 : ℝ) 1 → M} {s : ℝ} {e : κ → E → M} {P : Set M}

variable
  (hc : IsCollar Subtype.val c) (hs : s ∈ Ico (0 : ℝ) 1)
  (he : ∀ j, IsOpenEmbedding (e j)) (a : κ → E) (r : κ → ℝ)
  (hd : Pairwise fun i j ↦ Disjoint (e i '' closedBall (a i) (r i))
    (e j '' closedBall (a j) (r j)))
  (hec : ∀ j, e j '' closedBall (a j) (r j) ⊆ (c '' {p | (p.2 : ℝ) ≤ s})ᶜ)
  (hP : IsClosed P) (hPd : IsDiscrete P)

include hc hs he hd hec hP hPd

/-- Match two ordered configurations of distinct points by an ambient diffeotopy with
compact support avoiding the boundary collar through depth `s`, protected closed discs,
and other marked points. The source and target configurations may overlap. -/
theorem exists_diffeotopy_final_comp_eq_avoiding_collar_and_discs
    {n : ℕ∞ω} [IsManifold I n M] {m : ℕ∞}
    (hdim : 1 < Module.rank ℝ E) (hm : 1 ≤ m) (hmn : (m : ℕ∞ω) + 1 ≤ n)
    {f g : ι → M} (hf : Function.Injective f) (hg : Function.Injective g) :
    let U := ((c '' {p | (p.2 : ℝ) ≤ s})ᶜ \ ⋃ j, e j '' closedBall (a j) (r j)) \ P
    (∀ i, f i ∈ U) → (∀ i, g i ∈ U) →
    ∃ (Φ : Diffeotopy I m M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧ Φ.final ∘ f = g := by
  intro U hfU hgU
  obtain ⟨hUi, hU, hUc⟩ :=
    hc.isOpen_isPreconnected_preimage_compl_image_le_sdiff_discs_and_marks
      hdim hs he a r hd hec hP hPd
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right hUi] at hUc
  exact exists_diffeotopy_final_comp_eq_of_isPreconnected_of_subset_interior
    hdim hm hmn hU hUi hUc hf hg hfU hgU

/-- Match oriented coordinate discs in the interior on a prescribed compact coordinate
set. The whole ambient diffeotopy fixes a neighborhood of the collar through depth `s`,
the protected discs and the marked points. -/
theorem SmoothEmbedding.exists_diffeotopy_eqOn_avoiding_collar_and_discs
    [IsManifold I ∞ M] {ι' : Type*} [Fintype ι'] (hdim : 1 < Module.rank ℝ E)
    (f g : ι → SmoothEmbedding 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ E (I.interior M))
    (hfd : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
    (hgd : Pairwise fun i j ↦ Disjoint (range (g i)) (range (g j)))
    (o : Manifold.Orientation 𝓘(ℝ, E) E ι')
    (oM : Manifold.Orientation 𝓘(ℝ, E) (I.interior M) ι')
    (hfo : ∀ i, o.IsOrientationPreservingAt oM (f i) 0)
    (hgo : ∀ i, o.IsOrientationPreservingAt oM (g i) 0) {A : Set E} (hA : IsCompact A) :
    let U := ((c '' {p | (p.2 : ℝ) ≤ s})ᶜ \ ⋃ j, e j '' closedBall (a j) (r j)) \ P
    (∀ i, range (f i) ⊆ Subtype.val ⁻¹' U) → (∀ i, range (g i) ⊆ Subtype.val ⁻¹' U) →
    ∃ (Φ : Diffeotopy I ∞ M) (K : Set M), IsCompact K ∧ K ⊆ U ∧
      (∀ t, ∀ y ∉ K, Φ (t, y) = y) ∧
      ∀ i, EqOn (Φ.final ∘ Subtype.val ∘ f i) (Subtype.val ∘ g i) A := by
  intro U hfU hgU
  obtain ⟨hUi, hU, hUc⟩ :=
    hc.isOpen_isPreconnected_preimage_compl_image_le_sdiff_discs_and_marks
      hdim hs he a r hd hec hP hPd
  rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
    inter_eq_self_of_subset_right hUi] at hUc
  exact SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint_of_subset_interior
    hdim hU hUi hUc f g hfd hgd hfU hgU o oM hfo hgo hA

end TauCeti
