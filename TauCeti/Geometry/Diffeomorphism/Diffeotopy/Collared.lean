/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Diffeomorphism.Diffeotopy.Interior
public import TauCeti.Geometry.Manifold.Boundary.Collar.Protected

/-!
# Moving points and discs relative to a boundary collar

On a preconnected manifold of real dimension greater than one, match ordered points or
oriented coordinate discs while protecting a closed band of a given boundary collar,
pairwise disjoint closed discs and a closed discrete set of marks. The ambient motion has
compact support in their common complement, so a single neighborhood of the protected
sets stays fixed throughout. We assume compactness only for the boundary.

We apply the point and disc motion theorems of
`TauCeti.Geometry.Diffeomorphism.Diffeotopy.Interior` to this open preconnected
complement. Only the moving discs need smooth coordinates.
-/

public section

open Set Metric Topology
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

variable [Finite ι] [PreconnectedSpace M] [Finite κ] [CompactSpace (I.boundary M)]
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
    hc.isOpen_isPreconnected_compl_image_le_sdiff_discs_and_marks
      hdim hs he a r hd hec hP hPd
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
    hc.isOpen_isPreconnected_compl_image_le_sdiff_discs_and_marks
      hdim hs he a r hd hec hP hPd
  exact SmoothEmbedding.exists_diffeotopy_eqOn_of_pairwise_disjoint_of_subset_interior
    hdim hU hUi hUc f g hfd hgd hfU hgU o oM hfo hgo hA

end TauCeti
