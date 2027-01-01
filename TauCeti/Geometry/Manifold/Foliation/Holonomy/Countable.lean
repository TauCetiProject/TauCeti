/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Pseudogroup
public import TauCeti.Geometry.Manifold.Foliation.Holonomy.Germ
public import TauCeti.Geometry.Manifold.StructureGroupoid.Germ
import TauCeti.Data.Set.Countable

/-!
# Countably many representatives of holonomy germs

The transitions of a countable good cover give countably many finite chains. Even with C¹
charts and a C¹ transversal, this alone does not give a countable family of local maps. A plaque
may meet the transversal more than once. To distinguish the branches, record a basic open set
at the target on which the transverse coordinate is injective. Together with a basic open set
at the source and the chain, this determines a member's restriction to the source open set.

* `TauCeti.Foliation.IsGoodFoliationCover.exists_countable_eventuallyEq_of_isSliding` gives
  countably many representatives of sliding endpoint germs for an arbitrary starting map.
* `TauCeti.Foliation.IsTransversal.secondCountableTopology_germ_holonomyPseudogroup` proves
  second countability of the space of germs on the transversal.
* `TauCeti.Foliation.IsTransversal.exists_countable_holonomyPseudogroup_iff` gives a countable
  family of members such that the pseudogroup consists exactly of the maps locally agreeing
  with members of the family.
* `TauCeti.Foliation.IsTransversal.exists_countable_holonomyGerm_iff` identifies the germs
  between interior points of the transversal with the holonomy germs of leafwise paths.
* `TauCeti.Foliation.IsTransversal.countable_setOf_holonomyGerm` gives countability at a
  fixed source point for germs ending at interior points of the transversal, even when the
  starting map is only continuous near the source point.

The transversal need not be complete or closed. Second countability of the germ space
also holds at the boundary, since it uses just local injectivity of the transverse coordinate.

## References

* Yu. A. Kordyukov, *Noncommutative geometry of foliations*, J. K-Theory 2 (2008),
  pp. 10–11, 23 of arXiv:math/0504095v2.
-/

public section

open Filter Set TopologicalSpace Module
open scoped ContDiff Manifold Topology

namespace TauCeti.Foliation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ∞ω}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {k : ℕ} [IsManifold I (n + 1) M]
  {F : Foliation I n M k}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {HN : Type*} [TopologicalSpace HN] {J : ModelWithCorners ℝ G HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] {ι : N → M} {m : ℕ∞ω}

namespace IsGoodFoliationCover

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] {r : ℕ∞ω} {α : Type*} [Countable α]
  {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) r} [FiniteDimensional ℝ G]

/-- For a countable good cover with at least C¹ charts and a transversal of class at least C¹
with finite-dimensional model, one countable family represents the endpoint germs of all
slidings from a given map to the transversal, simultaneously at every starting parameter. -/
theorem exists_countable_eventuallyEq_of_isSliding
    (hc : F.IsGoodFoliationCover φ) (hr : r ≠ 0) (hι : F.IsTransversal J m ι) (hm : m ≠ 0)
    {N₀ : Type*} [TopologicalSpace N₀] (ι₀ : N₀ → M) :
    ∃ S : Set (N₀ → N), S.Countable ∧ ∀ ⦃γ z₀ U Γ f⦄, F.IsSliding ι₀ ι γ z₀ U Γ f →
      ∃ g ∈ S, f =ᶠ[𝓝 z₀] g := by
  rcases isEmpty_or_nonempty N with h | h
  · exact ⟨∅, countable_empty, fun _ z₀ _ _ f _ ↦ isEmptyElim (f z₀)⟩
  have := hι.secondCountableTopology_of_iUnion_source
    (ψ := fun i ↦ (φ i).toOpenPartialHomeomorph) hc.iUnion_source
  have hb := isBasis_countableBasis N
  have := (countable_countableBasis N).to_subtype
  -- Invert the transverse coordinate on the branch selected by the target basic open set.
  let rep (d : α × α × List α × ↥(countableBasis N)) : N₀ → N :=
    let (i, j, l, V) := d
    fun z ↦ Function.invFunOn (Prod.snd ∘ φ j ∘ ι) V
      (hc.transitionChain i j l (φ i (ι₀ z)).2)
  refine ⟨range rep, countable_range rep, ?_⟩
  intro γ z₀ U Γ f hs
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι₀ z₀)
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι (f z₀))
  obtain ⟨l, hl⟩ := hc.exists_transitionChain_of_isSliding hr hs hi hj
  obtain ⟨W, hW, hinj⟩ :=
    (hc.isFoliationChart j).exists_mem_nhds_injOn_snd_comp hι hr hm hj
  obtain ⟨V, hV, hyV, hVW⟩ := hb.mem_nhds_iff.1 hW
  have hf := (hs.continuousOn hι.isSmoothEmbedding.isEmbedding.isInducing).continuousAt
    (hs.isOpen.mem_nhds hs.mem)
  refine ⟨_, mem_range_self (i, j, l, ⟨V, hV⟩), EventuallyEq.symm ?_⟩
  filter_upwards [hl, hf ((hb.isOpen hV).mem_nhds hyV)] with z hz hVZ
  dsimp only [rep]
  rw [hz.2]
  exact (hinj.mono hVW).leftInvOn_invFunOn hVZ

/-- A countable good cover with charts of class at least C¹ gives a second-countable space
of holonomy germs on any transversal of class at least C¹ with finite-dimensional model. -/
theorem secondCountableTopology_germ_holonomyPseudogroup
    (hc : F.IsGoodFoliationCover φ) (hr : r ≠ 0) (hι : F.IsTransversal J m ι) (hm : m ≠ 0) :
    SecondCountableTopology (F.holonomyPseudogroup hι.continuous).Germ := by
  have hN := hι.secondCountableTopology_of_iUnion_source
    (ψ := fun i ↦ (φ i).toOpenPartialHomeomorph) hc.iUnion_source
  refine StructureGroupoid.Germ.secondCountableTopology_iff.2 ⟨hN, ?_⟩
  obtain ⟨S, hS, hslide⟩ := hc.exists_countable_eventuallyEq_of_isSliding hr hι hm ι
  have := hS.to_subtype
  have := (countable_countableBasis N).to_subtype
  have hb := isBasis_countableBasis N
  -- Choose members agreeing with each representative on each possible basic source set.
  let R (d : S × ↥(countableBasis N)) (e : OpenPartialHomeomorph N N) :=
    e ∈ F.holonomyPseudogroup hι.continuous ∧ (d.2 : Set N) ⊆ e.source ∧ EqOn e d.1 d.2
  obtain ⟨T, hT, hrep⟩ := TauCeti.exists_countable_forall_exists_mem R
  refine ⟨T ∩ (F.holonomyPseudogroup hι.continuous).members, inter_subset_right,
    hT.mono inter_subset_left, ?_⟩
  intro e he z hz
  obtain ⟨γ, U, Γ, -, hs⟩ := mem_holonomyPseudogroup_iff.1 he z hz
  obtain ⟨g, hg, heg⟩ := hslide hs
  obtain ⟨V, hV, hzV, hsub⟩ := hb.mem_nhds_iff.1 (inter_mem (e.open_source.mem_nhds hz) heg)
  obtain ⟨f, hf, hfG, hsrc, hfg⟩ := hrep (⟨g, hg⟩, ⟨V, hV⟩) e
    ⟨he, fun _ hw ↦ (hsub hw).1, fun _ hw ↦ (hsub hw).2⟩
  exact ⟨f, ⟨hf, hfG⟩, hsrc hzV, heg.trans (hfg.symm.eventuallyEq_of_mem
    ((hb.isOpen hV).mem_nhds hzV))⟩

end IsGoodFoliationCover

namespace IsTransversal

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The étale space of germs of the holonomy pseudogroup on a transversal of class
at least C¹ in a Hausdorff σ-compact finite-dimensional manifold without boundary is second
countable. -/
theorem secondCountableTopology_germ_holonomyPseudogroup (hι : F.IsTransversal J m ι)
    (hm : m ≠ 0) : SecondCountableTopology (F.holonomyPseudogroup hι.continuous).Germ := by
  rcases isEmpty_or_nonempty N with h | h
  · have : IsEmpty (F.holonomyPseudogroup hι.continuous).Germ :=
      ⟨fun g ↦ isEmptyElim g.source⟩
    infer_instance
  obtain ⟨z⟩ := h
  obtain ⟨hG, α, hα, φ, hc, -⟩ :=
    hι.exists_isGoodFoliationCover hm z (r := 1) le_rfl (by simpa using F.one_le)
  exact hc.secondCountableTopology_germ_holonomyPseudogroup (by simp) hι hm

/-- **Countable local generation of the holonomy pseudogroup.** For a transversal of class
at least C¹ in a Hausdorff σ-compact finite-dimensional manifold without boundary, there is
one countable family of members such that an open partial homeomorphism belongs to the
pseudogroup exactly when near each source point it agrees with a member defined there. -/
theorem exists_countable_holonomyPseudogroup_iff (hι : F.IsTransversal J m ι) (hm : m ≠ 0) :
    ∃ S : Set (OpenPartialHomeomorph N N), S ⊆ F.holonomyPseudogroup hι.continuous ∧
      S.Countable ∧ ∀ e, e ∈ F.holonomyPseudogroup hι.continuous ↔
        ∀ z ∈ e.source, ∃ f ∈ S, z ∈ f.source ∧ ⇑e =ᶠ[𝓝 z] f := by
  have := hι.secondCountableTopology_germ_holonomyPseudogroup hm
  exact (F.holonomyPseudogroup hι.continuous).exists_countable_mem_iff

variable [IsManifold J 1 N]

/-- **A countable family representing the holonomy of paths.** In a Hausdorff σ-compact
finite-dimensional manifold without boundary, the germs of the members of this family between
interior points of a C¹ transversal are exactly the holonomy germs of leafwise paths.
The same family works for every pair of interior points. -/
theorem exists_countable_holonomyGerm_iff (hι : F.IsTransversal J 1 ι) :
    ∃ S : Set (OpenPartialHomeomorph N N), S ⊆ F.holonomyPseudogroup hι.continuous ∧
      S.Countable ∧ ∀ z w, J.IsInteriorPoint z → J.IsInteriorPoint w →
        ∀ g : Germ (𝓝 z) N,
          (∃ γ, F.IsLeafwisePath γ ∧ γ 0 = ι z ∧ γ 1 = ι w ∧ F.holonomyGerm ι ι γ z w = g) ↔
          ∃ e ∈ S, z ∈ e.source ∧ e z = w ∧ (⇑e : Germ (𝓝 z) N) = g := by
  obtain ⟨S, hS, hc, hrep⟩ := hι.exists_countable_holonomyPseudogroup_iff one_ne_zero
  refine ⟨S, hS, hc, fun z w hz hw g ↦ ⟨?_, ?_⟩⟩
  · rintro ⟨γ, hγ, h₀, h₁, rfl⟩
    obtain ⟨U, Γ, h, hs, rfl, heq⟩ := exists_isSliding_holonomyGerm_eq F.one_le hγ
      (Eventually.of_forall fun _ ↦ hι.continuous.continuousAt) h₀ hι h₁ hw
    obtain ⟨hG, α, -, φ, hφ, -⟩ :=
      hι.exists_isGoodFoliationCover one_ne_zero z (r := 1) le_rfl (by simpa using F.one_le)
    have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
    obtain ⟨e, he, hze, hhe⟩ := hφ.exists_mem_holonomyPseudogroup_of_isSliding
      (by simp) hι hs hz hw
    obtain ⟨f, hf, hzf, hef⟩ := (hrep e).1 he z hze
    have hfh := hef.symm.trans (hhe.symm.eventuallyEq_of_mem (e.open_source.mem_nhds hze))
    exact ⟨f, hf, hzf, hfh.self_of_nhds, (Germ.coe_eq.2 hfh).trans heq.symm⟩
  · rintro ⟨e, he, hze, rfl, rfl⟩
    obtain ⟨γ, U, Γ, -, hs⟩ := mem_holonomyPseudogroup_iff.1 (hS he) z hze
    exact ⟨γ, hs.isLeafwisePath_path, hs.path_zero, hs.path_one,
      hs.holonomyGerm_eq F.one_le hι one_ne_zero⟩

/-- In a Hausdorff σ-compact finite-dimensional manifold without boundary, fix a starting
map continuous near a given source point. Only countably many holonomy germs at that point
occur as the endpoint varies over the interior of a C¹ transversal. -/
theorem countable_setOf_holonomyGerm {N₀ : Type*} [TopologicalSpace N₀] {ι₀ : N₀ → M} {z₀ : N₀}
    (hι : F.IsTransversal J 1 ι) (h₀ : ∀ᶠ z in 𝓝 z₀, ContinuousAt ι₀ z) :
    {g : Germ (𝓝 z₀) N | ∃ w, J.IsInteriorPoint w ∧ ∃ γ, F.IsLeafwisePath γ ∧
      γ 0 = ι₀ z₀ ∧ γ 1 = ι w ∧ F.holonomyGerm ι₀ ι γ z₀ w = g}.Countable := by
  rcases isEmpty_or_nonempty N with h | h
  · exact countable_empty.mono fun _ ⟨w, _⟩ ↦ isEmptyElim w
  let w := Classical.choice h
  obtain ⟨hG, α, hα, φ, hc, -⟩ :=
    hι.exists_isGoodFoliationCover one_ne_zero w (r := 1) le_rfl (by simpa using F.one_le)
  obtain ⟨S, hS, hrep⟩ :=
    hc.exists_countable_eventuallyEq_of_isSliding (by simp) hι one_ne_zero ι₀
  refine (hS.image fun f ↦ (f : Germ (𝓝 z₀) N)).mono ?_
  rintro _ ⟨y, hy, γ, hγ, hγ₀, hγ₁, rfl⟩
  obtain ⟨U, Γ, f, hs, rfl, heq⟩ :=
    exists_isSliding_holonomyGerm_eq F.one_le hγ h₀ hγ₀ hι hγ₁ hy
  obtain ⟨g, hg, hfg⟩ := hrep hs
  exact ⟨g, hg, (Germ.coe_eq.2 hfg.symm).trans heq.symm⟩

end IsTransversal

end TauCeti.Foliation
