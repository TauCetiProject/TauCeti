/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Foliation.Pseudogroup
public import TauCeti.Geometry.Manifold.Foliation.Holonomy.Germ
public import TauCeti.Geometry.Manifold.StructureGroupoid.Germ
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv

/-!
# Countably many representatives of holonomy germs

The transitions of a countable good cover give countably many finite chains. On an arbitrary
transversal this observation alone does not give a countable family of local maps. A plaque
may meet the transversal more than once. To distinguish the branches, record a basic open set
at the target on which the transverse coordinate is injective. Together with a basic open set
at the source and the chain, this determines a member's restriction to the source open set.

* `TauCeti.Foliation.IsTransversal.secondCountableTopology_germ_holonomyPseudogroup` proves
  second countability of the space of germs on the transversal.
* `TauCeti.Foliation.IsTransversal.exists_countable_holonomyPseudogroup_iff` gives a countable
  family of members such that the pseudogroup consists exactly of the maps locally agreeing
  with members of the family.
* `TauCeti.Foliation.IsTransversal.exists_countable_holonomyGerm_iff` identifies the germs
  between interior points of the transversal with the holonomy germs of leafwise paths.
  In particular there are only countably many such germs at each source point.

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

/-- A countable good cover gives a second-countable space of holonomy germs on any
transversal modelled on a finite-dimensional space. -/
theorem IsGoodFoliationCover.secondCountableTopology_germ_holonomyPseudogroup
    {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] {r : ℕ∞ω} {α : Type*} [Countable α]
    {φ : α → PartialDiffeomorph I 𝓘(ℝ, P × Q) M (P × Q) r} [FiniteDimensional ℝ G]
    (hc : F.IsGoodFoliationCover φ) (hr : r ≠ 0) (hι : F.IsTransversal J m ι) (hm : m ≠ 0) :
    SecondCountableTopology (F.holonomyPseudogroup hι.continuous).Germ := by
  have hN : SecondCountableTopology N := by
    rcases isEmpty_or_nonempty N with h | h
    · infer_instance
    obtain ⟨z⟩ := h
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι z)
    let _ : IsManifold I 1 M := IsManifold.of_le (n := n + 1) le_add_self
    obtain ⟨U, -, hz, X, hX⟩ := isContMDiffDistribution_iff.mp F.isContMDiffDistribution (ι z)
    have := (hX.isSubbundleFrameOn.basis hz).finiteDimensional_of_finite
    have := (Submodule.prodEquivOfIsCompl _ _ (hι.isCompl z)).finiteDimensional
    obtain ⟨e, -⟩ := (φ i).isInvertible_mfderiv hr hi
    have : FiniteDimensional ℝ (P × Q) := e.toLinearEquiv.finiteDimensional
    have (j : α) : SecondCountableTopology (φ j).source :=
      (φ j).toOpenPartialHomeomorph.secondCountableTopology_source
    have := secondCountableTopology_of_countable_cover (fun j ↦ (φ j).open_source) hc.iUnion_source
    exact hι.isSmoothEmbedding.isEmbedding.secondCountableTopology
  refine StructureGroupoid.Germ.secondCountableTopology_iff.2 ⟨hN, ?_⟩
  have hb := isBasis_countableBasis N
  have := (countable_countableBasis N).to_subtype
  -- Choose one member for every realizable chain and pair of basic open sets.
  let D := α × α × List α × ↥(countableBasis N) × ↥(countableBasis N)
  let R (d : D) (e : OpenPartialHomeomorph N N) :=
    let (i, j, l, U, V) := d
    e ∈ F.holonomyPseudogroup hι.continuous ∧ (U : Set N) ⊆ e.source ∧ MapsTo e U V ∧
      ∀ w ∈ (U : Set N), hc.transitionChain i j l (φ i (ι w)).2 = (φ j (ι (e w))).2
  let S := {d : D | ∃ e, R d e}
  choose f hf using fun d : S ↦ d.property
  refine ⟨range f, forall_mem_range.2 fun d ↦ (hf d).1, countable_range f, ?_⟩
  intro e he z hz
  obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι z)
  obtain ⟨j, hj⟩ := iUnion_eq_univ_iff.mp hc.iUnion_source (ι (e z))
  obtain ⟨l, hl⟩ := hc.exists_transitionChain_of_mem_holonomyPseudogroup hr he hz hi hj
  obtain ⟨W, hW, hinj⟩ :=
    (hc.isFoliationChart j).exists_mem_nhds_injOn_snd_comp hι hr hm hj
  obtain ⟨V, hV, hzV, hVW⟩ := hb.mem_nhds_iff.1 hW
  have hpre := (e.continuousAt hz).preimage_mem_nhds ((hb.isOpen hV).mem_nhds hzV)
  -- Shrink the source so that the chain formula holds throughout and the image stays in V.
  obtain ⟨U, hU, hzU, hsub⟩ := hb.mem_nhds_iff.1
    (inter_mem (e.open_source.mem_nhds hz) (inter_mem hpre hl))
  have heV : MapsTo e U V := fun _ hw ↦ (hsub hw).2.1
  have heqU (w) (hw : w ∈ U) := (hsub hw).2.2.2
  let d : S := ⟨(i, j, l, ⟨U, hU⟩, ⟨V, hV⟩), e, he, fun _ hw ↦ (hsub hw).1, heV, heqU⟩
  obtain ⟨-, hsrc, hmap, heq⟩ := hf d
  refine ⟨f d, mem_range_self _, hsrc hzU, ?_⟩
  filter_upwards [(hb.isOpen hU).mem_nhds hzU] with w hw
  exact hinj (hVW (heV hw)) (hVW (hmap hw)) ((heqU w hw).symm.trans (heq w hw))

namespace IsTransversal

variable [T2Space M] [SigmaCompactSpace M] [FiniteDimensional ℝ E] [I.Boundaryless]

/-- The étale space of germs of the holonomy pseudogroup on a transversal of a Hausdorff
σ-compact finite-dimensional manifold without boundary is second countable. -/
theorem secondCountableTopology_germ_holonomyPseudogroup (hι : F.IsTransversal J m ι)
    (hm : m ≠ 0) : SecondCountableTopology (F.holonomyPseudogroup hι.continuous).Germ := by
  rcases isEmpty_or_nonempty N with h | h
  · have : IsEmpty (F.holonomyPseudogroup hι.continuous).Germ :=
      ⟨fun g ↦ isEmptyElim g.source⟩
    infer_instance
  obtain ⟨z⟩ := h
  have := hι.finiteDimensional hm z
  obtain ⟨α, hα, φ, hc, -⟩ := exists_isGoodFoliationCover F (P := Fin k → ℝ) (Q := G)
    (m := 1) le_rfl (by simpa using F.one_le) (finrank_fin_fun ℝ)
    (hι.finrank_fin_fun_add_eq hm z)
  exact hc.secondCountableTopology_germ_holonomyPseudogroup (by simp) hι hm

/-- **Countable local generation of the holonomy pseudogroup.** There is one countable
family of members such that an open partial homeomorphism belongs to the pseudogroup
exactly when near each source point it agrees with a member defined there. -/
theorem exists_countable_holonomyPseudogroup_iff (hι : F.IsTransversal J m ι) (hm : m ≠ 0) :
    ∃ S : Set (OpenPartialHomeomorph N N), S ⊆ F.holonomyPseudogroup hι.continuous ∧
      S.Countable ∧ ∀ e, e ∈ F.holonomyPseudogroup hι.continuous ↔
        ∀ z ∈ e.source, ∃ f ∈ S, z ∈ f.source ∧ ⇑e =ᶠ[𝓝 z] f := by
  obtain ⟨-, S, hS, hc, hrep⟩ := StructureGroupoid.Germ.secondCountableTopology_iff.1
    (hι.secondCountableTopology_germ_holonomyPseudogroup hm)
  refine ⟨S, hS, hc, fun e ↦ ⟨hrep e, fun h ↦ mem_holonomyPseudogroup_iff_eventuallyEq.2 ?_⟩⟩
  intro z hz
  obtain ⟨f, hf, hzf, hef⟩ := h z hz
  obtain ⟨γ, U, Γ, -, hs⟩ := mem_holonomyPseudogroup_iff.1 (hS hf) z hzf
  exact ⟨γ, U, Γ, f, hs, hef.symm⟩

variable [IsManifold J 1 N]

/-- **A countable family representing the holonomy of paths.** Between interior points of a
transversal the germs of the members of this family are exactly the holonomy germs of leafwise
paths, with the same family working for every pair of points. -/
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
    have := hι.finiteDimensional one_ne_zero z
    have : CompleteSpace G := FiniteDimensional.completeSpace ℝ G
    obtain ⟨α, -, φ, hφ, -⟩ := exists_isGoodFoliationCover F (P := Fin k → ℝ) (Q := G)
      (m := 1) le_rfl (by simpa using F.one_le) (finrank_fin_fun ℝ)
      (hι.finrank_fin_fun_add_eq one_ne_zero z)
    obtain ⟨e, he, hze, hhe⟩ := hφ.exists_mem_holonomyPseudogroup_of_isSliding
      (by simp) hι hs hz hw
    obtain ⟨f, hf, hzf, hef⟩ := (hrep e).1 he z hze
    have hfh := hef.symm.trans (hhe.symm.eventuallyEq_of_mem (e.open_source.mem_nhds hze))
    exact ⟨f, hf, hzf, hfh.self_of_nhds, (Germ.coe_eq.2 hfh).trans heq.symm⟩
  · rintro ⟨e, he, hze, rfl, rfl⟩
    obtain ⟨γ, U, Γ, -, hs⟩ := mem_holonomyPseudogroup_iff.1 (hS he) z hze
    exact ⟨γ, hs.isLeafwisePath_path, hs.path_zero, hs.path_one,
      hs.holonomyGerm_eq F.one_le hι one_ne_zero⟩

/-- At a fixed interior point of a transversal, only countably many holonomy germs occur
even when the other endpoint varies over the whole interior of the transversal. -/
theorem countable_setOf_holonomyGerm (hι : F.IsTransversal J 1 ι) {z : N}
    (hz : J.IsInteriorPoint z) :
    {g : Germ (𝓝 z) N | ∃ w, J.IsInteriorPoint w ∧ ∃ γ, F.IsLeafwisePath γ ∧
      γ 0 = ι z ∧ γ 1 = ι w ∧ F.holonomyGerm ι ι γ z w = g}.Countable := by
  obtain ⟨S, -, hc, hrep⟩ := hι.exists_countable_holonomyGerm_iff
  refine (hc.image fun e ↦ (⇑e : Germ (𝓝 z) N)).mono ?_
  rintro g ⟨w, hw, hg⟩
  obtain ⟨e, he, -, -, h⟩ := (hrep z w hz hw g).1 hg
  exact ⟨e, he, h⟩

end IsTransversal

end TauCeti.Foliation
