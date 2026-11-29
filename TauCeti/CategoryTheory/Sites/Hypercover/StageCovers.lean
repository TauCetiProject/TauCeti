/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
import TauCeti.CategoryTheory.Sites.Hypercover.One

/-!
# Checking sheaves on a system of stages

If covering sieves on a target site refine by images of stage coverings, then
the sheaf property can be checked after restriction to the stages. Pullbacks
provide the degree-one terms of the covering diagrams.

* [Stacks Project, Lemma 7.18.3](https://stacks.math.columbia.edu/tag/0A35)
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.Presheaf

universe w v u v' u'

variable {S : Type*} {C : S → Type u} [∀ i, Category.{v} (C i)]
  {D : Type u'} [Category.{v'} D] {A : Type*} [Category* A]
  (K : GrothendieckTopology D) (J : ∀ i, GrothendieckTopology (C i)) (F : ∀ i, C i ⥤ D)
  (P : Dᵒᵖ ⥤ A)

/-- If every covering can be refined by a stage 1-hypercover, and the presheaf restricts
to a sheaf on every stage, then it is a sheaf on the target site. -/
theorem isSheaf_of_stageOneHypercovers
    (covers : ∀ ⦃X : D⦄ (R : Sieve X), R ∈ K X →
      ∃ (i : S) (U : C i) (e : (F i).obj U ≅ X) (E : (J i).OneHypercover.{w} U),
        E.IsPreservedBy (F i) K ∧ (E.toPreOneHypercover.map (F i)).sieve₀ ≤ R.pullback e.hom)
    (sheaves : ∀ i, Presheaf.IsSheaf (J i) ((F i).op ⋙ P)) :
    Presheaf.IsSheaf K P := by
  let H : K.OneHypercoverFamily.{w} := fun {X} E ↦
    ∃ (i : S) (U : C i) (e : (F i).obj U ≅ X) (E₀ : (J i).OneHypercover.{w} U)
      (h : E₀.IsPreservedBy (F i) K), E = (E₀.map (F i) K).postcomposeIso e
  have : H.IsGenerating := ⟨fun R hR ↦ by
    obtain ⟨i, U, e, E, h, hR'⟩ := covers R hR
    refine ⟨(E.map (F i) K).postcomposeIso e, ⟨i, U, e, E, h, rfl⟩, ?_⟩
    rw [GrothendieckTopology.OneHypercover.postcomposeIso_sieve₀]
    intro W g hg
    have hh := hR' (g ≫ e.inv) hg
    simpa [Sieve.pullback] using hh⟩
  refine (H.isSheaf_iff P).2 ?_
  rintro X _ ⟨i, U, e, E, h, rfl⟩
  exact ⟨(E.map (F i) K).isLimitMultiforkPostcomposeIso e P
    ((E.toPreOneHypercover.isLimitMapMultiforkEquiv (F i) P).symm
      (E.isLimitMultifork ⟨_, sheaves i⟩))⟩

/-- When stages have pullbacks and the transition to the target preserves 1-hypercovers,
it is enough to descend the covering families. In particular this applies when covering
sieves have finite covering refinements from the stages. -/
theorem isSheaf_of_stageCovers [∀ i, HasPullbacks (C i)]
    [∀ i, (F i).PreservesOneHypercovers.{w} (J i) K]
    (covers : ∀ ⦃X : D⦄ (R : Sieve X), R ∈ K X →
      ∃ (i : S) (U : C i) (e : (F i).obj U ≅ X) (E : PreZeroHypercover.{w} U),
        E.sieve₀ ∈ J i U ∧ (E.map (F i)).sieve₀ ≤ R.pullback e.hom)
    (sheaves : ∀ i, Presheaf.IsSheaf (J i) ((F i).op ⋙ P)) :
    Presheaf.IsSheaf K P := by
  apply isSheaf_of_stageOneHypercovers K J F P _ sheaves
  intro X R hR
  obtain ⟨i, U, e, E, hE, hE'⟩ := covers R hR
  let E₁ : (J i).OneHypercover.{w} U := .mk' E.toPreOneHypercover hE (by
    intro i₁ i₂
    rw [sieve₁'_toPreOneHypercover_eq_top E i₁ i₂]
    exact (J i).top_mem _)
  exact ⟨i, U, e, E₁, inferInstanceAs ((E₁).IsPreservedBy (F i) K), hE'⟩

end CategoryTheory.Presheaf
