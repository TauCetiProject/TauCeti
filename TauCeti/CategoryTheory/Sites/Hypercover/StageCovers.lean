/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Sites.Continuous
public import TauCeti.CategoryTheory.Sites.Hypercover.One

/-!
# Checking sheaves on a system of stages

Let `F i : C i ⥤ D` be a family of functors from sites `(C i, J i)` to a site `(D, K)`. Suppose
that every `K`-covering sieve of `X` is refined by the image of a `J i`-`1`-hypercover of some
`U` that `F i` preserves, after identifying `(F i).obj U` with `X` by an isomorphism. Then a
presheaf `P` on `D` is a `K`-sheaf as soon as every restriction `(F i).op ⋙ P` is a `J i`-sheaf.
This is a sufficient criterion, not an equivalence.

When the refining covering family has pairwise pullbacks at its stage, its Čech `1`-hypercover
supplies the degree-one terms, so it is enough to descend degree-zero covering families whose
Čech `1`-hypercovers are preserved.

## Main results

* `CategoryTheory.GrothendieckTopology.isSheaf_of_stageOneHypercovers`: the criterion for
  refining stage `1`-hypercovers.
* `CategoryTheory.GrothendieckTopology.isSheaf_of_stageCovers`: the criterion for refining stage
  covering families with pairwise pullbacks.

## Implementation notes

The proof adapts Mathlib's generating-family criterion `OneHypercoverFamily.isSheaf_iff` and its
mapped multifork comparison `PreOneHypercover.isLimitMapMultiforkEquiv`, which Mathlib uses for
`Functor.op_comp_isSheaf_of_preservesOneHypercovers`.

## References

* [Stacks Project, Lemma 7.18.3](https://stacks.math.columbia.edu/tag/0A35)
-/

public section

open CategoryTheory Limits Opposite

namespace CategoryTheory.GrothendieckTopology

universe w v u v' u'

variable {S : Type*} {C : S → Type u} [∀ i, Category.{v} (C i)]
  {D : Type u'} [Category.{v'} D] {A : Type*} [Category* A]
  (K : GrothendieckTopology D) (J : ∀ i, GrothendieckTopology (C i)) (F : ∀ i, C i ⥤ D)
  (P : Dᵒᵖ ⥤ A)

/-- Suppose that for every `K`-covering sieve `R` of `X` there are a stage `i`, an object `U` of
`C i`, an isomorphism `e : (F i).obj U ≅ X` and a `J i`-`1`-hypercover `E` of `U` that `F i`
sends to a `K`-`1`-hypercover, such that the degree-zero sieve of the image of `E` lies in the
pullback of `R` along `e.hom`. If every restriction `(F i).op ⋙ P` is a `J i`-sheaf, then `P` is
a `K`-sheaf. -/
theorem isSheaf_of_stageOneHypercovers
    (covers : ∀ ⦃X : D⦄ (R : Sieve X), R ∈ K X →
      ∃ (i : S) (U : C i) (e : (F i).obj U ≅ X) (E : (J i).OneHypercover.{w} U),
        E.IsPreservedBy (F i) K ∧ (E.toPreOneHypercover.map (F i)).sieve₀ ≤ R.pullback e.hom)
    (sheaves : ∀ i, Presheaf.IsSheaf (J i) ((F i).op ⋙ P)) :
    Presheaf.IsSheaf K P := by
  -- Apply Mathlib's generating-family criterion `OneHypercoverFamily.isSheaf_iff` to the images
  -- of the stage hypercovers, pushed forward along `e`. Their sheaf multiforks are limits by
  -- `PreOneHypercover.isLimitMultiforkPushforwardEquiv` and the mapped multifork comparison
  -- `PreOneHypercover.isLimitMapMultiforkEquiv`, used in the direction opposite to
  -- `Functor.op_comp_isSheaf_of_preservesOneHypercovers`.
  let H : K.OneHypercoverFamily.{w} := fun {X} E ↦
    ∃ (i : S) (U : C i) (e : (F i).obj U ≅ X) (E₀ : (J i).OneHypercover.{w} U)
      (_ : E₀.IsPreservedBy (F i) K), E = (E₀.map (F i) K).pushforwardOfIso e
  have : H.IsGenerating := ⟨fun R hR ↦ by
    obtain ⟨i, U, e, E, h, hR'⟩ := covers R hR
    refine ⟨(E.map (F i) K).pushforwardOfIso e, ⟨i, U, e, E, h, rfl⟩, ?_⟩
    rw [OneHypercover.pushforwardOfIso_toPreOneHypercover, OneHypercover.map_toPreOneHypercover,
      PreOneHypercover.pushforward_toPreZeroHypercover, PreZeroHypercover.sieve₀_pushforward_hom]
    simpa only [← Sieve.pullback_comp, e.inv_hom_id, Sieve.pullback_id] using
      Sieve.pullback_monotone e.inv hR'⟩
  refine (H.isSheaf_iff P).2 ?_
  rintro X _ ⟨i, U, e, E, h, rfl⟩
  rw [OneHypercover.pushforwardOfIso_toPreOneHypercover, OneHypercover.map_toPreOneHypercover]
  exact ⟨(PreOneHypercover.isLimitMultiforkPushforwardEquiv _ e P).symm
    ((E.toPreOneHypercover.isLimitMapMultiforkEquiv (F i) P).symm
      (E.isLimitMultifork ⟨_, sheaves i⟩))⟩

/-- Suppose that for every `K`-covering sieve `R` of `X` there are a stage `i`, an object `U` of
`C i`, an isomorphism `e : (F i).obj U ≅ X` and a `J i`-covering family `E` of `U` with pairwise
pullbacks, such that `F i` preserves the Čech `1`-hypercover `E.toOneHypercover hE` and the
image of `E` refines `R` after identifying `(F i).obj U` with `X` along `e`. If every restriction
`(F i).op ⋙ P` is a `J i`-sheaf, then `P` is a `K`-sheaf. The covering families need not be
finite.

This specializes `isSheaf_of_stageOneHypercovers` to the Čech `1`-hypercovers built by
`PreZeroHypercover.toOneHypercover`, as in the finite affine étale hypercovers of
`AlgebraicGeometry.Scheme.AffineEtale.finiteOneHypercoverFamily`. -/
theorem isSheaf_of_stageCovers
    (covers : ∀ ⦃X : D⦄ (R : Sieve X), R ∈ K X →
      ∃ (i : S) (U : C i) (e : (F i).obj U ≅ X) (E : PreZeroHypercover.{w} U)
        (_ : E.HasPullbacks) (hE : E.sieve₀ ∈ J i U),
        (E.toOneHypercover hE).IsPreservedBy (F i) K ∧ (E.map (F i)).sieve₀ ≤ R.pullback e.hom)
    (sheaves : ∀ i, Presheaf.IsSheaf (J i) ((F i).op ⋙ P)) :
    Presheaf.IsSheaf K P := by
  refine K.isSheaf_of_stageOneHypercovers J F P (fun X R hR ↦ ?_) sheaves
  obtain ⟨i, U, e, E, _, hE, h, hE'⟩ := covers R hR
  refine ⟨i, U, e, E.toOneHypercover hE, h, ?_⟩
  -- The Čech `1`-hypercover has the same degree-zero family as `E`.
  rwa [PreZeroHypercover.toOneHypercover_toPreOneHypercover,
    PreOneHypercover.map_toPreZeroHypercover,
    PreZeroHypercover.toPreOneHypercover_toPreZeroHypercover]

end CategoryTheory.GrothendieckTopology
