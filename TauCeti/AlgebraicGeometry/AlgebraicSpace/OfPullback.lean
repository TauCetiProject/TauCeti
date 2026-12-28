/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.CategoryTheory.Sites.IsSheafFor

/-!
# Presheaves over an algebraic space with algebraic-space base changes

Let `α : G ⟶ F` be a morphism of presheaves on schemes, where `F` is an algebraic space and the
base change `T ×_F G` of `α` along every morphism `h_T ⟶ F` from a scheme is an algebraic space.
Then `G` is an algebraic space. The three conditions of `Spaces.IsAlgebraicSpace` are checked
separately, with no quotient by an étale equivalence relation.

* `G` is an fppf sheaf because `F` and the base changes are
  (`CategoryTheory.NatTrans.isSheaf_of_isSheaf_pullback`).
* A morphism `x : h_U ⟶ G` from a scheme factors as the section `h_U ⟶ U ×_F G` of the base
  change along `x ≫ α`, which is representable because the base change has representable
  diagonal, followed by the projection `U ×_F G ⟶ G`, a base change of `x ≫ α`, which is
  representable because `F` has representable diagonal.
* For an étale atlas `h_U ⟶ F`, an étale atlas of `U ×_F G` followed by the projection
  `U ×_F G ⟶ G`, a base change of the atlas of `F`, is an étale atlas of `G`
  (`TauCeti.AlgebraicGeometry.Spaces.EtaleAtlas.comp_of_isPullback`).

This is how the 2-fibre product of a morphism of stacks representable by algebraic spaces with a
morphism from an algebraic space is recognised as an algebraic space.

## Main results

* `TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_pullback`: a presheaf on schemes over an
  algebraic space whose base changes along morphisms from schemes are algebraic spaces is an
  algebraic space (Stacks, Lemma 80.3.6 (02YS)).

## References

* [Stacks Project, Lemma 80.3.6](https://stacks.math.columbia.edu/tag/02YS)
-/

public section

open CategoryTheory Limits MorphismProperty

namespace TauCeti.AlgebraicGeometry.Spaces

open _root_.AlgebraicGeometry

universe u

/-- **Presheaves over an algebraic space with algebraic-space base changes.** Let `α : G ⟶ F` be
a morphism of presheaves on schemes, with `F` an algebraic space. If the base change of `α` along
every morphism `h_T ⟶ F` from a scheme is an algebraic space, then `G` is an algebraic space
(Stacks, Lemma 80.3.6 (02YS)). -/
@[stacks 02YS]
theorem IsAlgebraicSpace.of_pullback {G F : SchemePresheaf.{u}} (α : G ⟶ F)
    (hF : IsAlgebraicSpace F)
    (h : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ F), IsAlgebraicSpace (pullback t α)) :
    IsAlgebraicSpace G where
  isSheaf := by
    rw [isSheaf_iff_isSheaf_of_type]
    refine α.isSheaf_of_isSheaf_pullback
      ((isSheaf_iff_isSheaf_of_type _ _).1 hF.isSheaf) fun T t ↦ ?_
    let e := (shrinkYonedaIsoYoneda (C := Scheme.{u})).app T
    let t' := e.inv ≫ t
    have hP : IsPullback (pullback.fst t' α ≫ e.inv) (pullback.snd t' α) t α :=
      (IsPullback.of_hasPullback t' α).of_iso (Iso.refl _) e.symm (Iso.refl _) (Iso.refl _)
        (by simp) (by simp) (by simp [t']) (by simp)
    exact Presieve.isSheaf_iso _ hP.isoPullback
      ((isSheaf_iff_isSheaf_of_type _ _).1 (h t').isSheaf)
  representableDiagonal := representableDiagonal_iff.2 fun U x ↦ by
    -- `x` is the section of the base change along `x ≫ α`, followed by its projection to `G`.
    have hx : pullback.lift (𝟙 _) x (Category.id_comp _) ≫ pullback.snd (x ≫ α) α = x :=
      pullback.lift_snd _ _ _
    rw [← hx]
    exact comp_mem _ _ _
      ((h (x ≫ α)).representableDiagonal.relativelyRepresentable _)
      (MorphismProperty.pullback_snd _ _ (hF.representableDiagonal.relativelyRepresentable _))
  exists_etaleAtlas := by
    obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
    obtain ⟨W, b, hb⟩ := (h a).exists_etaleAtlas
    -- The projection `U ×_F G ⟶ G` is a base change of the atlas `a`.
    exact ⟨W, b ≫ pullback.snd a α,
      hb.comp_of_isPullback ha.etale ha.surjective (IsPullback.of_hasPullback a α)⟩

end TauCeti.AlgebraicGeometry.Spaces
