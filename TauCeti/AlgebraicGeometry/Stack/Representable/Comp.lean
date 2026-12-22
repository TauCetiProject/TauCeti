/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.OfPullback
public import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
public import TauCeti.CategoryTheory.Sites.Descent.RelativeGerbe.Base

/-!
# Composites of morphisms representable by algebraic spaces

A composite of morphisms of pseudofunctors on schemes that are representable by algebraic spaces
is representable by algebraic spaces (Stacks, Lemma 94.9.9 (0301)). For `f : X ⟶ Y`,
`g : Y ⟶ Z` and a scheme `T` over `Z`, the 2-fibre product `T ×_Z X` is `(T ×_Z Y) ×_Y X` by
the pasting law, and `T ×_Z Y` is representable by an algebraic space. So the content is the
base change of a morphism representable by algebraic spaces along a morphism from a pseudofunctor
representable by an algebraic space (Stacks, Lemma 94.9.8 (0300)).

That statement is proved in the form: if `q : Q ⟶ P` is representable by algebraic spaces and `P`
is representable by an algebraic space, so is `Q`. Replacing `P` by an equivalent stack in setoids
of an algebraic space `F`, the proof needs no quotient by an étale equivalence relation and no
bootstrap theorem.

* The fibres of `Q` are setoids. A morphism `m : x ⟶ y` over a scheme `T` lies over an
  equality in `F(T)`. Along the point of `F` under `x`, both objects lift to the base change
  `T ×_F Q` using the identity of `T` and the equality of their images. The morphism `m` lifts
  with identity first component. That base change is equivalent to the stack in setoids of an
  algebraic space, whose fibres are discrete.
* So `Q` is equivalent to the discrete pseudofunctor of the presheaf `G` of isomorphism classes
  of its fibres (`CategoryTheory.Pseudofunctor.toModuliPresheaf`), which maps to `F`. The
  base changes `T ×_F G` are those of `Q`, so they are algebraic spaces, and hence so is `G`
  (`TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_pullback`).

## Main results

* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.isRepresentableBySpace`: the source of a
  morphism representable by algebraic spaces to a pseudofunctor representable by an algebraic
  space is representable by an algebraic space.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.isRepresentableBySpace_twoFiberProduct`: the
  base change of a morphism representable by algebraic spaces along a morphism from a
  pseudofunctor representable by an algebraic space is representable by an algebraic space.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.comp`: a composite of morphisms
  representable by algebraic spaces is representable by algebraic spaces.

## References

* [Stacks Project, Lemma 94.9.8](https://stacks.math.columbia.edu/tag/0300)
* [Stacks Project, Lemma 94.9.9](https://stacks.math.columbia.edu/tag/0301)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack
open CategoryTheory.Pseudofunctor (ofPresheaf ofPresheafMap)

universe u

section OfPresheaf

variable {F : SchemePresheaf.{u}} {Q : SchPseudofunctor.{u}} {q : Q ⟶ ofPresheaf.{u + 1} F}

variable (q) in
/-- The object of the base change `T ×_F Q` of `q` along the point `s` of `F` over `T` given by
an object `z` of `Q` over `T` lying over `s`, with the identity of `T` as first component. -/
private def basePoint {T : Scheme.{u}}
    (z : Q.obj (.mk (op T))) {s : F.obj (op T)}
    (hz : ofPresheaf.objEquiv _ ((q.app _).toFunctor.obj z) = s) :
    (twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} (yonedaEquiv.symm s)) q).obj
      (.mk (op T)) :=
  ⟨(ofPresheaf.objEquiv (op T)).symm (𝟙 T), z, ofPresheaf.isoMk (X := op T) (by
    rw [ofPresheaf.objEquiv_ofPresheafMap_app_toFunctor_obj, Equiv.apply_symm_apply, hz]
    simp [yonedaEquiv_symm_app_apply])⟩

/-- When the base changes of `q : Q ⟶ ofPresheaf F` along the points of `F` are representable by
algebraic spaces, a morphism `m` in a fibre of `Q` is the only one between its ends and is
invertible: it is a morphism between objects of such a base change, whose fibres are setoids. -/
private lemma eq_and_isIso_of_base_change
    (hq : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ F),
      IsRepresentableBySpace (twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} t) q))
    {T : Scheme.{u}} {x y : Q.obj (.mk (op T))} (m : x ⟶ y) :
    (∀ m' : x ⟶ y, m' = m) ∧ IsIso m := by
  have hy := (ofPresheaf.eq_of_hom (X := op T) ((q.app _).toFunctor.map m)).symm
  have hB := hq (yonedaEquiv.symm (ofPresheaf.objEquiv _ ((q.app _).toFunctor.obj x)))
  have := hB.isThin (.mk (op T))
  have hgroup := hB.isGroupoid (.mk (op T))
  let lift (m' : x ⟶ y) : basePoint q x rfl ⟶ basePoint q y hy :=
    ⟨𝟙 _, m', Subsingleton.elim _ _⟩
  exact ⟨fun m' ↦ congrArg CategoricalPullback.Hom.snd (Subsingleton.elim (lift m') (lift m)),
    ((CategoricalPullback.isIso_iff _ _ (lift m)).1 (hgroup.all_isIso (lift m))).2⟩

/-- When the base changes of `q : Q ⟶ ofPresheaf F` along the points of `F` are representable by
algebraic spaces, the isomorphism classes of each fibre of `Q` form a `u`-small set: each is
the class of an object of the base change along a point of `F`, and those have
representatives in algebraic spaces. -/
private lemma small_moduliFunctor
    (hq : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ F),
      IsRepresentableBySpace (twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} t) q))
    (U : Scheme.{u}ᵒᵖ) : Small.{u} (Q.moduliFunctor.obj U) := by
  obtain ⟨T⟩ := U
  have key (s : F.obj (op T)) : ∃ (G : Sheaf Scheme.fppfTopology.{u} (Type u))
      (φ : (StackInGroupoids.ofSheaf G).toSchPseudofunctor ⟶
        twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} (yonedaEquiv.symm s)) q),
      ∀ S, (φ.app S).toFunctor.IsEquivalence := by
    obtain ⟨G, φ, -, hφ⟩ := (isRepresentableBySpace_iff _).1 (hq (yonedaEquiv.symm s))
    exact ⟨G, φ, hφ⟩
  choose G φ hφ using key
  refine small_of_surjective (f := fun p : Σ s, (G s).obj.obj (op T) ↦
      Q.moduliClass
        (((φ p.1).app (.mk (op T))).toFunctor.obj
          ((StackInGroupoids.ofSheaf.objEquiv (G p.1) T).symm p.2)).snd) fun c ↦ ?_
  obtain ⟨x, rfl⟩ := Q.moduliClass_surjective (op T) c
  set s := ofPresheaf.objEquiv _ ((q.app _).toFunctor.obj x)
  have := hφ s (.mk (op T))
  let Φ := ((φ s).app (.mk (op T))).toFunctor
  refine ⟨⟨s, StackInGroupoids.ofSheaf.objEquiv (G s) T
    (Φ.objPreimage (basePoint q x rfl))⟩, ?_⟩
  refine (congrArg (fun z ↦ Q.moduliClass (Φ.obj z).snd)
    (Equiv.symm_apply_apply (StackInGroupoids.ofSheaf.objEquiv (G s) T) _)).trans ?_
  exact (Q.moduliClass_eq_iff).2 ⟨(CategoricalPullback.π₂ _ _).mapIso
    (Φ.objObjPreimageIso (basePoint q x rfl))⟩

end OfPresheaf

namespace IsRepresentableBySpaces

/-- A pseudofunctor `Q` with a morphism representable by algebraic spaces to the stack in
setoids of an algebraic space `F` is representable by an algebraic space. -/
private lemma isRepresentableBySpace_of_ofPresheaf {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) {Q : SchPseudofunctor.{u}}
    {q : Q ⟶ ofPresheaf.{u + 1} F} (hq : IsRepresentableBySpaces q) :
    IsRepresentableBySpace Q := by
  -- The stack of a scheme T is the discrete pseudofunctor of yoneda.obj T.
  have hq' : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ F),
      IsRepresentableBySpace (twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} t) q) :=
    fun _ t ↦ (isRepresentableBySpaces_iff q).1 hq (ofPresheafMap.{u + 1} t)
  -- The fibres of `Q` are setoids, with `u`-small sets of isomorphism classes.
  have (a : LocallyDiscrete Scheme.{u}ᵒᵖ) : Quiver.IsThin (Q.obj a) := fun _ _ ↦
    ⟨fun _ m ↦ (eq_and_isIso_of_base_change hq' m).1 _⟩
  have (a : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsGroupoid (Q.obj a) :=
    ⟨fun m ↦ (eq_and_isIso_of_base_change hq' m).2⟩
  have : FunctorToTypes.Small.{u} Q.moduliFunctor :=
    small_moduliFunctor hq'
  -- `Q` is equivalent, through `ψ`, to the discrete pseudofunctor of a presheaf `G` over `F`.
  let ψ := Pseudofunctor.toModuliPresheaf.{u + 1} Q
  obtain ⟨α, ⟨eα⟩⟩ := q.existsUnique_comp_toModuliPresheaf.exists
  have hαrep : IsRepresentableBySpaces (ofPresheafMap.{u + 1} α) :=
    (isRepresentableBySpaces_iff_of_sourceEquiv ψ eα.symm).1 hq
  -- The base change of G along a point t of F is that of Q.
  have hG :
      Spaces.IsAlgebraicSpace (FunctorToTypes.shrink.{u} Q.moduliFunctor) :=
    Spaces.IsAlgebraicSpace.of_pullback α hF fun T t ↦ by
      refine (isRepresentableBySpace_ofPresheaf_iff _).1 ?_
      let e := Pseudofunctor.ofPresheafMapCompIsoOfEq.{u + 1} (pullback.condition (f := t) (g := α))
      have := twoFiberProduct.isEquivalence_lift_ofPresheafMap_app e (IsPullback.of_hasPullback t α)
      rw [isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.lift _ _ _ _ e)]
      exact (isRepresentableBySpaces_iff _).1 hαrep (ofPresheafMap.{u + 1} t)
  exact (isRepresentableBySpace_iff_of_isEquivalence ψ).2
    ((isRepresentableBySpace_ofPresheaf_iff _).2 hG)

/-- **The source of a morphism representable by algebraic spaces over an algebraic space.** If
`q : Q ⟶ P` is representable by algebraic spaces and `P` is representable by an algebraic space,
then `Q` is representable by an algebraic space. -/
theorem isRepresentableBySpace {P Q : SchPseudofunctor.{u}} {q : Q ⟶ P}
    (hq : IsRepresentableBySpaces q) (hP : IsRepresentableBySpace P) :
    IsRepresentableBySpace Q := by
  obtain ⟨F, ψ, hF, hψ⟩ := (isRepresentableBySpace_iff P).1 hP
  have h' : ∃ (ψ : (StackInGroupoids.ofSheaf F).toSchPseudofunctor ⟶ P),
      ∀ S, (ψ.app S).toFunctor.IsEquivalence := ⟨ψ, hψ⟩
  rw [StackInGroupoids.ofSheaf_toSchPseudofunctor] at h'
  obtain ⟨ψ, hψ⟩ := h'
  have := hψ
  -- `Q` is equivalent to its base change along `ψ`, which lies over the algebraic space `F`.
  rw [← isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.snd.{u + 1, u} ψ q)]
  exact isRepresentableBySpace_of_ofPresheaf hF (hq.baseChange ψ)

/-- **Base change along an algebraic space** (Stacks, Lemma 94.9.8 (0300)). For a morphism
`f : X ⟶ Y` representable by algebraic spaces and a morphism `w : P ⟶ Y` from a pseudofunctor
representable by an algebraic space, the 2-fibre product `P ×_Y X` is representable by an
algebraic space. -/
@[stacks 0300]
theorem isRepresentableBySpace_twoFiberProduct {X Y P : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (hf : IsRepresentableBySpaces f) (hP : IsRepresentableBySpace P) (w : P ⟶ Y) :
    IsRepresentableBySpace (twoFiberProduct.{u + 1, u} w f) :=
  (hf.baseChange w).isRepresentableBySpace hP

/-- **Composites of morphisms representable by algebraic spaces** (Stacks, Lemma 94.9.9 (0301)).
If `f : X ⟶ Y` and `g : Y ⟶ Z` are representable by algebraic spaces, so is `f ≫ g`: for a
scheme `T` over `Z`, the 2-fibre product `T ×_Z X` is `(Y ×_Z T) ×_Y X`, the base change of `f`
along the algebraic space `Y ×_Z T`. -/
@[stacks 0301]
theorem comp {X Y Z : SchPseudofunctor.{u}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : IsRepresentableBySpaces f) (hg : IsRepresentableBySpaces g) :
    IsRepresentableBySpaces (f ≫ g) := (isRepresentableBySpaces_iff _).2 fun T t ↦ by
  rw [isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} t _),
    ← isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g t f),
    ← isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} _ f)]
  exact hf.isRepresentableBySpace_twoFiberProduct
    ((isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} t g)).1
      ((isRepresentableBySpaces_iff g).1 hg t)) _

end IsRepresentableBySpaces

end TauCeti.AlgebraicGeometry
