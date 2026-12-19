/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.OfPullback
public import TauCeti.AlgebraicGeometry.Stack.Representable
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.ConnectedComponents
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.TwoFiberProduct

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
  equality in `F(T)`, so `x` and `y` are objects of the base change `T ×_F Q` along the point
  of `F` under `x`, and `m` is a morphism there. That base change is equivalent to the stack in
  setoids of an algebraic space, whose fibres are discrete.
* So `Q` is equivalent to the discrete pseudofunctor of the presheaf `G` of connected components
  of its fibres (`CategoryTheory.Pseudofunctor.toConnectedComponents`), which maps to `F`. The
  base changes `T ×_F G` are those of `Q`, so they are algebraic spaces, and hence so is `G`
  (`TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_pullback`).

The base change of a monomorphism along an algebraic space,
`StackInGroupoids.Hom.IsMonomorphism.isRepresentableBySpace_twoFiberProduct`, is the case of
`IsRepresentableBySpaces.isRepresentableBySpace_twoFiberProduct` for a monomorphism, which is
representable by algebraic spaces.

## Main results

* `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.isThin` and
  `TauCeti.AlgebraicGeometry.IsRepresentableBySpace.isGroupoid`: the fibres of a pseudofunctor
  representable by an algebraic space are setoids.
* `TauCeti.AlgebraicGeometry.isRepresentableBySpace_ofPresheaf_iff`: the discrete pseudofunctor
  of a presheaf on schemes is representable by an algebraic space exactly when the presheaf is an
  algebraic space.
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

namespace IsRepresentableBySpace

variable {P : SchPseudofunctor.{u}}

/-- The fibres of a pseudofunctor representable by an algebraic space are thin: they are
equivalent to the discrete fibres of the stack in setoids of an algebraic space. -/
lemma isThin (hP : IsRepresentableBySpace P) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    Quiver.IsThin (P.obj a) := by
  obtain ⟨F, φ, -, hφ⟩ := (isRepresentableBySpace_iff P).1 hP
  have := hφ a
  have hff := (φ.app a).toFunctor.asEquivalence.symm.fullyFaithfulFunctor
  exact fun _ _ ↦ ⟨fun _ _ ↦ hff.map_injective (Subsingleton.elim _ _)⟩

/-- The fibres of a pseudofunctor representable by an algebraic space are groupoids: they are
equivalent to the discrete fibres of the stack in setoids of an algebraic space. -/
lemma isGroupoid (hP : IsRepresentableBySpace P) (a : LocallyDiscrete Scheme.{u}ᵒᵖ) :
    IsGroupoid (P.obj a) := by
  obtain ⟨F, φ, -, hφ⟩ := (isRepresentableBySpace_iff P).1 hP
  have := hφ a
  have hff := (φ.app a).toFunctor.asEquivalence.symm.fullyFaithfulFunctor
  exact ⟨fun m ↦ hff.isIso_of_isIso_map m⟩

end IsRepresentableBySpace

/-- The discrete pseudofunctor of a presheaf on schemes is representable by an algebraic space
exactly when the presheaf is an algebraic space: a strong transformation between discrete
pseudofunctors with equivalence components is induced by an isomorphism of presheaves. -/
theorem isRepresentableBySpace_ofPresheaf_iff (F : SchemePresheaf.{u}) :
    IsRepresentableBySpace (ofPresheaf.{u + 1} F) ↔ Spaces.IsAlgebraicSpace F := by
  refine ⟨fun h ↦ ?_, fun hF ↦ isRepresentableBySpace_ofSheaf ⟨F, hF.isSheaf⟩ hF⟩
  obtain ⟨G, φ, hG, hφ⟩ := (isRepresentableBySpace_iff _).1 h
  obtain ⟨β, rfl⟩ := Pseudofunctor.exists_eq_ofPresheafMap φ
  have (T : Scheme.{u}ᵒᵖ) : IsIso (β.app T) :=
    have : ((ofPresheafMap.{u + 1} β).app (.mk T)).toFunctor.IsEquivalence := hφ (.mk T)
    (isIso_iff_bijective _).2 (Pseudofunctor.bijective_app_of_isEquivalence_ofPresheafMap_app β _)
  have : IsIso β := NatIso.isIso_of_isIso_app β
  exact hG.of_iso (asIso β)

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
  ⟨⟨⟨𝟙 T⟩⟩, z, ofPresheaf.isoMk (X := op T)
    ((by simp [yonedaEquiv_symm_app_apply] : (yonedaEquiv.symm s).app (op T) (𝟙 T) = s).trans
      hz.symm)⟩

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
  have := hB.isGroupoid (.mk (op T))
  let lift (m' : x ⟶ y) : basePoint q x rfl ⟶ basePoint q y hy :=
    ⟨𝟙 _, m', Subsingleton.elim _ _⟩
  refine ⟨fun m' ↦ congrArg CategoricalPullback.Hom.snd (Subsingleton.elim (lift m') (lift m)),
    ⟨(inv (lift m)).snd, ?_, ?_⟩⟩
  · exact congrArg CategoricalPullback.Hom.snd (IsIso.hom_inv_id (lift m))
  · exact congrArg CategoricalPullback.Hom.snd (IsIso.inv_hom_id (lift m))

/-- When the base changes of `q : Q ⟶ ofPresheaf F` along the points of `F` are representable by
algebraic spaces, the connected components of each fibre of `Q` form a `u`-small set: each is
the component of an object of the base change along a point of `F`, and those have
representatives in algebraic spaces. -/
private lemma small_connectedComponents
    (hq : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ F),
      IsRepresentableBySpace (twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} t) q))
    (U : Scheme.{u}ᵒᵖ) : Small.{u} (CategoryTheory.ConnectedComponents (Q.obj (.mk U))) := by
  obtain ⟨T⟩ := U
  have key (s : F.obj (op T)) : ∃ (G : Sheaf Scheme.fppfTopology.{u} (Type u))
      (φ : (StackInGroupoids.ofSheaf G).toSchPseudofunctor ⟶
        twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} (yonedaEquiv.symm s)) q),
      ∀ S, (φ.app S).toFunctor.IsEquivalence := by
    obtain ⟨G, φ, -, hφ⟩ := (isRepresentableBySpace_iff _).1 (hq (yonedaEquiv.symm s))
    exact ⟨G, φ, hφ⟩
  choose G φ hφ using key
  refine small_of_surjective (f := fun p : Σ s, (G s).obj.obj (op T) ↦
      CategoryTheory.ConnectedComponents.mk
        (((φ p.1).app (.mk (op T))).toFunctor.obj ⟨⟨p.2⟩⟩).snd) fun c ↦ ?_
  obtain ⟨x, rfl⟩ := _root_.Quotient.exists_rep c
  set s := ofPresheaf.objEquiv _ ((q.app _).toFunctor.obj x)
  have := hφ s (.mk (op T))
  let Φ := ((φ s).app (.mk (op T))).toFunctor
  exact ⟨⟨s, (Φ.objPreimage (basePoint q x rfl)).down.as⟩, _root_.Quotient.sound
    (Zigzag.of_hom (Φ.objObjPreimageIso (basePoint q x rfl)).hom.snd)⟩

end OfPresheaf

namespace IsRepresentableBySpaces

/-- A pseudofunctor `Q` with a morphism representable by algebraic spaces to the stack in
setoids of an algebraic space `F` is representable by an algebraic space. -/
private lemma isRepresentableBySpace_of_ofSheaf {F : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (hF : Spaces.IsAlgebraicSpace F.obj) {Q : SchPseudofunctor.{u}}
    {q : Q ⟶ (StackInGroupoids.ofSheaf F).toSchPseudofunctor} (hq : IsRepresentableBySpaces q) :
    IsRepresentableBySpace Q := by
  -- The stack of a scheme `T` is the discrete pseudofunctor of `yoneda.obj T`, and that of `F`
  -- the discrete pseudofunctor of `F.obj` (`StackInGroupoids.ofSheaf_toSchPseudofunctor`), so
  -- `ofPresheafMap t` is a morphism from the stack of `T` to that of `F`.
  have hq' : ∀ ⦃T : Scheme.{u}⦄ (t : yoneda.obj T ⟶ F.obj),
      IsRepresentableBySpace (twoFiberProduct.{u + 1, u} (ofPresheafMap.{u + 1} t) q) :=
    fun _ t ↦ (isRepresentableBySpaces_iff q).1 hq (ofPresheafMap.{u + 1} t)
  -- The fibres of `Q` are setoids, with `u`-small sets of connected components.
  have (a : LocallyDiscrete Scheme.{u}ᵒᵖ) : Quiver.IsThin (Q.obj a) := fun _ _ ↦
    ⟨fun _ m ↦ (eq_and_isIso_of_base_change hq' m).1 _⟩
  have (a : LocallyDiscrete Scheme.{u}ᵒᵖ) : IsGroupoid (Q.obj a) :=
    ⟨fun m ↦ (eq_and_isIso_of_base_change hq' m).2⟩
  have : FunctorToTypes.Small.{u} (Pseudofunctor.connectedComponents Q) :=
    small_connectedComponents hq'
  -- `Q` is equivalent, through `ψ`, to the discrete pseudofunctor of a presheaf `G` over `F`.
  let ψ := Pseudofunctor.toConnectedComponents.{u + 1} Q
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      (ψ.equivalenceOfIsEquivalence.inv.app S).toFunctor.IsEquivalence := by
    rw [Pseudofunctor.StrongTrans.equivalenceOfIsEquivalence_inv_app, Functor.toCatHom_toFunctor]
    infer_instance
  obtain ⟨α, hα⟩ := Pseudofunctor.exists_eq_ofPresheafMap (ψ.equivalenceOfIsEquivalence.inv ≫ q)
  -- The base change of `G` along a point `t` of `F` is that of `Q`.
  have hG :
      Spaces.IsAlgebraicSpace (FunctorToTypes.shrink.{u} (Pseudofunctor.connectedComponents Q)) :=
    Spaces.IsAlgebraicSpace.of_pullback α hF fun T t ↦ by
      refine (isRepresentableBySpace_ofPresheaf_iff _).1 ?_
      let e := Pseudofunctor.ofPresheafMapCompIsoOfEq.{u + 1} (pullback.condition (f := t) (g := α))
      have := twoFiberProduct.isEquivalence_lift_ofPresheafMap_app e (IsPullback.of_hasPullback t α)
      rw [isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.lift _ _ _ _ e), ← hα]
      exact (isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.mapRight.{u + 1, u}
        (ofPresheafMap.{u + 1} t) ψ.equivalenceOfIsEquivalence.inv (Iso.refl _))).2 (hq' t)
  exact (isRepresentableBySpace_iff_of_isEquivalence ψ).2
    (isRepresentableBySpace_ofSheaf ⟨_, hG.isSheaf⟩ hG)

/-- **The source of a morphism representable by algebraic spaces over an algebraic space.** If
`q : Q ⟶ P` is representable by algebraic spaces and `P` is representable by an algebraic space,
then `Q` is representable by an algebraic space. -/
theorem isRepresentableBySpace {P Q : SchPseudofunctor.{u}} {q : Q ⟶ P}
    (hq : IsRepresentableBySpaces q) (hP : IsRepresentableBySpace P) :
    IsRepresentableBySpace Q := by
  obtain ⟨F, ψ, hF, hψ⟩ := (isRepresentableBySpace_iff P).1 hP
  have := hψ
  -- `Q` is equivalent to its base change along `ψ`, which lies over the algebraic space `F`.
  rw [← isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.snd.{u + 1, u} ψ q)]
  exact isRepresentableBySpace_of_ofSheaf hF (hq.baseChange ψ)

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
