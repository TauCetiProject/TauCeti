/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AlgebraicSpace.OfMono
public import TauCeti.AlgebraicGeometry.Stack.Monomorphism
public import TauCeti.AlgebraicGeometry.Stack.Representable.EssImage
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.EssImage

/-!
# Composites of monomorphisms of stacks in groupoids

A composite of monomorphisms of stacks in groupoids is a monomorphism (Stacks, Lemma 100.8.3
(04ZY)). Full faithfulness on fibres composes, so the content is that the composite is
representable by algebraic spaces. For `f : X ⟶ Y`, `g : Y ⟶ Z` and a scheme `T` over `Z`, the
2-fibre product `T ×_Z X` is `(T ×_Z Y) ×_Y X`, a base change of the monomorphism `f` along a
morphism from an algebraic space. So it suffices that such a base change is an algebraic space.

Let `f : X ⟶ Y` be a monomorphism and `w : F ⟶ Y` a morphism from the stack in setoids of an
fppf sheaf `F`. The first projection `F ×_Y X ⟶ F` is fully faithful on fibres, so `F ×_Y X` is
equivalent to the stack in setoids of the essential image `G ⊆ F` of this projection
(`CategoryTheory.Pseudofunctor.StrongTrans.toEssImage`), which is a sheaf because `F ×_Y X` is a
stack (`TauCeti.AlgebraicGeometry.StackInGroupoids.isSheaf_essImage`).
When `F` is an algebraic space, the base change of `G` along an étale atlas `h_U ⟶ F` is
`U ×_Y X`, an algebraic space, so `G` is one
(`TauCeti.AlgebraicGeometry.Spaces.IsAlgebraicSpace.of_mono`).

## Main results

* `StackInGroupoids.Hom.IsMonomorphism.isRepresentableBySpace_twoFiberProduct`: the base change of
  a monomorphism along a morphism from a pseudofunctor representable by an algebraic space is
  representable by an algebraic space.
* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism.comp`: a composite of
  monomorphisms is a monomorphism.

## References

* [Stacks Project, Lemma 100.8.3](https://stacks.math.columbia.edu/tag/04ZY)
* [Stacks Project, Lemma 100.8.4](https://stacks.math.columbia.edu/tag/04ZZ)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans
open Pseudofunctor.StrongTrans (essImage toEssImage toEssImageCompι)

namespace TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism

open _root_.AlgebraicGeometry

universe u

variable {X Y : StackInGroupoids.{u}} {f : Hom X Y}

/-- The base change of a monomorphism along a morphism from the stack in setoids of an algebraic
space is representable by an algebraic space. -/
private lemma isRepresentableBySpace_twoFiberProduct_ofSheaf (hf : f.IsMonomorphism)
    {F : Sheaf Scheme.fppfTopology.{u} (Type u)} (hF : Spaces.IsAlgebraicSpace F.obj)
    (w : (ofSheaf F).toSchPseudofunctor ⟶ Y.toSchPseudofunctor) :
    IsRepresentableBySpace (Stack.twoFiberProduct.{u + 1, u} w f) := by
  -- The base change is equivalent, through `ψ`, to the stack in setoids of the subsheaf `G` of
  -- `F` given by the essential image of its first projection `q`.
  let q := Stack.twoFiberProduct.fst.{u + 1, u} w f
  have hq := twoFiberProduct.isFiberwiseFullyFaithful_fst w f hf.isFiberwiseFullyFaithful
  let G : Sheaf Scheme.fppfTopology.{u} (Type u) := ⟨(essImage q).toFunctor, isSheaf_essImage hq⟩
  let ι : G ⟶ F := ⟨(essImage q).ι⟩
  let ψ : Stack.twoFiberProduct.{u + 1, u} w f ⟶ (ofSheaf G).toSchPseudofunctor :=
    toEssImage q
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (ψ.app S).toFunctor.IsEquivalence :=
    have h := (isFiberwiseFullyFaithful_iff _).1 hq S.as.unop
    -- `h` is stated over `.mk (op S.as.unop)`, which instance search does not identify with `S`.
    @Pseudofunctor.StrongTrans.isEquivalence_toEssImage_app _ _ _ _ q S h.1 h.2
  rw [isRepresentableBySpace_iff_of_isEquivalence ψ, isRepresentableBySpace_ofSheaf_iff]
  -- The base change of `G` along an étale atlas `a : h_U ⟶ F` is `U ×_Y X`.
  obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
  let a' : Scheme.fppfTopology.yoneda.obj U ⟶ F := ⟨a⟩
  have hp := IsPullback.of_hasPullback a' ι
  refine Spaces.IsAlgebraicSpace.of_mono ι.hom G.property hF.representableDiagonal ha
    (hp.map (sheafToPresheaf Scheme.fppfTopology (Type u)))
    ((isRepresentableBySpace_ofSheaf_iff (pullback a' ι)).1 ?_)
  let e := ofSheafMapCompIsoOfEq hp.w
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) :
      ((Stack.twoFiberProduct.lift.{u + 1, u} _ _ _ _ e).app S).toFunctor.IsEquivalence :=
    (isPullback_iff_isEquivalence_lift_ofSheafMap_app e).1 hp S.as.unop
  rw [isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.lift.{u + 1, u} _ _ _ _ e),
    ← isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.mapRight (ofSheafMap a') ψ
      -- `ofSheafMap ι` unfolds to `ofPresheafMap ι.hom`, and `ι.hom` is `(essImage q).ι` by
      -- the definition of `ι`.
      ((toEssImageCompι q).symm ≪≫ eqToIso (by rw [ofSheafMap_def]; rfl))),
    isRepresentableBySpace_iff_of_isEquivalence
      (Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} w f (ofSheafMap a'))]
  exact (isRepresentableBySpaces_iff f).1 hf.isRepresentableBySpaces (ofSheafMap a' ≫ w)

/-- **Base change of a monomorphism along an algebraic space.** For a monomorphism `f : X ⟶ Y`
and a morphism `w : P ⟶ Y` from a pseudofunctor `P` representable by an algebraic space, the
2-fibre product `P ×_Y X` is representable by an algebraic space. -/
theorem isRepresentableBySpace_twoFiberProduct (hf : f.IsMonomorphism) {P : SchPseudofunctor.{u}}
    (hP : IsRepresentableBySpace P) (w : P ⟶ Y.toSchPseudofunctor) :
    IsRepresentableBySpace (Stack.twoFiberProduct.{u + 1, u} w f) := by
  obtain ⟨F, ψ, hF, hψ⟩ := (isRepresentableBySpace_iff P).1 hP
  -- Register the equivalence components of `ψ` as instances, for `mapRight`.
  have := hψ
  -- Replace `w` by `ψ ≫ w` along the equivalence `ψ : F ⟶ P`, exchanging the factors to change
  -- the right one.
  rw [isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.swap.{u + 1, u} w f),
    ← isRepresentableBySpace_iff_of_isEquivalence
      (Stack.twoFiberProduct.mapRight f ψ (Iso.refl (ψ ≫ w))),
    ← isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.swap.{u + 1, u} _ f)]
  exact isRepresentableBySpace_twoFiberProduct_ofSheaf hf hF (ψ ≫ w)

variable {Z : StackInGroupoids.{u}} {g : Hom Y Z}

/-- **Composites of monomorphisms.** A composite of monomorphisms of stacks in groupoids is a
monomorphism (Stacks, Lemma 100.8.3 (04ZY)). -/
theorem comp (hf : f.IsMonomorphism) (hg : g.IsMonomorphism) :
    IsMonomorphism (Pseudofunctor.StrongTrans.vcomp f g) := by
  refine (isMonomorphism_iff _).2
    ⟨(isRepresentableBySpaces_iff _).2 fun T t ↦ ?_,
      hf.isFiberwiseFullyFaithful.comp hg.isFiberwiseFullyFaithful⟩
  -- `T ×_Z X` is `(Y ×_Z T) ×_Y X`, and `Y ×_Z T` is representable by an algebraic space.
  rw [isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.swap.{u + 1, u} t _)]
  -- `vcomp f g` is the composite `f ≫ g` of the pasting law only up to unfolding.
  refine (isRepresentableBySpace_iff_of_isEquivalence
    (Stack.twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} g t f)).1 ?_
  rw [← isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.swap.{u + 1, u} _ f)]
  exact hf.isRepresentableBySpace_twoFiberProduct
    ((isRepresentableBySpace_iff_of_isEquivalence (Stack.twoFiberProduct.swap.{u + 1, u} t g)).1
      ((isRepresentableBySpaces_iff g).1 hg.isRepresentableBySpaces t)) _

end TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsMonomorphism
