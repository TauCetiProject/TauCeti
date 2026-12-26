/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Substack
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence

/-!
# Locally closed substacks of algebraic stacks

A locally closed substack `Z` of an algebraic stack `X` is an algebraic stack. In particular open
and closed substacks of algebraic stacks are algebraic stacks, so for them the definition of a
substack used in this library agrees with that of Stacks, Definition 100.9.9.

For a smooth atlas `U ⟶ X`, the inverse image of `Z` in `U` is a locally closed subscheme `V`, and
`V ⟶ Z` is the base change of `U ⟶ X`, so it is a smooth atlas of `Z`. For the diagonal, a morphism
`f : T ⟶ Z` from a scheme is the base change of its composite `T ⟶ X` with the inclusion, since the
inclusion is fully faithful on fibres.

## Main results

* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.of_comp`: if `f ≫ g` is representable by
  algebraic spaces and `g` is fully faithful on fibres, then `f` is representable by algebraic
  spaces; `TauCeti.AlgebraicGeometry.RepresentableProperty.of_comp` is the version for a property of
  morphisms of algebraic spaces.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.toStack_of_isLocallyClosed`: a locally closed substack
  of an algebraic stack is an algebraic stack.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry StackInGroupoids

universe u

variable {X Y Z : StackInGroupoids.{u}}

/-- If `g : Y ⟶ Z` is fully faithful on fibres, then `f : X ⟶ Y` is equivalent to the projection
`Y ×_Z X ⟶ Y`, the base change of `f ≫ g` along `g`. -/
private theorem exists_isFiberwiseEquiv_comp_fst_iso
    {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor}
    (hg : Hom.IsFiberwiseFullyFaithful g) :
    ∃ κ : X.toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} g (f ≫ g),
      (∀ S, (κ.app S).toFunctor.IsEquivalence) ∧
        Nonempty (f ≅ κ ≫ Stack.twoFiberProduct.fst.{u + 1, u} g (f ≫ g)) := by
  let κ := Stack.twoFiberProduct.lift.{u + 1, u} g (f ≫ g) f (𝟙 _) (λ_ (f ≫ g)).symm
  let q := Stack.twoFiberProduct.snd.{u + 1, u} g (f ≫ g)
  have e : κ ≫ q ≅ 𝟙 _ := Stack.twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _
  -- The second projection is fully faithful, as a base change of `g`, and `κ` is a section of it.
  have hq := (Hom.isFiberwiseFullyFaithful_iff _).1
    (twoFiberProduct.isFiberwiseFullyFaithful_snd (X := Y) (Y := X) (Z := Z) g (f ≫ g) hg)
  have hq' (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (q.app S).toFunctor.IsEquivalence :=
    { full := (hq S.as.unop).1
      faithful := (hq S.as.unop).2
      essSurj := ⟨fun x ↦ ⟨(κ.app S).toFunctor.obj x,
        ⟨(Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e S)).app x⟩⟩⟩ }
  refine ⟨κ, fun S ↦ ?_, ⟨(Stack.twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm⟩⟩
  let i : (κ.app S).toFunctor ⋙ (q.app S).toFunctor ≅ 𝟭 _ :=
    Cat.Hom.toNatIso (Pseudofunctor.StrongTrans.isoApp e S)
  have : ((κ.app S).toFunctor ⋙ (q.app S).toFunctor).IsEquivalence :=
    Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_right _ (q.app S).toFunctor

/-- If `f ≫ g` is representable by algebraic spaces and `g` is fully faithful on fibres, then `f` is
representable by algebraic spaces. -/
theorem IsRepresentableBySpaces.of_comp {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hfg : IsRepresentableBySpaces (f ≫ g))
    (hg : Hom.IsFiberwiseFullyFaithful g) : IsRepresentableBySpaces f := by
  obtain ⟨κ, _, ⟨e⟩⟩ := exists_isFiberwiseEquiv_comp_fst_iso (f := f) hg
  exact (isRepresentableBySpaces_iff_of_sourceEquiv κ e).2 (hfg.baseChange g)

/-- If `f ≫ g` has a representable property `P` and `g` is fully faithful on fibres, then `f` has
the representable property `P`. -/
theorem RepresentableProperty.of_comp {P : MorphismProperty SchemePresheaf.{u}}
    {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    {g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor} (hfg : RepresentableProperty P (f ≫ g))
    (hg : Hom.IsFiberwiseFullyFaithful g) : RepresentableProperty P f := by
  obtain ⟨κ, _, ⟨e⟩⟩ := exists_isFiberwiseEquiv_comp_fst_iso (f := f) hg
  exact (representableProperty_iff_of_sourceEquiv κ e).2 (hfg.baseChange g)

namespace IsAlgebraicStack

/-- **A locally closed substack of an algebraic stack is an algebraic stack.** This applies to open
and closed substacks by `Substack.IsOpen.isLocallyClosed` and `Substack.IsClosed.isLocallyClosed`.
-/
theorem toStack_of_isLocallyClosed (hX : IsAlgebraicStack X) {Z : Substack X}
    (hZ : Z.IsLocallyClosed) : IsAlgebraicStack Z.toStack := by
  obtain ⟨hd, U, a, ha⟩ :=
    isAlgebraicStack_iff_forall_isRepresentableBySpaces_and_exists_smoothAtlas.1 hX
  refine isAlgebraicStack_iff_forall_isRepresentableBySpaces_and_exists_smoothAtlas.2
    ⟨fun T x ↦ (hd (x ≫ Z.ι)).of_comp (X := StackInGroupoids.ofScheme T)
      Z.isFiberwiseFullyFaithful_ι, ?_⟩
  -- The inverse image of `Z` in the atlas `U` is a scheme `V`, and `V ⟶ Z` is a base change of `a`.
  obtain ⟨V, g, φ, _, -, -⟩ := (Hom.isImmersion_iff Z.ι).1 (Z.isLocallyClosed_iff.1 hZ) a
  let κ := φ ≫ Stack.twoFiberProduct.swap.{u + 1, u} a Z.ι
  have hκ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (κ.app S).toFunctor.IsEquivalence :=
    have := Stack.twoFiberProduct.isEquivalence_swap_app.{u + 1, u} a Z.ι S
    Pseudofunctor.StrongTrans.isEquivalence_comp_app φ _ S
  exact ⟨V, κ ≫ Stack.twoFiberProduct.fst.{u + 1, u} Z.ι a,
    (representableProperty_iff_of_sourceEquiv κ (Iso.refl _)).2 (ha.smooth.baseChange Z.ι),
    (representableProperty_iff_of_sourceEquiv κ (Iso.refl _)).2 (ha.surjective.baseChange Z.ι)⟩

end IsAlgebraicStack

end TauCeti.AlgebraicGeometry
