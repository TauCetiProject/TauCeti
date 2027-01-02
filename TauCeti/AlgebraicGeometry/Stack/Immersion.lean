/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.Stack.Monomorphism
public import TauCeti.AlgebraicGeometry.Stack.Representable.Property.Comp
public import TauCeti.AlgebraicGeometry.Stack.Representable.SchemeProperty

/-!
# Immersions of stacks in groupoids

A morphism `f : X ⟶ Y` of stacks in groupoids is an *immersion* (an *open immersion*, a *closed
immersion*) if it is representable by algebraic spaces and, for every scheme `T` and every
`y : h_T ⟶ Y`, the base change `T ×_Y X ⟶ T` is an immersion (an open immersion, a closed
immersion) of algebraic spaces (Stacks, Definition 100.9.1). An immersion of algebraic spaces is by
definition representable by schemes with base changes to schemes immersions of schemes, which is
the property `MorphismProperty.presheaf @AlgebraicGeometry.IsImmersion` of morphisms of presheaves.
So `f` is an immersion exactly when each `T ×_Y X` is equivalent over `T` to the stack of a scheme
`U`, with `U ⟶ T` an immersion of schemes (`isImmersion_iff`).

## Main declarations

* `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsImmersion`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsOpenImmersion`,
  `TauCeti.AlgebraicGeometry.StackInGroupoids.Hom.IsClosedImmersion`: immersions, open immersions
  and closed immersions of stacks in groupoids.
* `StackInGroupoids.Hom.IsImmersion.isMonomorphism`: an immersion is a monomorphism.
* `StackInGroupoids.Hom.IsImmersion.comp`, `StackInGroupoids.twoFiberProduct.isImmersion_fst`, and
  their variants for open and closed immersions: stability under composition and base change.
* `StackInGroupoids.isImmersion_ofSheafMap_iff`,
  `StackInGroupoids.isImmersion_ofSheafMap_yoneda_map_iff`, and their variants: agreement with
  the notions for morphisms of fppf sheaves, in particular of algebraic spaces, and of schemes.

## References

* [Stacks Project, Chapter 100, Section 100.9](https://stacks.math.columbia.edu/tag/04YK)
-/

public section

open CategoryTheory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry.StackInGroupoids

open _root_.AlgebraicGeometry (Scheme)

universe u

variable {X Y Z : StackInGroupoids.{u}}

namespace Hom

/-! ### Definitions -/

/-- A morphism `f : X ⟶ Y` of stacks in groupoids is an *immersion* if it is representable by
algebraic spaces and its base change `T ×_Y X ⟶ T` along every morphism `h_T ⟶ Y` from a scheme
is an immersion of algebraic spaces (Stacks, Definition 100.9.1): it is representable by
schemes, with base changes to schemes immersions of schemes. -/
def IsImmersion (f : Hom X Y) : Prop :=
  RepresentableProperty (MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsImmersion.{u}) f

lemma isImmersion_iff_representableProperty (f : Hom X Y) :
    f.IsImmersion ↔
      RepresentableProperty
        (MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsImmersion.{u}) f :=
  Iff.rfl

/-- A morphism `f : X ⟶ Y` of stacks in groupoids is an immersion exactly when, for every
scheme `T` and every `y : h_T ⟶ Y`, there are an immersion of schemes `g : U ⟶ T`
and an equivalence `h_U ⟶ T ×_Y X` over `T`. -/
theorem isImmersion_iff (f : Hom X Y) :
    f.IsImmersion ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
        ∃ (U : Scheme.{u}) (g : U ⟶ T)
          (φ : (ofScheme U).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f),
          (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
            φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f =
              ofSheafMap (Scheme.fppfTopology.yoneda.map g) ∧
            _root_.AlgebraicGeometry.IsImmersion g :=
  representableProperty_presheaf_iff f

/-- A morphism `f : X ⟶ Y` of stacks in groupoids is an *open immersion* if it is representable by
algebraic spaces and its base change `T ×_Y X ⟶ T` along every morphism `h_T ⟶ Y` from a scheme
is an open immersion of algebraic spaces (Stacks, Definition 100.9.1): it is representable by
schemes, with base changes to schemes open immersions of schemes. -/
def IsOpenImmersion (f : Hom X Y) : Prop :=
  RepresentableProperty (MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsOpenImmersion.{u}) f

lemma isOpenImmersion_iff_representableProperty (f : Hom X Y) :
    f.IsOpenImmersion ↔
      RepresentableProperty
        (MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsOpenImmersion.{u}) f :=
  Iff.rfl

/-- A morphism `f : X ⟶ Y` of stacks in groupoids is an open immersion exactly when, for every
scheme `T` and every `y : h_T ⟶ Y`, there are an open immersion of schemes `g : U ⟶ T`
and an equivalence `h_U ⟶ T ×_Y X` over `T`. -/
theorem isOpenImmersion_iff (f : Hom X Y) :
    f.IsOpenImmersion ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
        ∃ (U : Scheme.{u}) (g : U ⟶ T)
          (φ : (ofScheme U).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f),
          (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
            φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f =
              ofSheafMap (Scheme.fppfTopology.yoneda.map g) ∧
            _root_.AlgebraicGeometry.IsOpenImmersion g :=
  representableProperty_presheaf_iff f

/-- A morphism `f : X ⟶ Y` of stacks in groupoids is a *closed immersion* if it is representable by
algebraic spaces and its base change `T ×_Y X ⟶ T` along every morphism `h_T ⟶ Y` from a scheme
is a closed immersion of algebraic spaces (Stacks, Definition 100.9.1): it is representable by
schemes, with base changes to schemes closed immersions of schemes. -/
def IsClosedImmersion (f : Hom X Y) : Prop :=
  RepresentableProperty
    (MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsClosedImmersion.{u}) f

lemma isClosedImmersion_iff_representableProperty (f : Hom X Y) :
    f.IsClosedImmersion ↔
      RepresentableProperty
        (MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsClosedImmersion.{u}) f :=
  Iff.rfl

/-- A morphism `f : X ⟶ Y` of stacks in groupoids is a closed immersion exactly when, for every
scheme `T` and every `y : h_T ⟶ Y`, there are a closed immersion of schemes `g : U ⟶ T`
and an equivalence `h_U ⟶ T ×_Y X` over `T`. -/
theorem isClosedImmersion_iff (f : Hom X Y) :
    f.IsClosedImmersion ↔
      ∀ ⦃T : Scheme.{u}⦄ (y : (ofScheme T).toSchPseudofunctor ⟶ Y.toSchPseudofunctor),
        ∃ (U : Scheme.{u}) (g : U ⟶ T)
          (φ : (ofScheme U).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f),
          (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
            φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f =
              ofSheafMap (Scheme.fppfTopology.yoneda.map g) ∧
            _root_.AlgebraicGeometry.IsClosedImmersion g :=
  representableProperty_presheaf_iff f

/-! ### Implications -/

/-- An open immersion of stacks in groupoids is an immersion. -/
lemma IsOpenImmersion.isImmersion {f : Hom X Y} (hf : f.IsOpenImmersion) : f.IsImmersion :=
  RepresentableProperty.of_le hf (MorphismProperty.relative_monotone fun _ _ _ h ↦
    have : _root_.AlgebraicGeometry.IsOpenImmersion _ := h
    inferInstance)

/-- A closed immersion of stacks in groupoids is an immersion. -/
lemma IsClosedImmersion.isImmersion {f : Hom X Y} (hf : f.IsClosedImmersion) : f.IsImmersion :=
  RepresentableProperty.of_le hf (MorphismProperty.relative_monotone fun _ _ _ h ↦
    have : _root_.AlgebraicGeometry.IsClosedImmersion _ := h
    inferInstance)

/-- An immersion of stacks in groupoids is a monomorphism (Stacks, Lemma 100.9.5). -/
theorem IsImmersion.isMonomorphism {f : Hom X Y} (hf : f.IsImmersion) : f.IsMonomorphism :=
  (isMonomorphism_iff_representableProperty f).2 <| RepresentableProperty.of_le hf
    fun _ _ _ hg ↦ hg.mono_of_le fun _ _ _ h ↦
      have : _root_.AlgebraicGeometry.IsImmersion _ := h
      MorphismProperty.monomorphisms.infer_property _

/-- An immersion of stacks in groupoids is representable by algebraic spaces. -/
lemma IsImmersion.isRepresentableBySpaces {f : Hom X Y} (hf : f.IsImmersion) :
    IsRepresentableBySpaces f :=
  RepresentableProperty.isRepresentableBySpaces hf

/-- An immersion of stacks in groupoids is fully faithful on every fibre. -/
lemma IsImmersion.isFiberwiseFullyFaithful {f : Hom X Y} (hf : f.IsImmersion) :
    f.IsFiberwiseFullyFaithful :=
  hf.isMonomorphism.isFiberwiseFullyFaithful

/-- An immersion of stacks in groupoids is injective on point sets. -/
theorem IsImmersion.pointSetMap_injective {f : Hom X Y} (hf : f.IsImmersion) :
    Function.Injective (SchPseudofunctor.pointSetMap f) :=
  hf.isMonomorphism.pointSetMap_injective

/-! ### Equivalences and composites -/

/-- A fiberwise equivalence of stacks in groupoids is an open immersion. -/
lemma IsFiberwiseEquiv.isOpenImmersion {f : Hom X Y} (hf : f.IsFiberwiseEquiv) :
    f.IsOpenImmersion :=
  hf.representableProperty (MorphismProperty.isomorphisms_le_of_containsIdentities _)

/-- The identity of a stack in groupoids is an open immersion. -/
@[simp]
lemma isOpenImmersion_id (X : StackInGroupoids.{u}) :
    IsOpenImmersion (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :=
  (isFiberwiseEquiv_id X).isOpenImmersion

/-- A fiberwise equivalence of stacks in groupoids is a closed immersion. -/
lemma IsFiberwiseEquiv.isClosedImmersion {f : Hom X Y} (hf : f.IsFiberwiseEquiv) :
    f.IsClosedImmersion :=
  -- Instance search does not unify the predicate `IsClosedImmersion`, a class, with the property in
  -- these two instances.
  have : (MorphismProperty.presheaf
      @_root_.AlgebraicGeometry.IsClosedImmersion.{u}).IsMultiplicative :=
    MorphismProperty.relative_isMultiplicative _
  have : (MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsClosedImmersion.{u}).RespectsIso :=
    MorphismProperty.relative_respectsIso _
  hf.representableProperty (MorphismProperty.isomorphisms_le_of_containsIdentities _)

/-- The identity of a stack in groupoids is a closed immersion. -/
@[simp]
lemma isClosedImmersion_id (X : StackInGroupoids.{u}) :
    IsClosedImmersion (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :=
  (isFiberwiseEquiv_id X).isClosedImmersion

/-- A fiberwise equivalence of stacks in groupoids is an immersion. -/
lemma IsFiberwiseEquiv.isImmersion {f : Hom X Y} (hf : f.IsFiberwiseEquiv) : f.IsImmersion :=
  hf.isOpenImmersion.isImmersion

/-- The identity of a stack in groupoids is an immersion. -/
@[simp]
lemma isImmersion_id (X : StackInGroupoids.{u}) :
    IsImmersion (Pseudofunctor.StrongTrans.id X.toSchPseudofunctor) :=
  (isFiberwiseEquiv_id X).isImmersion

variable {f : Hom X Y} {g : Hom Y Z}

/-- A composite of immersions of stacks in groupoids is an immersion. -/
theorem IsImmersion.comp (hf : f.IsImmersion) (hg : g.IsImmersion) :
    IsImmersion (Pseudofunctor.StrongTrans.vcomp f g) :=
  -- Instance search needs the property as a local constant to find the instances for `Q.presheaf`,
  -- and does not derive stability under composition from the `IsMultiplicative` instance.
  let Q : MorphismProperty Scheme.{u} := @_root_.AlgebraicGeometry.IsImmersion
  have : Q.IsStableUnderBaseChange :=
    inferInstanceAs (MorphismProperty.IsStableUnderBaseChange @_root_.AlgebraicGeometry.IsImmersion)
  have : Q.IsStableUnderComposition :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      (W := @_root_.AlgebraicGeometry.IsImmersion)
  RepresentableProperty.comp (P := Q.presheaf) hf hg

/-- A composite of open immersions of stacks in groupoids is an open immersion. -/
theorem IsOpenImmersion.comp (hf : f.IsOpenImmersion) (hg : g.IsOpenImmersion) :
    IsOpenImmersion (Pseudofunctor.StrongTrans.vcomp f g) :=
  RepresentableProperty.comp hf hg

/-- A composite of closed immersions of stacks in groupoids is a closed immersion. -/
theorem IsClosedImmersion.comp (hf : f.IsClosedImmersion) (hg : g.IsClosedImmersion) :
    IsClosedImmersion (Pseudofunctor.StrongTrans.vcomp f g) :=
  -- Instance search needs the property as a local constant to find the instances for `Q.presheaf`,
  -- and does not derive stability under composition from the `IsMultiplicative` instance.
  let Q : MorphismProperty Scheme.{u} := @_root_.AlgebraicGeometry.IsClosedImmersion
  have : Q.IsStableUnderBaseChange :=
    inferInstanceAs (MorphismProperty.IsStableUnderBaseChange
      @_root_.AlgebraicGeometry.IsClosedImmersion)
  have : Q.IsStableUnderComposition :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
      (W := @_root_.AlgebraicGeometry.IsClosedImmersion)
  RepresentableProperty.comp (P := Q.presheaf) hf hg

end Hom

/-! ### Base change -/

namespace twoFiberProduct

variable (f : Hom X Z) (g : Hom Y Z)

/-- The first projection `X ×_Z Y ⟶ X` of the 2-fibre product along an immersion `g` is
an immersion. -/
theorem isImmersion_fst (hg : g.IsImmersion) :
    Hom.IsImmersion (X := twoFiberProduct f g) (Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
  RepresentableProperty.baseChange hg f

/-- The first projection `X ×_Z Y ⟶ X` of the 2-fibre product along an open immersion `g` is
an open immersion. -/
theorem isOpenImmersion_fst (hg : g.IsOpenImmersion) :
    Hom.IsOpenImmersion (X := twoFiberProduct f g) (Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
  RepresentableProperty.baseChange hg f

/-- The first projection `X ×_Z Y ⟶ X` of the 2-fibre product along a closed immersion `g` is
a closed immersion. -/
theorem isClosedImmersion_fst (hg : g.IsClosedImmersion) :
    Hom.IsClosedImmersion (X := twoFiberProduct f g) (Stack.twoFiberProduct.fst.{u + 1, u} f g) :=
  RepresentableProperty.baseChange hg f

end twoFiberProduct

/-! ### Sheaves and schemes -/

/-- A morphism `g` of fppf sheaves, in particular of algebraic spaces, induces an immersion
of stacks in setoids exactly when `g` is representable by schemes and its base changes to schemes
are immersions. -/
theorem isImmersion_ofSheafMap_iff {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (g : F ⟶ G) :
    Hom.IsImmersion (ofSheafMap g) ↔
      MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsImmersion.{u} g.hom :=
  representableProperty_presheaf_ofSheafMap_iff g

/-- A morphism of schemes `t` induces an immersion of the represented stacks exactly when
`t` is an immersion of schemes. -/
@[simp]
theorem isImmersion_ofSheafMap_yoneda_map_iff {T S : Scheme.{u}} (t : T ⟶ S) :
    Hom.IsImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) ↔
      _root_.AlgebraicGeometry.IsImmersion t :=
  representableProperty_presheaf_ofSheafMap_yoneda_map_iff t

/-- A morphism `g` of fppf sheaves, in particular of algebraic spaces, induces an open immersion
of stacks in setoids exactly when `g` is representable by schemes and its base changes to schemes
are open immersions. -/
theorem isOpenImmersion_ofSheafMap_iff {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (g : F ⟶ G) :
    Hom.IsOpenImmersion (ofSheafMap g) ↔
      MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsOpenImmersion.{u} g.hom :=
  representableProperty_presheaf_ofSheafMap_iff g

/-- A morphism of schemes `t` induces an open immersion of the represented stacks exactly when
`t` is an open immersion of schemes. -/
@[simp]
theorem isOpenImmersion_ofSheafMap_yoneda_map_iff {T S : Scheme.{u}} (t : T ⟶ S) :
    Hom.IsOpenImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) ↔
      _root_.AlgebraicGeometry.IsOpenImmersion t :=
  representableProperty_presheaf_ofSheafMap_yoneda_map_iff t

/-- An open immersion of schemes induces an open immersion of the represented stacks. -/
lemma isOpenImmersion_ofSheafMap_yoneda_map {T S : Scheme.{u}} (t : T ⟶ S)
    [_root_.AlgebraicGeometry.IsOpenImmersion t] :
    Hom.IsOpenImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) :=
  (isOpenImmersion_ofSheafMap_yoneda_map_iff t).2 inferInstance

/-- A morphism `g` of fppf sheaves, in particular of algebraic spaces, induces a closed immersion
of stacks in setoids exactly when `g` is representable by schemes and its base changes to schemes
are closed immersions. -/
theorem isClosedImmersion_ofSheafMap_iff {F G : Sheaf Scheme.fppfTopology.{u} (Type u)}
    (g : F ⟶ G) :
    Hom.IsClosedImmersion (ofSheafMap g) ↔
      MorphismProperty.presheaf @_root_.AlgebraicGeometry.IsClosedImmersion.{u} g.hom :=
  representableProperty_presheaf_ofSheafMap_iff g

/-- A morphism of schemes `t` induces a closed immersion of the represented stacks exactly when
`t` is a closed immersion of schemes. -/
@[simp]
theorem isClosedImmersion_ofSheafMap_yoneda_map_iff {T S : Scheme.{u}} (t : T ⟶ S) :
    Hom.IsClosedImmersion (ofSheafMap (Scheme.fppfTopology.yoneda.map t)) ↔
      _root_.AlgebraicGeometry.IsClosedImmersion t :=
  representableProperty_presheaf_ofSheafMap_yoneda_map_iff t

end TauCeti.AlgebraicGeometry.StackInGroupoids
