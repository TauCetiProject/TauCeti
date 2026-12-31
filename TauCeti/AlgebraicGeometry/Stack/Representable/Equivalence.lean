/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Representable.Property
public import TauCeti.CategoryTheory.Bicategory.Functor.TwoFiberProduct.RightEquiv
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

/-!
# Representability under equivalence of the source and target

Equivalences of the source over a fixed target preserve representability by algebraic spaces and
every representable property `RepresentableProperty P`, with no assumption on `P`. In particular
these are invariant under isomorphism of morphisms, and pass to the base change written as the
second projection of a 2-fibre product. Representable properties are also invariant under fibrewise
equivalences of the target. Replacing a leg of a 2-fibre product by an isomorphic morphism also
preserves representability by algebraic spaces and the representable properties of the first
projection, and by the pasting law these properties pass to base changes along morphisms which
factor through the leg.

## Main results

* `TauCeti.AlgebraicGeometry.isRepresentableBySpaces_iff_of_sourceEquiv`,
  `TauCeti.AlgebraicGeometry.representableProperty_iff_of_sourceEquiv`: invariance under fibrewise
  equivalences of the source.
* `TauCeti.AlgebraicGeometry.isRepresentableBySpaces_iff_of_iso`,
  `TauCeti.AlgebraicGeometry.representableProperty_iff_of_iso`: invariance under isomorphism.
* `TauCeti.AlgebraicGeometry.representableProperty_comp_iff_of_isEquivalence`: invariance under
  fibrewise equivalences of the target.
* `TauCeti.AlgebraicGeometry.IsRepresentableBySpaces.baseChange_snd`,
  `TauCeti.AlgebraicGeometry.RepresentableProperty.baseChange_snd`: base change, as the second
  projection of a 2-fibre product.
* `TauCeti.AlgebraicGeometry.representableProperty_fst_fst_iff` and
  `TauCeti.AlgebraicGeometry.RepresentableProperty.fst_of_iso_comp`: the pasting law, and base
  change along a morphism which factors through another one.
-/

public section

open CategoryTheory Bicategory TauCeti.Stack
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

/-- A fibrewise equivalence of the source over the target preserves representability by
algebraic spaces. -/
lemma isRepresentableBySpaces_iff_of_sourceEquiv {F F' G : SchPseudofunctor.{u}}
    {f : F ⟶ G} {f' : F' ⟶ G} (κ : F' ⟶ F) (e : f' ≅ κ ≫ f)
    [∀ U, (κ.app U).toFunctor.IsEquivalence] :
    IsRepresentableBySpaces f' ↔ IsRepresentableBySpaces f := by
  rw [isRepresentableBySpaces_iff f', isRepresentableBySpaces_iff f]
  constructor
  · intro h T y
    exact (isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.mapRight.{u + 1, u} y κ e)).1 (h y)
  · intro h T y
    exact (isRepresentableBySpace_iff_of_isEquivalence
      (twoFiberProduct.mapRight.{u + 1, u} y κ e)).2 (h y)

/-- Representability by an algebraic space of a 2-fibre product is unchanged when its first leg is
replaced by an isomorphic morphism. -/
lemma isRepresentableBySpace_twoFiberProduct_iff_of_iso {P Q R : SchPseudofunctor.{u}}
    {z z' : P ⟶ R} (e : z ≅ z') (f : Q ⟶ R) :
    IsRepresentableBySpace (twoFiberProduct.{u + 1, u} z f) ↔
      IsRepresentableBySpace (twoFiberProduct.{u + 1, u} z' f) := by
  rw [isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} z f),
    isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} z' f)]
  exact isRepresentableBySpace_iff_of_isEquivalence
    (twoFiberProduct.mapRight.{u + 1, u} f (𝟙 P) (e ≪≫ (λ_ z').symm))

/-- Equivalences of source pseudofunctors over a fixed target preserve representable properties.
Invariance holds for an arbitrary morphism property of scheme presheaves. Adapted from OpenAI
Codex, GromovWitten, `GromovWitten/AlgebraicGeometry/Stacks/EquivalenceProperties.lean`,
[commit f27f369](https://github.com/Paul-Lez/GromovWitten/blob/f27f369076556f42df6f09bb02cdd802fc0bfa2f/GromovWitten/AlgebraicGeometry/Stacks/EquivalenceProperties.lean)
(Apache 2.0). -/
theorem representableProperty_iff_of_sourceEquiv {P : MorphismProperty SchemePresheaf.{u}}
    {F F' G : SchPseudofunctor.{u}} {f : F ⟶ G} {f' : F' ⟶ G}
    (κ : F' ⟶ F) (e : f' ≅ κ ≫ f) [∀ U, (κ.app U).toFunctor.IsEquivalence] :
    RepresentableProperty P f' ↔ RepresentableProperty P f := by
  have hrep := isRepresentableBySpaces_iff_of_sourceEquiv κ e
  rw [representableProperty_iff, representableProperty_iff]
  constructor
  · intro hf'
    refine ⟨hrep.1 hf'.1, fun T y H φ a hφ ha ↦ ?_⟩
    let m := twoFiberProduct.mapRight.{u + 1, u} y κ e
    let E := m.equivalenceOfIsEquivalence
    apply hf'.2 y (φ ≫ E.inv) a (fun U ↦ have := hφ U; inferInstance)
    rw [← ha]
    exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
      whiskerLeftIso φ (whiskerLeftIso E.inv
        (twoFiberProduct.mapRightCompFst.{u + 1, u} y κ e).symm ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _))
  · intro hf
    refine ⟨hrep.2 hf.1, fun T y H φ a hφ ha ↦ ?_⟩
    let m := twoFiberProduct.mapRight.{u + 1, u} y κ e
    apply hf.2 y (φ ≫ m) a
    · exact fun U ↦ have := hφ U; inferInstance
    · rw [← ha]
      exact Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete (α_ _ _ _ ≪≫
        whiskerLeftIso φ (twoFiberProduct.mapRightCompFst.{u + 1, u} y κ e))

variable {P : MorphismProperty SchemePresheaf.{u}} {X Y Z : SchPseudofunctor.{u}}

/-- Representable properties are invariant under isomorphism of morphisms. -/
theorem representableProperty_iff_of_iso {f f' : X ⟶ Y} (e : f ≅ f') :
    RepresentableProperty P f ↔ RepresentableProperty P f' :=
  representableProperty_iff_of_sourceEquiv (𝟙 X) (e ≪≫ (λ_ f').symm)

/-- Representability by algebraic spaces is invariant under isomorphism of morphisms. -/
theorem isRepresentableBySpaces_iff_of_iso {f f' : X ⟶ Y} (e : f ≅ f') :
    IsRepresentableBySpaces f ↔ IsRepresentableBySpaces f' :=
  isRepresentableBySpaces_iff_of_sourceEquiv (𝟙 X) (e ≪≫ (λ_ f').symm)

/-- The first projection of the 2-fibre product `Z ×_Y X` along isomorphic morphisms `z ≅ z'` from
`Z` to `Y` has the representable property `P` for `z` exactly when it has it for `z'`. -/
theorem representableProperty_fst_iff_of_iso {z z' : Z ⟶ Y} (e : z ≅ z') (f : X ⟶ Y) :
    RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} z f) ↔
      RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} z' f) := by
  -- Through the swaps, this is the change of the right factor by `𝟙 Z` and `e`.
  let m := twoFiberProduct.mapRight.{u + 1, u} f (𝟙 Z) (e ≪≫ (λ_ z').symm)
  let κ := twoFiberProduct.swap.{u + 1, u} z f ≫ m ≫ twoFiberProduct.swap.{u + 1, u} f z'
  refine representableProperty_iff_of_sourceEquiv κ (Iso.symm ?_)
  exact α_ _ _ _ ≪≫ whiskerLeftIso _ (α_ _ _ _ ≪≫
    whiskerLeftIso m (twoFiberProduct.swapCompFst.{u + 1, u} f z') ≪≫
    twoFiberProduct.mapRightCompSnd.{u + 1, u} f (𝟙 Z) _ ≪≫ ρ_ _) ≪≫
      twoFiberProduct.swapCompSnd.{u + 1, u} z f

/-- **Pasting.** For `g : Z' ⟶ Z` and `z : Z ⟶ Y`, the first projection of the iterated 2-fibre
product `Z' ×_Z (Z ×_Y X)` has the representable property `P` exactly when that of `Z' ×_Y X`
does. -/
theorem representableProperty_fst_fst_iff {Z' : SchPseudofunctor.{u}} (g : Z' ⟶ Z) (z : Z ⟶ Y)
    (f : X ⟶ Y) :
    RepresentableProperty P
        (twoFiberProduct.fst.{u + 1, u} g (twoFiberProduct.fst.{u + 1, u} z f)) ↔
      RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} (g ≫ z) f) :=
  representableProperty_iff_of_sourceEquiv
    (twoFiberProduct.pullbackRightPullbackFst.{u + 1, u} z f g)
    (twoFiberProduct.pullbackRightPullbackFstCompFst.{u + 1, u} z f g).symm

/-- If the base change of `f : X ⟶ Y` along `a : Z ⟶ Y` has the representable property `P`, then so
does its base change along every morphism `z : Z' ⟶ Y` that factors through `a` up to
isomorphism. -/
theorem RepresentableProperty.fst_of_iso_comp {Z' : SchPseudofunctor.{u}} {a : Z ⟶ Y} {f : X ⟶ Y}
    (h : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} a f)) {z : Z' ⟶ Y} {r : Z' ⟶ Z}
    (e : z ≅ r ≫ a) : RepresentableProperty P (twoFiberProduct.fst.{u + 1, u} z f) :=
  (representableProperty_fst_iff_of_iso e f).2 ((representableProperty_fst_fst_iff r a f).1
    (h.baseChange r))

/-- Composing with `ψ` and then with its inverse does not change `f`, up to isomorphism. -/
private noncomputable def compCompInvIso (f : X ⟶ Y) (ψ : Y ⟶ Z)
    [∀ S, (ψ.app S).toFunctor.IsEquivalence] :
    (f ≫ ψ) ≫ ψ.equivalenceOfIsEquivalence.inv ≅ f :=
  -- The unit concerns `ψ.equivalenceOfIsEquivalence.hom`, which is `ψ` by definition
  -- (`equivalenceOfIsEquivalence_hom`).
  α_ _ _ _ ≪≫ whiskerLeftIso f ψ.equivalenceOfIsEquivalence.unit.symm ≪≫ ρ_ f

/-- If `f : X ⟶ Y` has the representable property `P` and the components of `ψ : Y ⟶ Y'` are
equivalences, then `f ≫ ψ` has the representable property `P`. -/
theorem RepresentableProperty.comp_of_isEquivalence {Y' : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (hf : RepresentableProperty P f) (ψ : Y ⟶ Y') [∀ S, (ψ.app S).toFunctor.IsEquivalence] :
    RepresentableProperty P (f ≫ ψ) := by
  -- `f ≫ ψ` is equivalent to the base change of `f` along an inverse of `ψ`.
  let E := ψ.equivalenceOfIsEquivalence
  -- `κ : X ⟶ Y' ×_Y X` is a section of the second projection, which is an equivalence.
  let κ : X ⟶ twoFiberProduct.{u + 1, u} E.inv f :=
    twoFiberProduct.lift.{u + 1, u} E.inv f (f ≫ ψ) (𝟙 X)
      (compCompInvIso f ψ ≪≫ (λ_ f).symm)
  have hE := E.isEquivalence_inv_app
  have hκ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (κ.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_app_of_comp_iso κ
      (twoFiberProduct.snd.{u + 1, u} E.inv f)
      (twoFiberProduct.liftCompSnd.{u + 1, u} _ _ _ _ _) S
  exact (representableProperty_iff_of_sourceEquiv κ
    (twoFiberProduct.liftCompFst.{u + 1, u} _ _ _ _ _).symm).2 (hf.baseChange E.inv)

/-- Representable properties are invariant under fibrewise equivalences of the target. -/
theorem representableProperty_comp_iff_of_isEquivalence {Y' : SchPseudofunctor.{u}} {f : X ⟶ Y}
    (ψ : Y ⟶ Y') [∀ S, (ψ.app S).toFunctor.IsEquivalence] :
    RepresentableProperty P (f ≫ ψ) ↔ RepresentableProperty P f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_of_isEquivalence ψ⟩
  let E := ψ.equivalenceOfIsEquivalence
  have hE := E.isEquivalence_inv_app
  exact (representableProperty_iff_of_iso (compCompInvIso f ψ)).1 (h.comp_of_isEquivalence E.inv)

/-- The base change of a morphism with the representable property `P`, as the second projection of a
2-fibre product: if `f : X ⟶ Z` has `P`, so does `X ×_Z Y ⟶ Y`. -/
theorem RepresentableProperty.baseChange_snd {f : X ⟶ Z} (hf : RepresentableProperty P f)
    (g : Y ⟶ Z) : RepresentableProperty P (twoFiberProduct.snd.{u + 1, u} f g) :=
  (representableProperty_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} f g)
    (twoFiberProduct.swapCompFst.{u + 1, u} f g).symm).2 (hf.baseChange g)

/-- The base change of a morphism representable by algebraic spaces, as the second projection of a
2-fibre product: if `f : X ⟶ Z` is representable by algebraic spaces, so is `X ×_Z Y ⟶ Y`. -/
theorem IsRepresentableBySpaces.baseChange_snd {f : X ⟶ Z} (hf : IsRepresentableBySpaces f)
    (g : Y ⟶ Z) : IsRepresentableBySpaces (twoFiberProduct.snd.{u + 1, u} f g) :=
  (isRepresentableBySpaces_iff_of_sourceEquiv (twoFiberProduct.swap.{u + 1, u} f g)
    (twoFiberProduct.swapCompFst.{u + 1, u} f g).symm).2 (hf.baseChange g)

end TauCeti.AlgebraicGeometry
