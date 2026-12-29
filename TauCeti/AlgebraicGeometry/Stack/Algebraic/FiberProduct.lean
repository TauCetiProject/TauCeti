/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.Algebraic
public import TauCeti.AlgebraicGeometry.Stack.Representable.Cancel

/-!
# Fibre products and equivalences of algebraic stacks

A stack in groupoids equivalent to an algebraic stack is algebraic, the 2-fibre product of algebraic
stacks is algebraic (Stacks, Lemma 94.14.3 (04T2)), and a stack with a morphism to an algebraic
stack that is representable by algebraic spaces is algebraic.

The atlases are constructed for any property `P` of morphisms of presheaves on schemes that respects
isomorphisms, is stable under composition, is tested on schemes over the target, and is satisfied by
every étale atlas `h_W ⟶ F` of a presheaf `F`. For `P` smooth and surjective this gives the results
above; for `P` étale and surjective it gives those on Deligne-Mumford stacks. Let `a : U ⟶ X` and
`b : V ⟶ Y` have `P`, where `U` and `V` are schemes, and let `X ⟶ Z ⟵ Y`. If `U ⟶ Z` is
representable by algebraic spaces then `U ×_Z V` is an algebraic space, and an étale atlas `W` of it
gives a morphism `W ⟶ U ×_Z V ⟶ X ×_Z Y` with `P`.

## Main results

* `TauCeti.AlgebraicGeometry.exists_representableProperty_of_isRepresentableBySpace`,
  `TauCeti.AlgebraicGeometry.exists_representableProperty_twoFiberProduct`,
  `TauCeti.AlgebraicGeometry.exists_representableProperty_of_isRepresentableBySpaces`: the
  constructions of atlases.
* `TauCeti.AlgebraicGeometry.SmoothAtlas.comp`,
  `TauCeti.AlgebraicGeometry.exists_smoothAtlas_of_isRepresentableBySpaces`: smooth atlases of the
  target of a smooth surjective morphism, and of the source of a representable one.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.of_equiv`,
  `TauCeti.AlgebraicGeometry.isAlgebraicStack_iff_of_isFiberwiseEquiv`: invariance under
  equivalence.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.twoFiberProduct`: 2-fibre products of algebraic
  stacks.
* `TauCeti.AlgebraicGeometry.IsAlgebraicStack.of_isRepresentableBySpaces`: stacks representable by
  algebraic spaces over an algebraic stack.

## References

* [Stacks Project, Lemma 94.14.3](https://stacks.math.columbia.edu/tag/04T2)
-/

public section

open CategoryTheory Bicategory
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack

universe u

section Pseudofunctor

variable {X Y Z : SchPseudofunctor.{u}} {f : X ⟶ Z} {g : Y ⟶ Z}
  {P : MorphismProperty SchemePresheaf.{u}} [P.RespectsIso] [P.IsStableUnderComposition]
  [Spaces.IsTestedOnSchemes P]

/-- **Atlases from algebraic spaces.** Let `P` respect isomorphisms, be stable under composition,
tested on schemes over the target and satisfied by every étale atlas `h_W ⟶ F` of a presheaf `F`. If
`c : Q ⟶ X` has the representable property `P` and `Q` is representable by an algebraic space, then
there is a morphism to `X` from a scheme with the representable property `P`. -/
theorem exists_representableProperty_of_isRepresentableBySpace
    (hP : ∀ ⦃F : SchemePresheaf.{u}⦄ ⦃W : Scheme.{u}⦄ (w : yoneda.obj W ⟶ F),
      Spaces.EtaleAtlas w → P w)
    {Q : SchPseudofunctor.{u}} (hQ : IsRepresentableBySpace Q) {c : Q ⟶ X}
    (hc : RepresentableProperty P c) :
    ∃ (W : Scheme.{u}) (d : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ X),
      RepresentableProperty P d := by
  obtain ⟨F, φ, hF, hφ⟩ := (isRepresentableBySpace_iff _).1 hQ
  obtain ⟨W, w, hw⟩ := hF.exists_etaleAtlas
  let w' : Scheme.fppfTopology.yoneda.obj W ⟶ F := ⟨w⟩
  exact ⟨W, StackInGroupoids.ofSheafMap w' ≫ φ ≫ c,
    ((StackInGroupoids.representableProperty_ofSheafMap_iff_of_isAlgebraicSpace (.yoneda_obj W) hF
      w').2 (hP w hw)).comp ((representableProperty_iff_of_sourceEquiv φ (Iso.refl _)).2 hc)⟩

/-- **Atlases of 2-fibre products.** Let `P` respect isomorphisms, be stable under composition,
tested on schemes over the target and satisfied by every étale atlas `h_W ⟶ F` of a presheaf `F`.
Let `a : U ⟶ X` and `b : V ⟶ Y` be morphisms from schemes with the representable property `P`,
and `X ⟶ Z ⟵ Y` morphisms such that `U ⟶ Z` is representable by algebraic spaces. Then there is a
morphism `W ⟶ X ×_Z Y` from a scheme with the representable property `P`. -/
theorem exists_representableProperty_twoFiberProduct
    (hP : ∀ ⦃F : SchemePresheaf.{u}⦄ ⦃W : Scheme.{u}⦄ (w : yoneda.obj W ⟶ F),
      Spaces.EtaleAtlas w → P w)
    {U V : Scheme.{u}} {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : RepresentableProperty P a) {b : (StackInGroupoids.ofScheme V).toSchPseudofunctor ⟶ Y}
    (hb : RepresentableProperty P b) (haf : IsRepresentableBySpaces (a ≫ f)) :
    ∃ (W : Scheme.{u}) (c : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶
      twoFiberProduct.{u + 1, u} f g), RepresentableProperty P c := by
  let r := twoFiberProduct.snd.{u + 1, u} a (twoFiberProduct.fst.{u + 1, u} f g)
  let q := r ≫ twoFiberProduct.snd.{u + 1, u} f g
  -- The 2-fibre product of `q : U ×_Z Y ⟶ Y` and `b : V ⟶ Y` is the algebraic space `U ×_Z V`.
  have hQ : IsRepresentableBySpace (twoFiberProduct.{u + 1, u} q b) :=
    (isRepresentableBySpace_iff_of_isEquivalence (twoFiberProduct.swap.{u + 1, u} q b)).2
      ((isRepresentableBySpaces_iff _).1 (.snd_comp_snd f g a haf) b)
  exact exists_representableProperty_of_isRepresentableBySpace hP hQ
    ((hb.baseChange q).comp (ha.baseChange_snd _))

/-- Let `P` respect isomorphisms, be stable under composition, tested on schemes over the target and
satisfied by every étale atlas `h_W ⟶ F` of a presheaf `F`. Let `f : X ⟶ Y` be representable by
algebraic spaces. If there is a morphism `V ⟶ Y` from a scheme with the representable property `P`,
there is such a morphism to `X`. -/
theorem exists_representableProperty_of_isRepresentableBySpaces
    (hP : ∀ ⦃F : SchemePresheaf.{u}⦄ ⦃W : Scheme.{u}⦄ (w : yoneda.obj W ⟶ F),
      Spaces.EtaleAtlas w → P w)
    {f : X ⟶ Y} (hf : IsRepresentableBySpaces f) {V : Scheme.{u}}
    {b : (StackInGroupoids.ofScheme V).toSchPseudofunctor ⟶ Y} (hb : RepresentableProperty P b) :
    ∃ (W : Scheme.{u}) (c : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ X),
      RepresentableProperty P c :=
  -- An étale atlas of the algebraic space `V ×_Y X` gives the morphism.
  exists_representableProperty_of_isRepresentableBySpace hP
    ((isRepresentableBySpaces_iff f).1 hf b) (hb.baseChange_snd f)

end Pseudofunctor

/-! ### Smooth atlases -/

section SmoothAtlas

variable {X Y : SchPseudofunctor.{u}} {U : Scheme.{u}}

/-- The composite of a smooth atlas with a smooth surjective morphism is a smooth atlas. -/
theorem SmoothAtlas.comp {a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X}
    (ha : SmoothAtlas a) {f : X ⟶ Y}
    (hf : RepresentableProperty (Spaces.SmoothSpace ⊓ Spaces.SurjectiveOnPoints) f) :
    SmoothAtlas (a ≫ f) :=
  smoothAtlas_iff_representableProperty.2 ((smoothAtlas_iff_representableProperty.1 ha).comp hf)

/-- If `X` has a smooth atlas and `f : Y ⟶ X` is representable by algebraic spaces, then `Y` has a
smooth atlas. -/
theorem exists_smoothAtlas_of_isRepresentableBySpaces {f : Y ⟶ X} (hf : IsRepresentableBySpaces f)
    (hX : ∃ (U : Scheme.{u}) (a : (StackInGroupoids.ofScheme U).toSchPseudofunctor ⟶ X),
      SmoothAtlas a) :
    ∃ (W : Scheme.{u}) (c : (StackInGroupoids.ofScheme W).toSchPseudofunctor ⟶ Y),
      SmoothAtlas c := by
  simp only [smoothAtlas_iff_representableProperty] at hX ⊢
  obtain ⟨U, a, ha⟩ := hX
  exact exists_representableProperty_of_isRepresentableBySpaces
    (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints) hf ha

end SmoothAtlas

/-! ### Algebraic stacks -/

variable {X Y Z : StackInGroupoids.{u}}

namespace IsAlgebraicStack

/-- **Stacks representable over an algebraic stack.** If `f : X ⟶ Y` is representable by algebraic
spaces and `Y` is an algebraic stack, then `X` is an algebraic stack. -/
theorem of_isRepresentableBySpaces (hY : IsAlgebraicStack Y)
    {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor} (hf : IsRepresentableBySpaces f) :
    IsAlgebraicStack X where
  diagonal :=
    StackInGroupoids.isRepresentableBySpaces_diagonal_of_isRepresentableBySpaces hf hY.diagonal
  atlas := by
    obtain ⟨V, b, hb⟩ := hY.atlas
    simp only [smoothAtlas_iff_representableProperty] at hb ⊢
    exact exists_representableProperty_of_isRepresentableBySpaces
      (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints) hf hb

/-- **Invariance under equivalence.** A stack in groupoids with a fibrewise equivalence to an
algebraic stack is algebraic. -/
theorem of_equiv (hY : IsAlgebraicStack Y) {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hf : StackInGroupoids.Hom.IsFiberwiseEquiv f) : IsAlgebraicStack X :=
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (f.app S).toFunctor.IsEquivalence :=
    (StackInGroupoids.Hom.isFiberwiseEquiv_iff f).1 hf S.as.unop
  hY.of_isRepresentableBySpaces (.of_isEquivalence f)

/-- **2-fibre products of algebraic stacks** (Stacks, Lemma 94.14.3 (04T2)). For morphisms
`f : X ⟶ Z` and `g : Y ⟶ Z` of algebraic stacks, the 2-fibre product `X ×_Z Y` of stacks in
groupoids is an algebraic stack. Of `Z` only the diagonal is used. -/
@[stacks 04T2]
theorem twoFiberProduct (hX : IsAlgebraicStack X) (hY : IsAlgebraicStack Y)
    (hZ : IsRepresentableBySpaces (StackInGroupoids.diagonal Z))
    (f : X.toSchPseudofunctor ⟶ Z.toSchPseudofunctor)
    (g : Y.toSchPseudofunctor ⟶ Z.toSchPseudofunctor) :
    IsAlgebraicStack (StackInGroupoids.twoFiberProduct f g) where
  diagonal := StackInGroupoids.isRepresentableBySpaces_diagonal_twoFiberProduct hX.diagonal
    hY.diagonal hZ f g
  atlas := by
    obtain ⟨U, a, ha⟩ := hX.atlas
    obtain ⟨V, b, hb⟩ := hY.atlas
    simp only [smoothAtlas_iff_representableProperty] at ha hb ⊢
    exact exists_representableProperty_twoFiberProduct
      (fun _ _ _ hw ↦ hw.smoothSpace_inf_surjectiveOnPoints) ha hb (hZ.of_diagonal _)

end IsAlgebraicStack

/-- Being an algebraic stack is invariant under fibrewise equivalence. -/
theorem isAlgebraicStack_iff_of_isFiberwiseEquiv
    {f : X.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (hf : StackInGroupoids.Hom.IsFiberwiseEquiv f) : IsAlgebraicStack X ↔ IsAlgebraicStack Y := by
  obtain ⟨e, he, -⟩ := StackInGroupoids.Hom.IsFiberwiseEquiv.exists_inv hf
  exact ⟨fun h ↦ h.of_equiv he, fun h ↦ h.of_equiv hf⟩

end TauCeti.AlgebraicGeometry
