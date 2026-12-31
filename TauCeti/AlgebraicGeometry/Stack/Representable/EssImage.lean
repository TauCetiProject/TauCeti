/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.FullyFaithful
public import TauCeti.AlgebraicGeometry.Stack.Representable.SchemeProperty
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.EssImage
import TauCeti.AlgebraicGeometry.Stack.Representable.Equivalence
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat.Inverse

/-!
# Representable properties of fully faithful morphisms

Let `f : X ⟶ Y` be a morphism of stacks in groupoids over schemes which is fully faithful on fibres.
For a scheme `T` and `y : h_T ⟶ Y`, the base change `T ×_Y X` is equivalent to a subsheaf of `h_T`,
the *essential image* of the projection `T ×_Y X ⟶ T`: a morphism `t : V ⟶ T` belongs to it exactly
when the object `y t` of `Y` over `V` is isomorphic to a value of `f`
(`Pseudofunctor.StrongTrans.mem_essImage_twoFiberProduct_fst_iff`). So `f` has a representable
property `P` exactly when all these subsheaves are algebraic spaces with an inclusion into `h_T`
satisfying `P`. This reduces questions about such morphisms, for instance immersions and
monomorphisms, to subsheaves of the functors of points of schemes.

Morphisms fully faithful on fibres can also be cancelled: if `f ≫ g` is representable and `g` is
fully faithful on fibres, then `f` is the base change of `f ≫ g` along `g`, so it is representable.

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `isSheaf_essImage`: the essential image in a sheaf of a morphism fully faithful on fibres is a
  sheaf.
* `Hom.representableProperty_iff_forall_essImage`: the criterion for a property of morphisms of
  algebraic spaces.
* `Hom.representableProperty_presheaf_iff_forall_essImage`: the criterion for a property of
  morphisms of schemes.

In the namespace `TauCeti.AlgebraicGeometry`:

* `IsRepresentableBySpaces.of_comp`: if `f ≫ g` is representable by algebraic spaces and `g` is
  fully faithful on fibres, then `f` is representable by algebraic spaces;
  `RepresentableProperty.of_comp` is the version for a property of morphisms of algebraic spaces.

## References

* [Stacks Project, Section 94.10](https://stacks.math.columbia.edu/tag/03YJ)
-/

public section

open CategoryTheory Bicategory Limits Opposite
open scoped Pseudofunctor.StrongTrans

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry TauCeti.Stack StackInGroupoids

universe u

namespace StackInGroupoids

variable {X Y : StackInGroupoids.{u}}

/-- The essential image in a sheaf `G` of a morphism from a stack in groupoids which is fully
faithful on fibres is a sheaf. -/
theorem isSheaf_essImage {G : Sheaf Scheme.fppfTopology.{u} (Type u)} {q : X.Hom (ofSheaf G)}
    (hq : q.IsFiberwiseFullyFaithful) :
    Presheaf.IsSheaf Scheme.fppfTopology.{u}
      (Pseudofunctor.StrongTrans.essImage.{u + 1, u} q).toFunctor := by
  rw [Hom.isFiberwiseFullyFaithful_iff] at hq
  -- The stack in setoids of `G` is the discrete pseudofunctor of the presheaf `G`.
  let q' : X.toSchPseudofunctor ⟶ Pseudofunctor.ofPresheaf.{u + 1} G.obj := q
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (q'.app S).toFunctor.Full := (hq S.as.unop).1
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (q'.app S).toFunctor.Faithful := (hq S.as.unop).2
  exact (isSheaf_iff_isSheaf_of_type _ _).2
    (Pseudofunctor.StrongTrans.isSheaf_essImage.{u + 1, u} Scheme.fppfTopology q')

namespace Hom

/-- If `f : X ⟶ Y` is fully faithful on fibres, then for every `y : h_T ⟶ Y` the essential image of
`T ×_Y X ⟶ T` is a sheaf, and it presents `T ×_Y X` compatibly with the morphisms to `T`. -/
private lemma exists_presentation_essImage {f : Hom X Y} (hf : f.IsFiberwiseFullyFaithful)
    {T : Scheme.{u}} (y : Hom (ofScheme T) Y) :
    ∃ (hF : Presheaf.IsSheaf Scheme.fppfTopology.{u} (Pseudofunctor.StrongTrans.essImage.{u + 1, u}
        (Stack.twoFiberProduct.fst.{u + 1, u} y f)).toFunctor)
      (φ : (ofSheaf ⟨_, hF⟩).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f),
      (∀ S, (φ.app S).toFunctor.IsEquivalence) ∧
        φ ≫ Stack.twoFiberProduct.fst.{u + 1, u} y f =
          ofSheafMap (G := Scheme.fppfTopology.yoneda.obj T)
            ⟨(Pseudofunctor.StrongTrans.essImage.{u + 1, u}
              (Stack.twoFiberProduct.fst.{u + 1, u} y f)).ι⟩ := by
  -- The projection `q : T ×_Y X ⟶ T` is an equivalence onto its essential image, followed by the
  -- inclusion of the latter.
  let q := Stack.twoFiberProduct.fst.{u + 1, u} y f
  have hq : IsFiberwiseFullyFaithful (X := twoFiberProduct y f) (Y := ofScheme T) q :=
    twoFiberProduct.isFiberwiseFullyFaithful_fst y f hf
  -- The stack of `T` is the discrete pseudofunctor of the presheaf `h_T`.
  let q' : Stack.twoFiberProduct.{u + 1, u} y f ⟶ Pseudofunctor.ofPresheaf.{u + 1} (yoneda.obj T) :=
    q
  have hq₀ := (isFiberwiseFullyFaithful_iff _).1 hq
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (q'.app S).toFunctor.Full := (hq₀ S.as.unop).1
  have (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (q'.app S).toFunctor.Faithful := (hq₀ S.as.unop).2
  let F : Sheaf Scheme.fppfTopology.{u} (Type u) := ⟨_, isSheaf_essImage hq⟩
  let ι : F ⟶ Scheme.fppfTopology.yoneda.obj T :=
    ⟨(Pseudofunctor.StrongTrans.essImage.{u + 1, u} q).ι⟩
  let p : Stack.twoFiberProduct.{u + 1, u} y f ⟶ (ofSheaf F).toSchPseudofunctor :=
    Pseudofunctor.StrongTrans.toEssImage.{u + 1, u} q
  have hp (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (p.app S).toFunctor.IsEquivalence :=
    Pseudofunctor.StrongTrans.isEquivalence_toEssImage_app.{u + 1, u} q' S
  have e : p ≫ ofSheafMap ι ≅ q :=
    eqToIso (by rw [ofSheafMap_def]; rfl) ≪≫
      Pseudofunctor.StrongTrans.toEssImageCompι.{u + 1, u} q
  let E := p.equivalenceOfIsEquivalence
  let φ₀ : (ofSheaf F).toSchPseudofunctor ⟶ Stack.twoFiberProduct.{u + 1, u} y f := E.inv
  have hφ₀ (S : LocallyDiscrete Scheme.{u}ᵒᵖ) : (φ₀.app S).toFunctor.IsEquivalence :=
    E.isEquivalence_inv_app S
  have hE : φ₀ ≫ q = ofSheafMap ι :=
    Pseudofunctor.StrongTrans.eq_of_iso_of_isDiscrete
      (whiskerLeftIso φ₀ e.symm ≪≫ Pseudofunctor.StrongTrans.invCompCompIso p _)
  exact ⟨F.property, φ₀, hφ₀, hE⟩

/-- Let `f : X ⟶ Y` be fully faithful on fibres, and `P` a property of morphisms of algebraic spaces
which respects isomorphisms. Then `f` has the representable property `P` exactly when, for every
scheme `T` and every `y : h_T ⟶ Y`, the subsheaf of `h_T` given by the essential image of
`T ×_Y X ⟶ T` is an algebraic space and its inclusion into `h_T` satisfies `P`. -/
theorem representableProperty_iff_forall_essImage {P : MorphismProperty SchemePresheaf.{u}}
    [P.RespectsIso] {f : Hom X Y} (hf : f.IsFiberwiseFullyFaithful) :
    RepresentableProperty P f ↔ ∀ ⦃T : Scheme.{u}⦄ (y : Hom (ofScheme T) Y),
      Spaces.IsAlgebraicSpace (Pseudofunctor.StrongTrans.essImage.{u + 1, u}
          (Stack.twoFiberProduct.fst.{u + 1, u} y f)).toFunctor ∧
        P (Pseudofunctor.StrongTrans.essImage.{u + 1, u}
          (Stack.twoFiberProduct.fst.{u + 1, u} y f)).ι := by
  refine ⟨fun h T y ↦ ?_, fun h ↦ (representableProperty_iff_forall_exists f).2 fun T y ↦ ?_⟩
  · obtain ⟨hF, φ, _, hφ⟩ := exists_presentation_essImage hf y
    refine ⟨(isRepresentableBySpace_ofPresheaf_iff _).1 ?_, h.prop y φ _ hφ⟩
    rw [← ofSheaf_toSchPseudofunctor ⟨_, hF⟩]
    exact (isRepresentableBySpace_iff_of_isEquivalence φ).2
      ((isRepresentableBySpaces_iff _).1 h.isRepresentableBySpaces y)
  · obtain ⟨hF, φ, hφ, hφι⟩ := exists_presentation_essImage hf y
    exact ⟨⟨_, hF⟩, φ, _, (h y).1, hφ, hφι, (h y).2⟩

/-- Let `f : X ⟶ Y` be fully faithful on fibres, and `Q` a property of morphisms of schemes. Then
`f` has the representable property `Q.presheaf` exactly when, for every scheme `T` and every
`y : h_T ⟶ Y`, the inclusion into `h_T` of the essential image of `T ×_Y X ⟶ T` is representable by
morphisms of schemes with `Q`. -/
theorem representableProperty_presheaf_iff_forall_essImage {Q : MorphismProperty Scheme.{u}}
    {f : Hom X Y} (hf : f.IsFiberwiseFullyFaithful) :
    RepresentableProperty Q.presheaf f ↔ ∀ ⦃T : Scheme.{u}⦄ (y : Hom (ofScheme T) Y),
      Q.presheaf (Pseudofunctor.StrongTrans.essImage.{u + 1, u}
        (Stack.twoFiberProduct.fst.{u + 1, u} y f)).ι := by
  rw [representableProperty_iff_forall_essImage hf]
  refine forall₂_congr fun T y ↦ and_iff_right_of_imp fun h ↦ ?_
  -- A presheaf representable by schemes over `h_T` is represented by a scheme.
  have := (Functor.relativelyRepresentable.yoneda_iff_isRepresentable _).1 h.rep
  exact Spaces.IsAlgebraicSpace.of_isRepresentable _

end Hom

end StackInGroupoids

/-! ### Cancellation of fully faithful morphisms -/

section Cancellation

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

end Cancellation

end TauCeti.AlgebraicGeometry
