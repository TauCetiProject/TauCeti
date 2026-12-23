/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Stack.FullyFaithful
public import TauCeti.AlgebraicGeometry.Stack.Representable.SchemeProperty
public import TauCeti.CategoryTheory.Sites.Descent.Discrete.EssImage
import TauCeti.CategoryTheory.Sites.Descent.StrongTrans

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

## Main declarations

In the namespace `TauCeti.AlgebraicGeometry.StackInGroupoids`:

* `isSheaf_essImage`: the essential image in a sheaf of a morphism fully faithful on fibres is a
  sheaf.
* `Hom.representableProperty_iff_forall_essImage`: the criterion for a property of morphisms of
  algebraic spaces.
* `Hom.representableProperty_presheaf_iff_forall_essImage`: the criterion for a property of
  morphisms of schemes.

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
  rw [isSheaf_iff_isSheaf_of_type, ← Pseudofunctor.isStack_ofPresheaf_iff.{u + 1}]
  exact (Pseudofunctor.isStack_iff_of_isEquivalence
    (Pseudofunctor.StrongTrans.toEssImage.{u + 1, u} q') fun _ ↦ inferInstance).1 X.isStack

namespace Hom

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
  rw [representableProperty_iff_forall_exists]
  refine forall₂_congr fun T y ↦ ?_
  -- The projection `q : T ×_Y X ⟶ T` is an equivalence onto its essential image, followed by the
  -- inclusion of the latter, so the essential image is a presentation of `T ×_Y X`.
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
      (whiskerLeftIso φ₀ e.symm ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso E.counit _ ≪≫ λ_ _)
  refine ⟨fun ⟨F', φ, α, hF', hφ, hα, hP⟩ ↦ ?_, fun h ↦ ⟨F, φ₀, ι, h.1, hφ₀, hE, h.2⟩⟩
  obtain ⟨β, hβ, hβα⟩ := exists_isIso_comp_eq q φ φ₀ hα hE
  have : IsIso β.hom := (sheafToPresheaf _ _).map_isIso β
  refine ⟨hF'.of_iso (asIso β.hom).symm, ?_⟩
  have : β.hom ≫ α.hom = (Pseudofunctor.StrongTrans.essImage.{u + 1, u} q).ι :=
    congrArg (·.hom) hβα
  rw [← this]
  exact (P.cancel_left_of_respectsIso β.hom α.hom).2 hP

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
  have := (h.rep.isPullback (𝟙 (yoneda.obj T))).isIso_fst_of_isIso
  exact (Spaces.IsAlgebraicSpace.yoneda_obj _).of_iso
    (asIso (h.rep.fst (𝟙 (yoneda.obj T))))

end Hom

end StackInGroupoids

end TauCeti.AlgebraicGeometry
