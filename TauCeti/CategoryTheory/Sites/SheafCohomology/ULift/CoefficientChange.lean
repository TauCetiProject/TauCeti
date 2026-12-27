/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Grp.Ulift
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import TauCeti.Algebra.Category.Grp.Adjunctions
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.CategoryTheory.Sites.DenseSubsite.Basic
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Preadditive
public import TauCeti.CategoryTheory.Sites.SheafCohomology.FreeYoneda
public import TauCeti.CategoryTheory.Sites.SheafCohomology.ULift.FreeYoneda

/-!
# Sheaf cohomology does not depend on the universe of the coefficients

Let `(C, J)` be a site whose morphisms live in the universe `v`, and let
`Φ = sheafCompose J AddCommGrpCat.uliftFunctor` be the functor that lifts an abelian sheaf with
values in `AddCommGrpCat.{v}` to one with values in `AddCommGrpCat.{max v w}`. Assume that both
sheafifications exist and that `Φ` commutes with them, as on the small étale site of a scheme. Then
`Φ` is exact and fully faithful, and this file proves that it preserves injective objects as soon
as `C` has an essentially small cover-dense subcategory
(`TauCeti.CategoryTheory.preservesInjectiveObjects_sheafCompose_uliftFunctor`). Consequently `Φ`
induces bijections on all `Ext` groups, and the cohomology of an abelian sheaf `F` is the
cohomology of its universe lift (`CategoryTheory.Sheaf.H.uliftEquiv`):

`Hⁿ(C, F) ≃+ Hⁿ(C, Φ F)`.

The proof of injectivity is Baer's criterion in the form of Mathlib's
`CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp`: an object of a Grothendieck
abelian category is injective as soon as maps into it extend along the subobjects of a separator.
Let `G : D ⥤ C` be cover-dense with `D` essentially small. The free abelian sheaves `ℤ[G Y]`, for
`Y` in a small model of `D`, are lifted by `Φ` to the free abelian sheaves on the universe lifts of
the representable presheaves
(`TauCeti.CategoryTheory.sheafComposeUliftFunctorFreeYonedaSheafIso`), which corepresent sections.
So the lift of their coproduct is a separator, since a morphism of sheaves vanishes when it
vanishes on sections over the objects `G Y`. A subobject `M` of the lift `Φ F` of a sheaf is again
a lift: it is the image of the lift of a morphism from a small coproduct of the sheaves `ℤ[G Y]`,
indexed by the sections of `F` whose lifts lie in `M`, and `Φ` preserves images
(`TauCeti.CategoryTheory.exists_iso_sheafCompose_uliftFunctor_map_of_mono`). Since `Φ` is full,
maps from `M` into the lift of an injective sheaf extend.

## Main declarations

* `TauCeti.CategoryTheory.sheafComposeUliftFunctorFreeYonedaSheafIso`: the lift of `ℤ[X]` is the
  free abelian sheaf on the universe lift of the representable presheaf of `X`.
* `TauCeti.CategoryTheory.exists_iso_sheafCompose_uliftFunctor_map_of_mono`: subobjects of lifted
  sheaves are lifted sheaves.
* `TauCeti.CategoryTheory.preservesInjectiveObjects_sheafCompose_uliftFunctor`: the lift preserves
  injective objects.
* `TauCeti.CategoryTheory.mapExt_sheafCompose_uliftFunctor_bijective`: the lift induces bijections
  on `Ext` groups.
* `CategoryTheory.Sheaf.H.uliftEquiv`: `Hⁿ(C, F) ≃+ Hⁿ(C, Φ F)`.

## References

* A. Grothendieck, *Sur quelques points d'algèbre homologique*, Tôhoku Math. J. 9 (1957), §1.10,
  for Baer's criterion in Grothendieck abelian categories.
-/

public noncomputable section

open CategoryTheory Limits Opposite Abelian

universe t t' w v u v₁ u₁

namespace TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)

/-! ### The universe lift of a free abelian sheaf -/

section FreeYoneda

variable [HasSheafify J AddCommGrpCat.{v}] [HasSheafify J AddCommGrpCat.{max v w}]
  [J.HasSheafCompose AddCommGrpCat.uliftFunctor.{w, v}]
  [J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, v}]

/-- The universe lift of abelian sheaves is right exact, since it commutes with sheafification. -/
instance preservesFiniteColimits_sheafCompose_uliftFunctor :
    PreservesFiniteColimits (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}) :=
  ⟨fun K _ _ ↦ Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification _ K⟩

/-- **The universe lift of a free abelian sheaf.** Lifting the coefficient universe of the free
abelian sheaf `ℤ[X]` on an object `X` gives the free abelian sheaf on the universe lift of the
representable presheaf of `X`. -/
def sheafComposeUliftFunctorFreeYonedaSheafIso (X : C) :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj ((freeYonedaSheafFunctor J).obj X) ≅
      (uliftFreeYonedaSheafFunctor.{w} J).obj X :=
  ((sheafComposeNatIso J AddCommGrpCat.uliftFunctor.{w, v} (sheafificationAdjunction J _)
      (sheafificationAdjunction J _)).app (yoneda.obj X ⋙ AddCommGrpCat.free)).symm ≪≫
    (presheafToSheaf J _).mapIso (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (yoneda.obj X) AddCommGrpCat.freeCompUliftFunctorIso.{v, w} ≪≫
      (Functor.associator _ _ _).symm)

variable {J} in
/-- Morphisms out of the universe lift of `ℤ[X]` are the sections over `X`. -/
private def liftSectionsEquiv (X : C) (N : Sheaf J AddCommGrpCat.{max v w}) :
    ((sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj ((freeYonedaSheafFunctor J).obj X) ⟶
      N) ≃ N.obj.obj (op X) where
  toFun φ := uliftFreeYonedaSheafSectionsEquiv J X N
    ((sheafComposeUliftFunctorFreeYonedaSheafIso J X).inv ≫ φ)
  invFun x := (sheafComposeUliftFunctorFreeYonedaSheafIso J X).hom ≫
    (uliftFreeYonedaSheafSectionsEquiv J X N).symm x
  left_inv φ := by
    dsimp only
    rw [AddEquiv.symm_apply_apply, Iso.hom_inv_id_assoc]
  right_inv x := by
    dsimp only
    rw [Iso.inv_hom_id_assoc, AddEquiv.apply_symm_apply]

variable {J} in
private lemma liftSectionsEquiv_comp {X : C} {N N' : Sheaf J AddCommGrpCat.{max v w}}
    (φ : (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj
      ((freeYonedaSheafFunctor J).obj X) ⟶ N) (f : N ⟶ N') :
    liftSectionsEquiv X N' (φ ≫ f) = f.hom.app (op X) (liftSectionsEquiv X N φ) := by
  simp only [liftSectionsEquiv, Equiv.coe_fn_mk]
  rw [← Category.assoc, uliftFreeYonedaSheafSectionsEquiv_naturality_right]

end FreeYoneda

/-! ### Subobjects of lifted sheaves -/

section Injective

variable [HasSheafify J AddCommGrpCat.{v}] [HasSheafify J AddCommGrpCat.{max v w}]
  [J.HasSheafCompose AddCommGrpCat.uliftFunctor.{w, v}]
  [J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, v}]

variable {J} in
/-- **Subobjects of lifted sheaves are lifted sheaves.** Let `G : D ⥤ C` be cover-dense, with
`D` small. Every subobject `m : M ⟶ Φ F` of the universe lift of an abelian sheaf `F` is, up to
isomorphism, the lift of a subobject `ι : F' ⟶ F`.

The sheaf `F'` is the image of the morphism to `F` from the coproduct of the free sheaves
`ℤ[G Y]` indexed by the sections `g` of `F` over the objects `G Y` whose lifts lie in `M`. Its lift
is the image of the lifted morphism, because `Φ` preserves images, and that image is `M`, because
`M` is generated by its sections over the objects `G Y`. -/
theorem exists_iso_sheafCompose_uliftFunctor_map_of_mono {D : Type v} [Category.{v₁} D]
    (G : D ⥤ C) [G.IsCoverDense J] {F : Sheaf J AddCommGrpCat.{v}}
    {M : Sheaf J AddCommGrpCat.{max v w}}
    (m : M ⟶ (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj F) [Mono m] :
    ∃ (F' : Sheaf J AddCommGrpCat.{v}) (ι : F' ⟶ F)
      (e : (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj F' ≅ M),
      e.hom ≫ m = (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).map ι := by
  let Φ := sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}
  -- The sections of `F` over the objects `G Y` whose lifts are sections of `M`.
  let T := Σ Y : D, {g : F.obj.obj (op (G.obj Y)) // ∃ x, m.hom.app _ x = ULift.up g}
  let Z : T → Sheaf J AddCommGrpCat.{v} := fun i ↦ (freeYonedaSheafFunctor J).obj (G.obj i.1)
  let ψ (i : T) : Φ.obj (Z i) ⟶ M := (liftSectionsEquiv _ M).symm i.2.property.choose
  -- Instance search for these colimits times out through unrelated instances.
  have : HasColimitsOfShape (Discrete T) (Sheaf J AddCommGrpCat.{v}) :=
    Sheaf.instHasColimitsOfShape
  have : PreservesColimitsOfShape (Discrete T) Φ :=
    Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification _ _
  let hc := isColimitCofanMkObjOfIsColimit Φ _ _ (coproductIsCoproduct Z)
  let P : Φ.obj (∐ Z) ⟶ M := Cofan.IsColimit.desc hc ψ
  let φ : ∐ Z ⟶ F := Sigma.desc fun i ↦ Φ.preimage (ψ i ≫ m)
  have hP (i : T) : Φ.map (Sigma.ι Z i) ≫ P = ψ i := Cofan.IsColimit.fac hc ψ i
  have hPm : P ≫ m = Φ.map φ := Cofan.IsColimit.hom_ext hc _ _ fun i ↦ by
    -- The injections of the lifted cofan are the lifts of the coproduct injections.
    change Φ.map (Sigma.ι Z i) ≫ P ≫ m = Φ.map (Sigma.ι Z i) ≫ Φ.map φ
    rw [reassoc_of% hP i, ← Φ.map_comp, Sigma.ι_comp_desc, Functor.map_preimage]
  have hinj (Y : D) : Function.Injective (m.hom.app (op (G.obj Y))) := by
    have : Mono m.hom := (sheafToPresheaf J _).map_mono m
    exact (AddCommGrpCat.mono_iff_injective _).1 inferInstance
  have : Epi P := ⟨fun {N'} f₁ f₂ h ↦ Functor.IsCoverDense.hom_ext G fun Y ↦
      ConcreteCategory.hom_ext _ _ fun x ↦ by
    let i : T := ⟨Y, ⟨(m.hom.app _ x).down, x, rfl⟩⟩
    have hψ : liftSectionsEquiv _ M (ψ i) = x :=
      (Equiv.apply_symm_apply _ _).trans (hinj Y i.2.property.choose_spec)
    have h' : liftSectionsEquiv _ N' (ψ i ≫ f₁) = liftSectionsEquiv _ N' (ψ i ≫ f₂) := by
      rw [← hP i, Category.assoc, h, Category.assoc]
    rwa [liftSectionsEquiv_comp, liftSectionsEquiv_comp, hψ] at h'⟩
  let F₁ : StrongEpiMonoFactorisation (Φ.map φ) :=
    { I := Φ.obj (image φ)
      m := Φ.map (image.ι φ)
      e := Φ.map (factorThruImage φ)
      fac := by rw [← Φ.map_comp, Limits.image.fac]
      e_strong_epi := strongEpi_of_epi _ }
  let F₂ : StrongEpiMonoFactorisation (Φ.map φ) :=
    { I := M
      m := m
      e := P
      fac := hPm
      e_strong_epi := strongEpi_of_epi _ }
  exact ⟨image φ, image.ι φ, F₁.toMonoIsImage.isoExt F₂.toMonoIsImage,
    IsImage.isoExt_hom_m _ _⟩

variable {J} in
/-- **Lifting the coefficient universe preserves injective sheaves.** Let `G : D ⥤ C` be a
cover-dense functor from an essentially small category. Then the universe lift of an injective
abelian sheaf with values in `AddCommGrpCat.{v}` is injective among abelian sheaves with values in
`AddCommGrpCat.{max v w}`.

By Baer's criterion (`CategoryTheory.IsGrothendieckAbelian.generatingMonomorphisms_rlp`), it
suffices to extend maps along the subobjects of a separator; the lift of the coproduct of the free
sheaves on the objects of a small model of `D` is a separator, and its subobjects are lifts by
`TauCeti.CategoryTheory.exists_iso_sheafCompose_uliftFunctor_map_of_mono`. -/
theorem preservesInjectiveObjects_sheafCompose_uliftFunctor {D : Type u₁} [Category.{v₁} D]
    (G : D ⥤ C) [G.IsCoverDense J] [EssentiallySmall.{v} D]
    [IsGrothendieckAbelian.{t} (Sheaf J AddCommGrpCat.{max v w})] :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).PreservesInjectiveObjects where
  injective_obj {I} _ := by
    let Φ := sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}
    let G' := (equivSmallModel.{v} D).inverse ⋙ G
    let Z : SmallModel.{v} D → Sheaf J AddCommGrpCat.{v} :=
      fun k ↦ (freeYonedaSheafFunctor J).obj (G'.obj k)
    have : HasColimitsOfShape (Discrete (SmallModel.{v} D)) (Sheaf J AddCommGrpCat.{v}) :=
      Sheaf.instHasColimitsOfShape
    have : PreservesColimitsOfShape (Discrete (SmallModel.{v} D)) Φ :=
      Functor.preservesColimitsOfShape_sheafCompose_of_preservesSheafification _ _
    let hc := isColimitCofanMkObjOfIsColimit Φ _ _ (coproductIsCoproduct Z)
    have hsep : IsSeparator (Φ.obj (∐ Z)) := isSeparator_of_isColimit_cofan
      (fun N N' f₁ f₂ h ↦ Functor.IsCoverDense.hom_ext G' fun k ↦
        ConcreteCategory.hom_ext _ _ fun x ↦ by
        have h' := congrArg (liftSectionsEquiv _ N')
          (h _ (ObjectProperty.ofObj_apply _ k) ((liftSectionsEquiv _ N).symm x))
        rwa [liftSectionsEquiv_comp, liftSectionsEquiv_comp, Equiv.apply_symm_apply] at h') hc
    rw [injective_iff_rlp_monomorphisms_zero,
      ← IsGrothendieckAbelian.generatingMonomorphisms_rlp hsep]
    rintro _ _ _ ⟨S⟩
    refine ⟨fun {f g} sq ↦ ?_⟩
    obtain ⟨F', ι, e, he⟩ := exists_iso_sheafCompose_uliftFunctor_map_of_mono G' S.arrow
    have : Mono ι := Φ.mono_of_mono_map (by rw [← he]; infer_instance)
    let f₀ := Φ.preimage (e.hom ≫ f)
    exact ⟨⟨{
      l := Φ.map (Injective.factorThru f₀ ι)
      fac_left := by
        rw [← cancel_epi e.hom, ← Category.assoc, he, ← Φ.map_comp, Injective.comp_factorThru,
          Functor.map_preimage]
      fac_right := (isZero_zero _).eq_of_tgt _ _ }⟩⟩

end Injective

/-! ### Cohomology -/

section Cohomology

variable [HasSheafify J AddCommGrpCat.{v}] [HasSheafify J AddCommGrpCat.{max v w}]
  [J.HasSheafCompose AddCommGrpCat.uliftFunctor.{w, v}]
  [J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, v}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{t'} (Sheaf J AddCommGrpCat.{max v w})]
  [(sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).PreservesInjectiveObjects]

/-- **Lifting the coefficient universe induces bijections on `Ext`.** If the universe lift of
abelian sheaves preserves injective objects, as it does in the presence of an essentially small
cover-dense subcategory
(`TauCeti.CategoryTheory.preservesInjectiveObjects_sheafCompose_uliftFunctor`), then it induces
bijections `Extⁿ(X, Y) → Extⁿ(Φ X, Φ Y)`. -/
theorem mapExt_sheafCompose_uliftFunctor_bijective (X Y : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    Function.Bijective
      ((sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).mapExtAddHom X Y n) :=
  Functor.mapExt_bijective_of_preservesInjectiveObjects _ X Y n

/-- The universe lift of the constant sheaf `ℤ` is the constant sheaf `ℤ`. -/
def sheafComposeUliftFunctorConstantSheafIso :
    (sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj
        ((constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ))) ≅
      (constantSheaf J AddCommGrpCat.{max v w}).obj (AddCommGrpCat.of (ULift.{max v w} ℤ)) :=
  (constantCommuteCompose J AddCommGrpCat.uliftFunctor.{w, v}).app _ ≪≫
    (constantSheaf J _).mapIso
      (AddEquiv.ulift.trans (AddEquiv.ulift.trans AddEquiv.ulift.symm)).toAddCommGrpIso

end Cohomology

end TauCeti.CategoryTheory

namespace CategoryTheory.Sheaf.H

open TauCeti.CategoryTheory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [HasSheafify J AddCommGrpCat.{v}] [HasSheafify J AddCommGrpCat.{max v w}]
  [J.HasSheafCompose AddCommGrpCat.uliftFunctor.{w, v}]
  [J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, v}]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{v})] [HasExt.{t} (Sheaf J AddCommGrpCat.{v})]
  [HasExt.{t'} (Sheaf J AddCommGrpCat.{max v w})]
  [(sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).PreservesInjectiveObjects]

/-- **Sheaf cohomology does not depend on the universe of the coefficients.** If the universe lift
`Φ` of abelian sheaves preserves injective objects
(`TauCeti.CategoryTheory.preservesInjectiveObjects_sheafCompose_uliftFunctor`), then
`Hⁿ(C, F) ≃+ Hⁿ(C, Φ F)`, through the map that `Φ` induces on `Ext` groups and the identification
of the lift of the constant sheaf `ℤ` with the constant sheaf `ℤ`. -/
def uliftEquiv (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) :
    F.H.{t} n ≃+ ((sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).obj F).H.{t'} n :=
  (AddEquiv.ofBijective _ (mapExt_sheafCompose_uliftFunctor_bijective J _ F n)).trans
    (TauCeti.extAddEquivOfIso (sheafComposeUliftFunctorConstantSheafIso J) (Iso.refl _) n)

/-- The isomorphism `CategoryTheory.Sheaf.H.uliftEquiv` applies the universe lift to a class and
precomposes with the identification of the constant sheaves `ℤ`. -/
lemma uliftEquiv_apply (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (x : F.H.{t} n) :
    uliftEquiv F n x = (Ext.mk₀ (sheafComposeUliftFunctorConstantSheafIso J).inv).comp
      ((sheafCompose J AddCommGrpCat.uliftFunctor.{w, v}).mapExtAddHom _ F n x) (zero_add n) := by
  simp [uliftEquiv]

end CategoryTheory.Sheaf.H
