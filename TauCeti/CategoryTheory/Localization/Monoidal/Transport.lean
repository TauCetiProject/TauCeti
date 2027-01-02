/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Localization.Monoidal.Basic
import Mathlib.CategoryTheory.Localization.Monoidal.Braided
import Mathlib.CategoryTheory.Localization.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.Transport
import TauCeti.CategoryTheory.Localization.Predicate

/-!
# Monoidal structures on a given localization

Let `L : C ⥤ D` be a localization functor for a class `W` of morphisms of a monoidal category `C`.
If `W` is stable under tensor products, Mathlib's `CategoryTheory.LocalizedMonoidal L W ε`, which is
`D` by definition, has a monoidal structure. Its tensor product is a chosen lift of the tensor
product of `C`. In practice `D` often has a tensor product already. For example, `D` is a derived
category and the tensor product is a left derived functor. The two are isomorphic, but not equal by
definition. This file takes the tensor product on `D` as given, and constructs a monoidal structure
whose tensor product is the given one by definition.

* Let `T : D ⥤ D ⥤ D` be a bifunctor with natural isomorphisms `T (L X, L Y) ≅ L (X ⊗ Y)`. Then `D`
  has a monoidal structure with tensor product `T`, and `L` is a monoidal functor. The existence of
  `T` implies that the class of morphisms inverted by `L` is stable under tensor products, so this
  is not a hypothesis on `W`.
* Let `D` have a monoidal structure such that `L` is monoidal. If `C` is braided, then `D` is
  braided, and `L` is a braided functor. If `C` is symmetric, then so is `D`.

The constructions compare `D` with `LocalizedMonoidal L W ε`, and use Mathlib's
`CategoryTheory.Monoidal.induced` and `CategoryTheory.Localization.Monoidal.functorMonoidalOfComp`.
The latter makes a functor out of a monoidal localization monoidal, and
`TauCeti/CategoryTheory/Localization/Monoidal/Unique.lean` proves that this structure on the functor
is unique. In those statements the target of the localization functor is monoidal from the start.

## Main definitions

* `CategoryTheory.Localization.Monoidal.monoidalCategoryOfBifunctor`: the monoidal structure on `D`
  with tensor product `T`.
* `CategoryTheory.Localization.Monoidal.functorMonoidalOfBifunctor`: for this structure, `L` is
  monoidal.
* `CategoryTheory.Localization.Monoidal.braidedCategoryOfIsLocalization`: the braiding on the target
  of a monoidal localization functor.
* `CategoryTheory.Localization.Monoidal.functorBraidedOfIsLocalization`: for this braiding, `L` is
  braided.
* `CategoryTheory.Localization.Monoidal.symmetricCategoryOfIsLocalization`: this braiding is
  symmetric if the one of `C` is.

## Main results

* `CategoryTheory.Localization.Monoidal.isMonoidal_inverseImage_isomorphisms`: if the tensor product
  of `C` descends along `L`, then the morphisms inverted by `L` are stable under tensor products.

## References

The monoidal structure on the localized category is due to J. Riou and D. Asgeirsson, in
`Mathlib/CategoryTheory/Localization/Monoidal`.
-/

public section

open CategoryTheory MonoidalCategory Functor MorphismProperty

namespace CategoryTheory.Localization.Monoidal

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] (L : C ⥤ D)

omit [MonoidalCategory C] in
private theorem isLocalizationInverted (W : MorphismProperty C) [L.IsLocalization W] :
    L.IsLocalization ((isomorphisms D).inverseImage L) :=
  IsLocalization.of_le L (W₁ := W) (fun _ _ f hf ↦ Localization.inverts L W f hf)
    (fun _ _ _ hf ↦ hf)

/-- If the tensor product of `C` descends along `L : C ⥤ D` to a bifunctor on `D`, then the class of
morphisms inverted by `L` is stable under tensor products. -/
theorem isMonoidal_inverseImage_isomorphisms (T : D ⥤ D ⥤ D)
    (e : (((whiskeringLeft₂ D).obj L).obj L).obj T ≅
      curriedTensor C ⋙ (whiskeringRight C C D).obj L) :
    ((isomorphisms D).inverseImage L).IsMonoidal where
  whiskerLeft X _ _ g (_ : IsIso (L.map g)) :=
    (NatIso.isIso_map_iff (e.app X) g).1 (inferInstanceAs (IsIso ((T.obj (L.obj X)).map (L.map g))))
  whiskerRight f (_ : IsIso (L.map f)) Y :=
    (NatIso.isIso_map_iff (((flipFunctor _ _ _).mapIso e).app Y) f).1
      (inferInstanceAs (IsIso ((T.flip.obj (L.obj Y)).map (L.map f))))

variable (W : MorphismProperty C) [L.IsLocalization W] (T : D ⥤ D ⥤ D)
  (e : (((whiskeringLeft₂ D).obj L).obj L).obj T ≅
    curriedTensor C ⋙ (whiskeringRight C C D).obj L)
  {unit : D} (ε : L.obj (𝟙_ C) ≅ unit)

section Aux

variable [W.IsMonoidal]

/-- The identity functor of `D`, with values in the localized monoidal category. The latter is `D`
with another name, and the statements about it below are statements about `D` by definition. -/
private def toLocalizedMonoidal : D ⥤ LocalizedMonoidal L W ε := 𝟭 D

local notation "I" => toLocalizedMonoidal L W ε

private instance : (I).Full := inferInstanceAs (𝟭 D).Full

private instance : (I).Faithful := inferInstanceAs (𝟭 D).Faithful

private noncomputable instance : (L ⋙ I).Monoidal :=
  inferInstanceAs (toMonoidalCategory L W ε).Monoidal

/-- The unit of the localized monoidal category is `unit`. -/
private noncomputable def unitIso : 𝟙_ (LocalizedMonoidal L W ε) ≅ (I).obj unit := Iso.refl _

/-- The tensor product of the localized monoidal category is isomorphic to `T`. -/
private noncomputable def tensorIso : tensorBifunctor L W ε ≅ T :=
  letI F := curriedTensor C ⋙ (whiskeringRight C C D).obj L
  letI : Lifting₂ L L W W F T := ⟨e⟩
  lift₂NatIso L L W W F F (lift₂ F (isInvertedBy₂ L W ε) L L) T (Iso.refl F)

/-- The components of `tensorIso`. -/
private noncomputable def tensorObjIso (X Y : D) :
    (I).obj X ⊗ (I).obj Y ≅ (I).obj ((T.obj X).obj Y) :=
  ((tensorIso L W T e ε).app X).app Y

local notation "m" => tensorObjIso L W T e ε

@[reassoc]
private lemma tensorObjIso_naturality_left {X₁ X₂ : D} (f : X₁ ⟶ X₂) (Y : D) :
    (I).map f ▷ (I).obj Y ≫ (m X₂ Y).hom = (m X₁ Y).hom ≫ (I).map ((T.map f).app Y) :=
  NatTrans.congr_app ((tensorIso L W T e ε).hom.naturality f) Y

@[reassoc]
private lemma tensorObjIso_naturality_right (X : D) {Y₁ Y₂ : D} (g : Y₁ ⟶ Y₂) :
    (I).obj X ◁ (I).map g ≫ (m X Y₂).hom = (m X Y₁).hom ≫ (I).map ((T.obj X).map g) :=
  ((tensorIso L W T e ε).hom.app X).naturality g

/-- On the objects in the image of `L`, the isomorphism `tensorObjIso` is given by `e`. -/
private lemma tensorObjIso_hom_comp_map (X Y : C) :
    (m (L.obj X) (L.obj Y)).hom ≫ (I).map ((e.hom.app X).app Y) = LaxMonoidal.μ (L ⋙ I) X Y := by
  let F := curriedTensor C ⋙ (whiskeringRight C C D).obj L
  let : Lifting₂ L L W W F T := ⟨e⟩
  have h := lift₂NatTrans_app_app L L W W F F (lift₂ F (isInvertedBy₂ L W ε) L L) T (𝟙 F) X Y
  rw [NatTrans.id_app, NatTrans.id_app, Category.id_comp] at h
  -- The equation `h` is in `D` and the goal in the localized monoidal category, hence `exact`.
  exact congr($h ≫ (e.hom.app X).app Y).trans ((Category.assoc _ _ _).trans
    (congr(_ ≫ $(NatTrans.congr_app (e.app X).inv_hom_id Y)).trans (Category.comp_id _)))

/-- The tensor product `T`, with the associator and the unitors of the localized monoidal
category. -/
@[instance_reducible]
private noncomputable def monoidalCategoryStruct' : MonoidalCategoryStruct D where
  tensorObj X Y := (T.obj X).obj Y
  whiskerLeft X _ _ g := (T.obj X).map g
  whiskerRight f Y := (T.map f).app Y
  tensorUnit := unit
  associator X Y Z := (I).preimageIso (((m _ _).symm ≪≫ ((m _ _).symm ⊗ᵢ .refl _)) ≪≫
    α_ ((I).obj X) ((I).obj Y) ((I).obj Z) ≪≫ ((.refl _ ⊗ᵢ m _ _) ≪≫ m _ _))
  leftUnitor X := (I).preimageIso (((m unit X).symm ≪≫ ((unitIso L W ε).symm ⊗ᵢ .refl _)) ≪≫
    λ_ ((I).obj X))
  rightUnitor X := (I).preimageIso (((m X unit).symm ≪≫ (.refl _ ⊗ᵢ (unitIso L W ε).symm)) ≪≫
    ρ_ ((I).obj X))

/-- The identity functor preserves the data of `monoidalCategoryStruct'`. -/
private noncomputable def inducingFunctorData :
    letI := monoidalCategoryStruct' L W T e ε
    Monoidal.InducingFunctorData I :=
  letI := monoidalCategoryStruct' L W T e ε
  { μIso X Y := m X Y
    whiskerLeft_eq X {Y₁ Y₂} f :=
      (Iso.eq_inv_comp _).2 (tensorObjIso_naturality_right L W T e ε X f).symm
    whiskerRight_eq f Y :=
      (Iso.eq_inv_comp _).2 (tensorObjIso_naturality_left L W T e ε f Y).symm
    tensorHom_eq {X₁ Y₁ X₂ Y₂} f g := by
      rw [Iso.eq_inv_comp, tensorHom_def, Category.assoc, tensorObjIso_naturality_right,
        tensorObjIso_naturality_left_assoc]
      exact congr(_ ≫ $((I).map_comp _ _))
    εIso := unitIso L W ε
    associator_eq X Y Z := (I).map_preimage _
    leftUnitor_eq X := (I).map_preimage _
    rightUnitor_eq X := (I).map_preimage _ }

/-- `monoidalCategoryOfBifunctor` for a class `W` that is stable under tensor products. -/
@[instance_reducible]
private noncomputable def monoidalCategory' : MonoidalCategory D :=
  letI := monoidalCategoryStruct' L W T e ε
  Monoidal.induced I (inducingFunctorData L W T e ε)

/-- The identity functor is monoidal for `monoidalCategory'`. -/
@[instance_reducible]
private noncomputable def monoidalToLocalizedMonoidal :
    letI := monoidalCategory' L W T e ε
    (I).Monoidal :=
  letI := monoidalCategoryStruct' L W T e ε
  Monoidal.fromInducedMonoidal I (inducingFunctorData L W T e ε)

/-- `functorMonoidalOfBifunctor` for a class `W` that is stable under tensor products. The laws hold
because they hold after composition with the identity functor to the localized monoidal category. -/
private noncomputable def functorCoreMonoidal' :
    letI := monoidalCategory' L W T e ε
    L.CoreMonoidal :=
  letI := monoidalCategory' L W T e ε
  letI := monoidalToLocalizedMonoidal L W T e ε
  have hμ (X Y : C) : LaxMonoidal.μ (L ⋙ I) X Y =
      LaxMonoidal.μ (I) (L.obj X) (L.obj Y) ≫ (I).map ((e.app X).app Y).hom :=
    (tensorObjIso_hom_comp_map L W T e ε X Y).symm
  -- The unit comparison of `I` is the identity, and the one of `L ⋙ I` is `ε.inv`.
  have hε : LaxMonoidal.ε (L ⋙ I) = LaxMonoidal.ε (I) ≫ (I).map ε.inv :=
    (Category.id_comp _).symm
  { εIso := ε.symm
    μIso X Y := (e.app X).app Y
    μIso_hom_natural_left f Y := NatTrans.congr_app (e.hom.naturality f) Y
    μIso_hom_natural_right X f := (e.hom.app X).naturality f
    associativity X Y Z := by
      apply (I).map_injective
      have h := LaxMonoidal.associativity (L ⋙ I) X Y Z
      simp only [hμ, comp_whiskerRight, Category.assoc] at h
      rw [← cancel_epi (LaxMonoidal.μ (I) (L.obj X ⊗ L.obj Y) (L.obj Z)),
        ← cancel_epi (LaxMonoidal.μ (I) (L.obj X) (L.obj Y) ▷ (I).obj (L.obj Z))]
      simpa using h
    left_unitality X := by
      apply (I).map_injective
      have h := LaxMonoidal.left_unitality (L ⋙ I) X
      simp only [hμ, hε, comp_whiskerRight, Category.assoc] at h
      rw [← cancel_epi (LaxMonoidal.μ (I) (𝟙_ D) (L.obj X)),
        ← cancel_epi (LaxMonoidal.ε (I) ▷ (I).obj (L.obj X))]
      simpa using h
    right_unitality X := by
      apply (I).map_injective
      have h := LaxMonoidal.right_unitality (L ⋙ I) X
      simp only [hμ, hε, Category.assoc] at h
      rw [← cancel_epi (LaxMonoidal.μ (I) (L.obj X) (𝟙_ D)),
        ← cancel_epi ((I).obj (L.obj X) ◁ LaxMonoidal.ε (I))]
      simpa using h }

end Aux

/-- The monoidal structure of `monoidalCategoryOfBifunctor`, not in unfolded form. -/
@[instance_reducible]
private noncomputable def monoidalCategoryAux : MonoidalCategory D :=
  have := isMonoidal_inverseImage_isomorphisms L T e
  have := isLocalizationInverted L W
  monoidalCategory' L ((isomorphisms D).inverseImage L) T e ε

/-- The associator of `monoidalCategoryOfBifunctor`. On the image of `L` it is computed by
`Functor.LaxMonoidal.associativity`, for the monoidal structure `functorMonoidalOfBifunctor`. -/
noncomputable def associatorOfBifunctor (X Y Z : D) :
    (T.obj ((T.obj X).obj Y)).obj Z ≅ (T.obj X).obj ((T.obj Y).obj Z) :=
  -- The associator does not depend on the unit object, so any choice of it will do.
  (monoidalCategoryAux L W T e (Iso.refl _)).associator X Y Z

/-- The left unitor of `monoidalCategoryOfBifunctor`. On the image of `L` it is computed by
`Functor.LaxMonoidal.left_unitality`, for the monoidal structure `functorMonoidalOfBifunctor`. -/
noncomputable def leftUnitorOfBifunctor (X : D) : (T.obj unit).obj X ≅ X :=
  (monoidalCategoryAux L W T e ε).leftUnitor X

/-- The right unitor of `monoidalCategoryOfBifunctor`. On the image of `L` it is computed by
`Functor.LaxMonoidal.right_unitality`, for the monoidal structure `functorMonoidalOfBifunctor`. -/
noncomputable def rightUnitorOfBifunctor (X : D) : (T.obj X).obj unit ≅ X :=
  (monoidalCategoryAux L W T e ε).rightUnitor X

-- The body is exposed, so that the tensor product and the unit object are `T` and `unit` by
-- definition. The laws are proved by `by exact`, since an exposed term cannot refer to the private
-- `monoidalCategoryAux`.
/-- Let `L : C ⥤ D` be a localization functor from a monoidal category, let `T : D ⥤ D ⥤ D` be a
bifunctor with natural isomorphisms `e : T (L X, L Y) ≅ L (X ⊗ Y)`, and let `ε : L (𝟙_ C) ≅ unit`.
This is the monoidal structure on `D` with tensor product `T` and with unit object `unit`. The
functor `L` is monoidal with respect to it, see `functorMonoidalOfBifunctor`. -/
@[expose, instance_reducible]
noncomputable def monoidalCategoryOfBifunctor : MonoidalCategory D where
  tensorObj X Y := (T.obj X).obj Y
  whiskerLeft X _ _ g := (T.obj X).map g
  whiskerRight f Y := (T.map f).app Y
  tensorUnit := unit
  associator := associatorOfBifunctor L W T e
  leftUnitor := leftUnitorOfBifunctor L W T e ε
  rightUnitor := rightUnitorOfBifunctor L W T e ε
  tensorHom_def := by exact (monoidalCategoryAux L W T e ε).tensorHom_def
  id_tensorHom_id := by exact (monoidalCategoryAux L W T e ε).id_tensorHom_id
  tensorHom_comp_tensorHom := by exact (monoidalCategoryAux L W T e ε).tensorHom_comp_tensorHom
  whiskerLeft_id := by exact (monoidalCategoryAux L W T e ε).whiskerLeft_id
  id_whiskerRight := by exact (monoidalCategoryAux L W T e ε).id_whiskerRight
  associator_naturality := by exact (monoidalCategoryAux L W T e ε).associator_naturality
  leftUnitor_naturality := by exact (monoidalCategoryAux L W T e ε).leftUnitor_naturality
  rightUnitor_naturality := by exact (monoidalCategoryAux L W T e ε).rightUnitor_naturality
  pentagon := by exact (monoidalCategoryAux L W T e ε).pentagon
  triangle := by exact (monoidalCategoryAux L W T e ε).triangle

/-- The localization functor `L` is monoidal with respect to `monoidalCategoryOfBifunctor`. Its
structure isomorphisms are the given isomorphisms `e` and `ε`. -/
@[instance_reducible]
noncomputable def functorMonoidalOfBifunctor :
    letI := monoidalCategoryOfBifunctor L W T e ε
    L.Monoidal :=
  have := isMonoidal_inverseImage_isomorphisms L T e
  have := isLocalizationInverted L W
  letI := monoidalCategoryOfBifunctor L W T e ε
  (functorCoreMonoidal' L ((isomorphisms D).inverseImage L) T e ε).toMonoidal

/-- The unit comparison `unit ⟶ L (𝟙_ C)` of `functorMonoidalOfBifunctor` is the inverse of the
given isomorphism `ε`. -/
@[reassoc]
theorem functorMonoidalOfBifunctor_ε :
    letI := monoidalCategoryOfBifunctor L W T e ε
    letI := functorMonoidalOfBifunctor L W T e ε
    LaxMonoidal.ε L = ε.inv :=
  (rfl)

/-- The tensor comparison `T (L X, L Y) ⟶ L (X ⊗ Y)` of `functorMonoidalOfBifunctor` is the given
isomorphism `e`. -/
@[reassoc]
theorem functorMonoidalOfBifunctor_μ (X Y : C) :
    letI := monoidalCategoryOfBifunctor L W T e ε
    letI := functorMonoidalOfBifunctor L W T e ε
    LaxMonoidal.μ L X Y = (e.hom.app X).app Y :=
  (rfl)

section Braided

variable [MonoidalCategory D] [L.Monoidal]

section Aux

variable [W.IsMonoidal]

private noncomputable instance : Lifting L W (toMonoidalCategory L W ε)
    (toLocalizedMonoidal L W ε) := ⟨Iso.refl _⟩

private noncomputable instance : (toLocalizedMonoidal L W ε).Monoidal :=
  functorMonoidalOfComp L W _ (toMonoidalCategory L W ε)

/-- The tensor comparison of `L`, followed by the identity functor, is the one of Mathlib's
localization functor. -/
private lemma μ_toLocalizedMonoidal_comp_map_μ (X Y : C) :
    LaxMonoidal.μ (toLocalizedMonoidal L W ε) (L.obj X) (L.obj Y) ≫
        (toLocalizedMonoidal L W ε).map (LaxMonoidal.μ L X Y) =
      LaxMonoidal.μ (toMonoidalCategory L W ε) X Y := by
  have h := NatTrans.IsMonoidal.tensor
    (τ := (Lifting.iso L W (toMonoidalCategory L W ε) (toLocalizedMonoidal L W ε)).hom) X Y
  -- The lifting isomorphism is the identity.
  exact (Category.comp_id _).symm.trans (h.trans
    (congr($(MonoidalCategory.id_tensorHom_id _ _) ≫ _).trans (Category.id_comp _)))

/-- `braidedCategoryOfIsLocalization` for a class `W` that is stable under tensor products. -/
@[instance_reducible]
private noncomputable def braidedCategory' [BraidedCategory C] : BraidedCategory D :=
  .ofFullyFaithful (toLocalizedMonoidal L W (Functor.Monoidal.εIso L).symm)

/-- `functorBraidedOfIsLocalization` for a class `W` that is stable under tensor products. -/
private lemma μ_comp_map_braiding [BraidedCategory C] (X Y : C) :
    letI := braidedCategory' L W
    LaxMonoidal.μ L X Y ≫ L.map (β_ X Y).hom =
      (β_ (L.obj X) (L.obj Y)).hom ≫ LaxMonoidal.μ L Y X := by
  let := braidedCategory' L W
  let ε := (Functor.Monoidal.εIso L).symm
  let I := toLocalizedMonoidal L W ε
  have h : (β_ (I.obj (L.obj X)) (I.obj (L.obj Y))).hom ≫
      LaxMonoidal.μ I _ _ ≫ I.map (LaxMonoidal.μ L Y X) =
        LaxMonoidal.μ I _ _ ≫ I.map (LaxMonoidal.μ L X Y) ≫ I.map (L.map (β_ X Y).hom) := by
    simp only [I, μ_toLocalizedMonoidal_comp_map_μ, reassoc_of% μ_toLocalizedMonoidal_comp_map_μ]
    exact (LaxBraided.braided (F := toMonoidalCategory L W ε) X Y).symm
  apply I.map_injective
  have hβ : I.map (β_ (L.obj X) (L.obj Y)).hom =
    OplaxMonoidal.δ I _ _ ≫ (β_ (I.obj (L.obj X)) (I.obj (L.obj Y))).hom ≫ LaxMonoidal.μ I _ _ :=
    I.map_preimage _
  simp only [I.map_comp, hβ, Category.assoc, h, Monoidal.δ_μ_assoc]

end Aux

/-- Let `L : C ⥤ D` be a monoidal localization functor. If `C` is braided, then so is `D`. The
functor `L` is braided with respect to this braiding, see `functorBraidedOfIsLocalization`. -/
@[instance_reducible]
noncomputable def braidedCategoryOfIsLocalization [BraidedCategory C] : BraidedCategory D :=
  have := isMonoidal_inverseImage_isomorphisms L _ (Functor.curriedTensorPreIsoPost L)
  have := isLocalizationInverted L W
  braidedCategory' L ((isomorphisms D).inverseImage L)

-- The body is exposed, so that the underlying monoidal functor is the given one by definition.
/-- A monoidal localization functor `L` from a braided category is braided with respect to
`braidedCategoryOfIsLocalization`. The underlying monoidal structure is the given one. -/
@[expose, instance_reducible]
noncomputable def functorBraidedOfIsLocalization [BraidedCategory C] :
    letI := braidedCategoryOfIsLocalization L W
    L.Braided :=
  letI := braidedCategoryOfIsLocalization L W
  { braided := by
      have := isMonoidal_inverseImage_isomorphisms L _ (Functor.curriedTensorPreIsoPost L)
      have := isLocalizationInverted L W
      exact μ_comp_map_braiding L ((isomorphisms D).inverseImage L) }

-- The body is exposed, so that the underlying braiding is `braidedCategoryOfIsLocalization` by
-- definition.
/-- Let `L : C ⥤ D` be a monoidal localization functor. If `C` is symmetric, then so is `D`, with
the braiding `braidedCategoryOfIsLocalization`. -/
@[expose, instance_reducible]
noncomputable def symmetricCategoryOfIsLocalization [SymmetricCategory C] : SymmetricCategory D :=
  letI := braidedCategoryOfIsLocalization L W
  letI := functorBraidedOfIsLocalization L W
  have := Localization.essSurj L W
  .ofEssSurj L

end Braided

end CategoryTheory.Localization.Monoidal
