/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.Idempotents
public import TauCeti.CategoryTheory.Center.Preadditive

/-!
# The decomposition of a category by central idempotents

An element `p` of the centre `CatCenter C` of a category `C` is a natural endomorphism of the
identity functor. The objects on which `p` acts as the identity form a full subcategory
(`CategoryTheory.CatCenter.isIdentityOn`). If `p` is idempotent and idempotents split in `C`, then
the image of `p` on each object lies in this subcategory, and `X ↦ image of p on X` is a functor
(`CategoryTheory.CatCenter.imageFunctor`).

Let `C` be preadditive, and let `e i` be a finite complete orthogonal family of idempotents in the
centre. There are no nonzero morphisms between the subcategories of different `e i`. If idempotents
split in `C` and `C` has biproducts indexed by the family, then `C` is the product of these
subcategories. For an idempotent `p`, the family `![p, 1 - p]`
(`CompleteOrthogonalIdempotents.of_isIdempotentElem`) splits `C` into two factors.

## Main results

* `CategoryTheory.CatCenter.isIdentityOn.eq_zero_of_mul_eq_zero`: there are no nonzero morphisms
  between objects on which two orthogonal central elements act as the identity.
* `CategoryTheory.CatCenter.decompositionFunctor`: the functor from `C` to the product of the
  subcategories. It is fully faithful if idempotents split in `C`.
* `CategoryTheory.CatCenter.decompositionEquivalence`: it is an equivalence if, in addition, `C` has
  biproducts indexed by the family. The inverse sends a family of objects to its biproduct
  (`CategoryTheory.CatCenter.biproductFunctor`).

The condition on biproducts cannot be removed: an object of the product is a family of objects, and
it comes from an object of `C` only if the family has a biproduct in `C`.

## Implementation notes

The definitions `imageFunctor`, `decompositionFunctor` and `biproductFunctor` are exposed. The
statements of the lemmas on their morphisms have a type only if the values on objects are visible.
The definition `imageFunctor` is also `implicit_reducible`: then `simp` and `rw` see that the
morphisms of the functor compose with `imageι` and `imageπ`.
-/

public section

namespace CategoryTheory.CatCenter

open Limits

section Category

variable {C : Type*} [Category* C]

/-- The objects on which the central element `p` acts as the identity. -/
def isIdentityOn (p : CatCenter C) : ObjectProperty C := fun X ↦ p.app X = 𝟙 X

lemma isIdentityOn_iff {p : CatCenter C} {X : C} : p.isIdentityOn X ↔ p.app X = 𝟙 X := Iff.rfl

/-- The unit of the centre acts as the identity on every object. -/
@[simp]
lemma isIdentityOn_one (X : C) : (1 : CatCenter C).isIdentityOn X := app_one X

/-- The objects on which a central element acts as the identity are closed under retracts. -/
instance isStableUnderRetracts_isIdentityOn (p : CatCenter C) :
    p.isIdentityOn.IsStableUnderRetracts where
  of_retract {X Y} r hY := by
    rw [isIdentityOn_iff] at hY ⊢
    rw [← Category.id_comp (p.app X), ← r.retract, Category.assoc, p.naturality r.r, hY,
      Category.id_comp]

variable [IsIdempotentComplete C] {p : CatCenter C} (hp : IsIdempotentElem p)

include hp in
private lemma exists_splitting (X : C) :
    ∃ (Y : C) (i : Y ⟶ X) (r : X ⟶ Y), i ≫ r = 𝟙 Y ∧ r ≫ i = p.app X :=
  IsIdempotentComplete.idempotents_split X (p.app X) (by rw [← mul_app, hp.eq])

/-- The image of the central idempotent `p` on the object `X`. -/
noncomputable def image (X : C) : C := (exists_splitting hp X).choose

/-- The inclusion of the image of the central idempotent `p` on `X`. -/
noncomputable def imageι (X : C) : image hp X ⟶ X := (exists_splitting hp X).choose_spec.choose

/-- The projection of `X` to the image of the central idempotent `p`. -/
noncomputable def imageπ (X : C) : X ⟶ image hp X :=
  (exists_splitting hp X).choose_spec.choose_spec.choose

@[reassoc (attr := simp)]
lemma imageι_imageπ (X : C) : imageι hp X ≫ imageπ hp X = 𝟙 _ :=
  (exists_splitting hp X).choose_spec.choose_spec.choose_spec.1

@[reassoc (attr := simp)]
lemma imageπ_imageι (X : C) : imageπ hp X ≫ imageι hp X = p.app X :=
  (exists_splitting hp X).choose_spec.choose_spec.choose_spec.2

/-- The image of a central idempotent on `X` is a retract of `X`. -/
noncomputable def imageRetract (X : C) : Retract (image hp X) X where
  i := imageι hp X
  r := imageπ hp X

@[simp]
lemma imageRetract_i (X : C) : (imageRetract hp X).i = imageι hp X := (rfl)

@[simp]
lemma imageRetract_r (X : C) : (imageRetract hp X).r = imageπ hp X := (rfl)

@[reassoc (attr := simp)]
lemma imageι_app (X : C) : imageι hp X ≫ p.app X = imageι hp X := by
  rw [← imageπ_imageι hp, imageι_imageπ_assoc]

@[reassoc (attr := simp)]
lemma app_imageπ (X : C) : p.app X ≫ imageπ hp X = imageπ hp X := by
  rw [← imageπ_imageι hp, Category.assoc, imageι_imageπ, Category.comp_id]

/-- A central idempotent acts as the identity on its image. -/
lemma isIdentityOn_image (X : C) : p.isIdentityOn (image hp X) := by
  rw [isIdentityOn_iff, ← Category.comp_id (p.app _), ← imageι_imageπ hp X, ← Category.assoc,
    ← p.naturality, imageι_app]

/-- The inclusion of the image of `p` on `X` is an isomorphism exactly when `p` acts as the identity
on `X`. -/
lemma isIso_imageι_iff {X : C} : IsIso (imageι hp X) ↔ p.isIdentityOn X := by
  refine ⟨fun _ ↦ ?_, fun hX ↦ ⟨imageπ hp X, imageι_imageπ hp X, ?_⟩⟩
  · rw [isIdentityOn_iff, ← cancel_epi (imageι hp X), imageι_app, Category.comp_id]
  · rw [imageπ_imageι, isIdentityOn_iff.1 hX]

/-- The functor that sends an object to the image of the central idempotent `p` on it. -/
@[expose, implicit_reducible]
noncomputable def imageFunctor : C ⥤ p.isIdentityOn.FullSubcategory where
  obj X := ⟨image hp X, isIdentityOn_image hp X⟩
  map {X Y} f := ObjectProperty.homMk (imageι hp X ≫ f ≫ imageπ hp Y)
  map_id X := ObjectProperty.hom_ext _ (by simp)
  map_comp {X Y Z} f g := ObjectProperty.hom_ext _ (by
    simp [reassoc_of% p.naturality f])

@[simp]
lemma imageFunctor_obj_obj (X : C) : ((imageFunctor hp).obj X).obj = image hp X := (rfl)

lemma imageFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    ((imageFunctor hp).map f).hom = imageι hp X ≫ f ≫ imageπ hp Y := (rfl)

/-- The inclusion of the image is natural. -/
@[reassoc (attr := simp)]
lemma imageFunctor_map_hom_imageι {X Y : C} (f : X ⟶ Y) :
    ((imageFunctor hp).map f).hom ≫ imageι hp Y = imageι hp X ≫ f := by
  have h : (imageι hp X ≫ f ≫ imageπ hp Y) ≫ imageι hp Y = imageι hp X ≫ f := by
    simp only [Category.assoc, imageπ_imageι]
    rw [p.naturality, imageι_app_assoc]
  exact h

/-- The projection to the image is natural. -/
@[reassoc (attr := simp)]
lemma imageπ_imageFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    imageπ hp X ≫ ((imageFunctor hp).map f).hom = f ≫ imageπ hp Y := by
  have h : imageπ hp X ≫ imageι hp X ≫ f ≫ imageπ hp Y = f ≫ imageπ hp Y := by
    rw [imageπ_imageι_assoc, ← p.naturality_assoc, app_imageπ]
  exact h

end Category

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- The zero of the centre acts as the identity exactly on the zero objects. -/
@[simp]
lemma isIdentityOn_zero_iff {X : C} : (0 : CatCenter C).isIdentityOn X ↔ IsZero X := by
  rw [isIdentityOn_iff, app_zero, IsZero.iff_id_eq_zero, eq_comm]

/-- **There are no nonzero morphisms between objects on which two orthogonal central elements act
as the identity.** -/
lemma isIdentityOn.eq_zero_of_mul_eq_zero {p q : CatCenter C} {X Y : C} (hX : p.isIdentityOn X)
    (hY : q.isIdentityOn Y) (h : p * q = 0) (f : X ⟶ Y) : f = 0 := by
  rw [isIdentityOn_iff] at hX hY
  calc
    f = f ≫ p.app Y ≫ q.app Y := by rw [p.naturality_assoc, hX, hY]; simp
    _ = 0 := by rw [← mul_app, h, app_zero, comp_zero]

variable {I : Type*} {e : I → CatCenter C}

section BiproductFunctor

variable [HasBiproductsOfShape I C]

variable (e) in
/-- The functor that sends a family of objects, where `e i` acts as the identity on the object with
index `i`, to its biproduct. It is the inverse of `decompositionFunctor`. -/
@[expose]
noncomputable def biproductFunctor : (∀ i, (e i).isIdentityOn.FullSubcategory) ⥤ C where
  obj Y := ⨁ fun i ↦ (Y i).obj
  map g := biproduct.map fun i ↦ (g i).hom
  map_id Y := biproduct.hom_ext _ _ fun i ↦ by
    rw [biproduct.map_π, Category.id_comp]
    exact Category.comp_id _
  map_comp f g := biproduct.hom_ext _ _ fun i ↦ by
    rw [Category.assoc, biproduct.map_π, biproduct.map_π, biproduct.map_π_assoc]
    rfl

@[simp]
lemma biproductFunctor_obj (Y : ∀ i, (e i).isIdentityOn.FullSubcategory) :
    (biproductFunctor e).obj Y = ⨁ fun i ↦ (Y i).obj := (rfl)

@[simp]
lemma biproductFunctor_map {Y Z : ∀ i, (e i).isIdentityOn.FullSubcategory} (g : Y ⟶ Z) :
    (biproductFunctor e).map g = biproduct.map fun i ↦ (g i).hom := (rfl)

end BiproductFunctor

variable [Fintype I] [IsIdempotentComplete C] (he : CompleteOrthogonalIdempotents e)

/-- The functor that sends an object to the family of the images of the idempotents `e i` on it. -/
@[expose]
noncomputable def decompositionFunctor : C ⥤ ∀ i, (e i).isIdentityOn.FullSubcategory :=
  Functor.pi' fun i ↦ imageFunctor (he.idem i)

@[simp]
lemma decompositionFunctor_obj (X : C) (i : I) :
    (decompositionFunctor he).obj X i = (imageFunctor (he.idem i)).obj X := (rfl)

@[simp]
lemma decompositionFunctor_map {X Y : C} (f : X ⟶ Y) (i : I) :
    (decompositionFunctor he).map f i = (imageFunctor (he.idem i)).map f := (rfl)

@[reassoc]
private lemma imageι_comp_imageπ_of_ne {i j : I} (hij : i ≠ j) (X : C) :
    imageι (he.idem i) X ≫ imageπ (he.idem j) X = 0 :=
  (isIdentityOn_image (he.idem i) X).eq_zero_of_mul_eq_zero (isIdentityOn_image (he.idem j) X)
    (he.ortho hij) _

/-- A morphism is the sum of its components on the images of the idempotents. -/
lemma sum_imageπ_imageFunctor_map_hom_imageι {X Y : C} (f : X ⟶ Y) :
    ∑ i, imageπ (he.idem i) X ≫ ((imageFunctor (he.idem i)).map f).hom ≫ imageι (he.idem i) Y =
      f := by
  have h (i : I) : imageπ (he.idem i) X ≫ ((imageFunctor (he.idem i)).map f).hom ≫
      imageι (he.idem i) Y = (e i).app X ≫ f := by
    rw [imageπ_imageFunctor_map_hom_assoc, imageπ_imageι, naturality]
  simp only [h]
  rw [← Preadditive.sum_comp, ← app_sum, he.complete, app_one, Category.id_comp]

instance faithful_decompositionFunctor : (decompositionFunctor he).Faithful where
  map_injective {X Y} f g hfg := by
    have h (i : I) : (imageFunctor (he.idem i)).map f = (imageFunctor (he.idem i)).map g :=
      congrFun hfg i
    rw [← sum_imageπ_imageFunctor_map_hom_imageι he f,
      ← sum_imageπ_imageFunctor_map_hom_imageι he g]
    simp only [h]

/-- The components of a sum of morphisms between the images of the idempotents. -/
private lemma imageι_comp_sum_comp_imageπ {X Y : C}
    (g : ∀ i, image (he.idem i) X ⟶ image (he.idem i) Y) (j : I) :
    imageι (he.idem j) X ≫ (∑ i, imageπ (he.idem i) X ≫ g i ≫ imageι (he.idem i) Y) ≫
      imageπ (he.idem j) Y = g j := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Fintype.sum_eq_single j]
  · simp
  · intro i hij
    simp only [Category.assoc]
    rw [imageι_comp_imageπ_of_ne_assoc he hij.symm, zero_comp]

instance full_decompositionFunctor : (decompositionFunctor he).Full where
  map_surjective {X Y} g :=
    ⟨∑ i, imageπ (he.idem i) X ≫ (g i).hom ≫ imageι (he.idem i) Y,
      funext fun j ↦ ObjectProperty.hom_ext _
        (imageι_comp_sum_comp_imageπ he (fun i ↦ (g i).hom) j)⟩

/-- If `e i` acts as the identity on `Y i` for each `i`, then the image of `e j` on the biproduct
of the `Y i` is `Y j`. -/
noncomputable def imageBiproductIso (Y : I → C) [HasBiproduct Y]
    (hY : ∀ i, (e i).isIdentityOn (Y i)) (j : I) : image (he.idem j) (⨁ Y) ≅ Y j where
  hom := imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y j
  inv := biproduct.ι Y j ≫ imageπ (he.idem j) (⨁ Y)
  hom_inv_id := by
    classical
    have h0 (i : I) (hij : i ≠ j) : imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y i = 0 :=
      (isIdentityOn_image (he.idem j) _).eq_zero_of_mul_eq_zero (hY i) (he.ortho hij.symm) _
    have h1 : imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y j ≫ biproduct.ι Y j =
        imageι (he.idem j) (⨁ Y) := by
      conv_rhs => rw [← Category.comp_id (imageι (he.idem j) (⨁ Y)), ← biproduct.total,
        Preadditive.comp_sum]
      rw [Fintype.sum_eq_single j]
      exact fun i hij ↦ by rw [← Category.assoc, h0 i hij, zero_comp]
    rw [Category.assoc, reassoc_of% h1, imageι_imageπ]
  inv_hom_id := by
    rw [Category.assoc, imageπ_imageι_assoc, naturality_assoc, isIdentityOn_iff.1 (hY j),
      Category.id_comp, biproduct.ι_π_self]

@[simp]
lemma imageBiproductIso_hom (Y : I → C) [HasBiproduct Y] (hY : ∀ i, (e i).isIdentityOn (Y i))
    (j : I) : (imageBiproductIso he Y hY j).hom =
      imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y j := (rfl)

@[simp]
lemma imageBiproductIso_inv (Y : I → C) [HasBiproduct Y] (hY : ∀ i, (e i).isIdentityOn (Y i))
    (j : I) : (imageBiproductIso he Y hY j).inv =
      biproduct.ι Y j ≫ imageπ (he.idem j) (⨁ Y) := (rfl)

/-- An object is the biproduct of the images of the idempotents on it. -/
noncomputable def isoBiproductImage (X : C) [HasBiproduct fun i ↦ image (he.idem i) X] :
    X ≅ ⨁ fun i ↦ image (he.idem i) X where
  hom := biproduct.lift fun i ↦ imageπ (he.idem i) X
  inv := biproduct.desc fun i ↦ imageι (he.idem i) X
  hom_inv_id := by
    rw [biproduct.lift_desc]
    simp only [imageπ_imageι]
    rw [← app_sum, he.complete, app_one]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun i ↦ biproduct.hom_ext _ _ fun j ↦ ?_
    simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π, Category.comp_id]
    obtain rfl | hij := eq_or_ne i j
    · rw [imageι_imageπ, biproduct.ι_π_self]
    · rw [imageι_comp_imageπ_of_ne he hij, biproduct.ι_π_ne _ hij]

@[simp]
lemma isoBiproductImage_hom (X : C) [HasBiproduct fun i ↦ image (he.idem i) X] :
    (isoBiproductImage he X).hom = biproduct.lift fun i ↦ imageπ (he.idem i) X := (rfl)

@[simp]
lemma isoBiproductImage_inv (X : C) [HasBiproduct fun i ↦ image (he.idem i) X] :
    (isoBiproductImage he X).inv = biproduct.desc fun i ↦ imageι (he.idem i) X := (rfl)

private lemma comp_lift_imageπ {X Y : C} [HasBiproduct fun i ↦ image (he.idem i) X]
    [HasBiproduct fun i ↦ image (he.idem i) Y] (f : X ⟶ Y) :
    f ≫ biproduct.lift (fun i ↦ imageπ (he.idem i) Y) =
      biproduct.lift (fun i ↦ imageπ (he.idem i) X) ≫
        biproduct.map fun i ↦ imageι (he.idem i) X ≫ f ≫ imageπ (he.idem i) Y := by
  refine biproduct.hom_ext _ _ fun j ↦ ?_
  simp only [Category.assoc, biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc]
  rw [imageπ_imageι_assoc, ← naturality_assoc, app_imageπ]

private lemma image_map_comp_imageι_comp_π {Y Z : I → C} [HasBiproduct Y] [HasBiproduct Z]
    (g : ∀ i, Y i ⟶ Z i) (j : I) :
    (imageι (he.idem j) (⨁ Y) ≫ biproduct.map g ≫ imageπ (he.idem j) (⨁ Z)) ≫
      imageι (he.idem j) (⨁ Z) ≫ biproduct.π Z j =
        (imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y j) ≫ g j := by
  simp only [Category.assoc, imageπ_imageι_assoc]
  rw [naturality_assoc, imageι_app_assoc, biproduct.map_π]

variable [HasBiproductsOfShape I C]

/-- **A finite complete orthogonal family of central idempotents decomposes a category.** If
idempotents split in `C` and `C` has biproducts indexed by the family, then `C` is equivalent to the
product of the full subcategories of the objects on which the idempotents act as the identity. The
inverse sends a family of objects to its biproduct. -/
noncomputable def decompositionEquivalence : C ≌ ∀ i, (e i).isIdentityOn.FullSubcategory :=
  CategoryTheory.Equivalence.mk (decompositionFunctor he) (biproductFunctor e)
    (NatIso.ofComponents (fun X ↦ isoBiproductImage he X) fun f ↦ comp_lift_imageπ he f)
    (NatIso.ofComponents
      (fun Y ↦ Pi.isoMk fun j ↦ (e j).isIdentityOn.isoMk
        (imageBiproductIso he (fun i ↦ (Y i).obj) (fun i ↦ (Y i).property) j))
      fun g ↦ funext fun j ↦ ObjectProperty.hom_ext _
        (image_map_comp_imageι_comp_π he (fun i ↦ (g i).hom) j))

@[simp]
lemma decompositionEquivalence_functor :
    (decompositionEquivalence he).functor = decompositionFunctor he := (rfl)

@[simp]
lemma decompositionEquivalence_inverse :
    (decompositionEquivalence he).inverse = biproductFunctor e := (rfl)

instance isEquivalence_decompositionFunctor : (decompositionFunctor he).IsEquivalence :=
  (decompositionEquivalence he).isEquivalence_functor

end Preadditive

end CategoryTheory.CatCenter
