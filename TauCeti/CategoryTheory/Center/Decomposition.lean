/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Center.Preadditive
public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.Idempotents

/-!
# The decomposition of a category by central idempotents

An element `p` of the centre `CatCenter C` of a category `C` is a natural endomorphism of the
identity functor. The objects on which `p` acts as the identity form a full subcategory
(`CategoryTheory.CatCenter.isIdentityOn`). If `p` is idempotent and idempotents split in `C`, then
the image of `p` on each object lies in this subcategory, and `X ↦ image of p on X` is a functor
(`CategoryTheory.CatCenter.imageFunctor`).

Let `C` be preadditive, and let `e i` be a finite complete orthogonal family of idempotents in the
centre. There are no nonzero morphisms between the subcategories of different `e i`, and `C` is
their product. For an idempotent `p`, the family `![p, 1 - p]`
(`CompleteOrthogonalIdempotents.of_isIdempotentElem`) splits `C` into two factors.

## Main results

* `CategoryTheory.CatCenter.isIdentityOn.eq_zero_of_mul_eq_zero`: there are no nonzero morphisms
  between objects on which two orthogonal central elements act as the identity.
* `CategoryTheory.CatCenter.decompositionFunctor`: the functor from `C` to the product of the
  subcategories. It is fully faithful.
* `CategoryTheory.CatCenter.decompositionEquivalence`: it is an equivalence if `C` has biproducts
  indexed by the family.

The condition on biproducts cannot be removed: an object of the product is a family of objects, and
it comes from an object of `C` only if the family has a biproduct in `C`.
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
@[expose, simps]
noncomputable def imageRetract (X : C) : Retract (image hp X) X where
  i := imageι hp X
  r := imageπ hp X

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

/-- The functor that sends an object to the image of the central idempotent `p` on it. -/
@[expose]
noncomputable def imageFunctor : C ⥤ p.isIdentityOn.FullSubcategory where
  obj X := ⟨image hp X, isIdentityOn_image hp X⟩
  map {X Y} f := ObjectProperty.homMk (imageι hp X ≫ f ≫ imageπ hp Y)
  map_id X := ObjectProperty.hom_ext _ (by simp)
  map_comp {X Y Z} f g := ObjectProperty.hom_ext _ (by
    simp [reassoc_of% p.naturality f])

@[simp]
lemma imageFunctor_obj_obj (X : C) : ((imageFunctor hp).obj X).obj = image hp X := (rfl)

@[simp]
lemma imageFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    ((imageFunctor hp).map f).hom = imageι hp X ≫ f ≫ imageπ hp Y := (rfl)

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

variable {I : Type*} [Fintype I] {e : I → CatCenter C}

/-- The components of a complete family of central idempotents have the sum `𝟙 X`. -/
lemma sum_app_of_completeOrthogonalIdempotents (he : CompleteOrthogonalIdempotents e) (X : C) :
    ∑ i, (e i).app X = 𝟙 X := by
  let φ : CatCenter C →+ (X ⟶ X) := AddMonoidHom.mk' (fun z ↦ z.app X) fun z w ↦ app_add z w X
  calc
    ∑ i, (e i).app X = φ (∑ i, e i) := (map_sum φ e Finset.univ).symm
    _ = 𝟙 X := by rw [he.complete]; exact app_one X

variable [IsIdempotentComplete C] (he : CompleteOrthogonalIdempotents e)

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
lemma sum_imageπ_comp_imageι {X Y : C} (f : X ⟶ Y) :
    ∑ i, imageπ (he.idem i) X ≫ (imageι (he.idem i) X ≫ f ≫ imageπ (he.idem i) Y) ≫
      imageι (he.idem i) Y = f := by
  have h (i : I) : imageπ (he.idem i) X ≫ (imageι (he.idem i) X ≫ f ≫ imageπ (he.idem i) Y) ≫
      imageι (he.idem i) Y = f ≫ (e i).app Y := by
    simp only [Category.assoc, imageπ_imageι, imageπ_imageι_assoc]
    rw [← naturality_assoc, ← mul_app, (he.idem i).eq]
  simp only [h]
  rw [← Preadditive.comp_sum, sum_app_of_completeOrthogonalIdempotents he, Category.comp_id]

instance faithful_decompositionFunctor : (decompositionFunctor he).Faithful where
  map_injective {X Y} f g hfg := by
    have h (i : I) : imageι (he.idem i) X ≫ f ≫ imageπ (he.idem i) Y =
        imageι (he.idem i) X ≫ g ≫ imageπ (he.idem i) Y := by
      have hi : (imageFunctor (he.idem i)).map f = (imageFunctor (he.idem i)).map g :=
        congrFun hfg i
      rw [← imageFunctor_map_hom, hi, imageFunctor_map_hom]
    rw [← sum_imageπ_comp_imageι he f, ← sum_imageπ_comp_imageι he g]
    simp only [h]

/-- The components of a sum of morphisms between the images of the idempotents. -/
private lemma imageι_comp_sum_comp_imageπ {X Y : C}
    (g : ∀ i, image (he.idem i) X ⟶ image (he.idem i) Y) (j : I) :
    imageι (he.idem j) X ≫ (∑ i, imageπ (he.idem i) X ≫ g i ≫ imageι (he.idem i) Y) ≫
      imageπ (he.idem j) Y = g j := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp only [Category.assoc]
    rw [imageι_comp_imageπ_of_ne_assoc he hij.symm, zero_comp]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

instance full_decompositionFunctor : (decompositionFunctor he).Full where
  map_surjective {X Y} g :=
    ⟨∑ i, imageπ (he.idem i) X ≫ (g i).hom ≫ imageι (he.idem i) Y,
      funext fun j ↦ ObjectProperty.hom_ext _
        (imageι_comp_sum_comp_imageπ he (fun i ↦ (g i).hom) j)⟩

/-- If `e i` acts as the identity on `Y i` for each `i`, then the image of `e j` on the biproduct
of the `Y i` is `Y j`. -/
@[expose, simps]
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
      rw [Finset.sum_eq_single j]
      · exact fun i _ hij ↦ by rw [← Category.assoc, h0 i hij, zero_comp]
      · exact fun hj ↦ (hj (Finset.mem_univ j)).elim
    rw [Category.assoc, reassoc_of% h1, imageι_imageπ]
  inv_hom_id := by
    rw [Category.assoc, imageπ_imageι_assoc, naturality_assoc, isIdentityOn_iff.1 (hY j),
      Category.id_comp, biproduct.ι_π_self]

instance isEquivalence_decompositionFunctor [HasBiproductsOfShape I C] :
    (decompositionFunctor he).IsEquivalence where
  essSurj := ⟨fun Y ↦ ⟨⨁ fun i ↦ (Y i).obj, ⟨Pi.isoMk fun j ↦ (e j).isIdentityOn.isoMk
    (imageBiproductIso he (fun i ↦ (Y i).obj) (fun i ↦ (Y i).property) j)⟩⟩⟩

/-- **A finite complete orthogonal family of central idempotents decomposes a category.** The
category is equivalent to the product of the full subcategories of the objects on which the
idempotents act as the identity. -/
@[expose]
noncomputable def decompositionEquivalence [HasBiproductsOfShape I C] :
    C ≌ ∀ i, (e i).isIdentityOn.FullSubcategory :=
  (decompositionFunctor he).asEquivalence

@[simp]
lemma decompositionEquivalence_functor [HasBiproductsOfShape I C] :
    (decompositionEquivalence he).functor = decompositionFunctor he := (rfl)

end Preadditive

end CategoryTheory.CatCenter
