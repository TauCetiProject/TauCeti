/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Idempotents.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.RingTheory.Idempotents
public import TauCeti.CategoryTheory.Center.Preadditive
public import TauCeti.CategoryTheory.Limits.Shapes.Biproduct.Functor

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
* `CategoryTheory.CatCenter.existsUnique_isIdentityOn`: exactly one member of a finite complete
  orthogonal family of central idempotents acts as the identity on a nonzero object whose only
  idempotent endomorphisms are `0` and the identity.
* `CategoryTheory.CatCenter.decompositionFunctor`: the functor from `C` to the product of the
  subcategories. It is fully faithful if idempotents split in `C`.
* `CategoryTheory.CatCenter.isBilimitImageBicone`: for a complete family, an object is a
  biproduct of the images of the idempotents on it.
* `CategoryTheory.CatCenter.decompositionEquivalence`: it is an equivalence if, in addition, `C` has
  biproducts indexed by the family. The inverse sends a family of objects to its biproduct
  (`CategoryTheory.CatCenter.biproductFunctor`).

The condition on biproducts cannot be removed: an object of the product is a family of objects, and
it comes from an object of `C` only if the family has a biproduct in `C`.

A functor that intertwines central idempotents of two categories commutes with the projections to
their images (`CategoryTheory.CatCenter.imageFunctorCompIso`).

## Implementation notes

The definitions `imageFunctor`, `decompositionFunctor`, `imageBicone`, `biproductFunctor` and
`decompositionEquivalence` are exposed. The statements of the lemmas on their morphisms have a type
only if the values on objects are visible.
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

instance isSplitMono_imageι (X : C) : IsSplitMono (imageι hp X) :=
  .mk' { retraction := imageπ hp X, id := imageι_imageπ hp X }

instance isSplitEpi_imageπ (X : C) : IsSplitEpi (imageπ hp X) :=
  .mk' { section_ := imageι hp X, id := imageι_imageπ hp X }

@[reassoc (attr := simp)]
lemma imageι_app (X : C) : imageι hp X ≫ p.app X = imageι hp X := by
  rw [← imageπ_imageι hp, imageι_imageπ_assoc]

@[reassoc (attr := simp)]
lemma app_imageπ (X : C) : p.app X ≫ imageπ hp X = imageπ hp X := by
  rw [← imageπ_imageι hp, Category.assoc, imageι_imageπ, Category.comp_id]

/-- The component of a central idempotent at its image is the identity. -/
@[simp]
lemma app_image (X : C) : p.app (image hp X) = 𝟙 _ := by
  rw [← cancel_mono (imageι hp X), ← p.naturality, imageι_app, Category.id_comp]

/-- A central idempotent acts as the identity on its image. -/
@[simp]
lemma isIdentityOn_image (X : C) : p.isIdentityOn (image hp X) := app_image hp X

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
  rw [imageFunctor_map_hom, Category.assoc, Category.assoc, imageπ_imageι, p.naturality,
    imageι_app_assoc]

/-- The projection to the image is natural. -/
@[reassoc (attr := simp)]
lemma imageπ_imageFunctor_map_hom {X Y : C} (f : X ⟶ Y) :
    imageπ hp X ≫ ((imageFunctor hp).map f).hom = f ≫ imageπ hp Y := by
  rw [imageFunctor_map_hom, imageπ_imageι_assoc, ← p.naturality_assoc, app_imageπ]

variable {D : Type*} [Category* D] {q : CatCenter D} {G : C ⥤ D}

omit [IsIdempotentComplete C] in
/-- A functor that intertwines `p` and `q` at `X` preserves the property that the central element
acts on `X` as the identity. -/
theorem isIdentityOn.obj {X : C} (hX : p.isIdentityOn X) (hG : G.map (p.app X) = q.app (G.obj X)) :
    q.isIdentityOn (G.obj X) := by
  rw [isIdentityOn_iff] at hX ⊢
  rw [← hG, hX, G.map_id]

variable [IsIdempotentComplete D] (hq : IsIdempotentElem q)

/-- The strong epi-mono factorisation of the component `p.app X` through the image of `p`. -/
private noncomputable def imageFactorisation (X : C) : StrongEpiMonoFactorisation (p.app X) where
  I := image hp X
  m := imageι hp X
  e := imageπ hp X
  fac := imageπ_imageι hp X

/-- The factorisation of `q.app (G.obj X)` obtained by applying `G` to the image of `p` on `X`. -/
private noncomputable def mapImageFactorisation {X : C} (hG : G.map (p.app X) = q.app (G.obj X)) :
    StrongEpiMonoFactorisation (q.app (G.obj X)) where
  I := G.obj (image hp X)
  m := G.map (imageι hp X)
  e := G.map (imageπ hp X)
  fac := by rw [← G.map_comp, imageπ_imageι, hG]

/-- A functor that intertwines central idempotents commutes with the formation of their images. -/
noncomputable def imageObjIso {X : C} (hG : G.map (p.app X) = q.app (G.obj X)) :
    image hq (G.obj X) ≅ G.obj (image hp X) :=
  (imageFactorisation hq (G.obj X)).toMonoIsImage.isoExt
    (mapImageFactorisation hp hG).toMonoIsImage

/-- `imageObjIso` respects the inclusions of the images. -/
@[reassoc (attr := simp)]
theorem imageObjIso_hom_map_imageι {X : C} (hG : G.map (p.app X) = q.app (G.obj X)) :
    (imageObjIso hp hq hG).hom ≫ G.map (imageι hp X) = imageι hq (G.obj X) :=
  IsImage.isoExt_hom_m _ _

/-- The inverse of `imageObjIso` respects the inclusions of the images. -/
@[reassoc (attr := simp)]
theorem imageObjIso_inv_imageι {X : C} (hG : G.map (p.app X) = q.app (G.obj X)) :
    (imageObjIso hp hq hG).inv ≫ imageι hq (G.obj X) = G.map (imageι hp X) :=
  IsImage.isoExt_inv_m _ _

/-- `imageObjIso` respects the projections to the images. -/
@[reassoc (attr := simp)]
theorem imageπ_imageObjIso_hom {X : C} (hG : G.map (p.app X) = q.app (G.obj X)) :
    imageπ hq (G.obj X) ≫ (imageObjIso hp hq hG).hom = G.map (imageπ hp X) :=
  IsImage.e_isoExt_hom (imageFactorisation hq (G.obj X)).toMonoIsImage
    (mapImageFactorisation hp hG).toMonoIsImage

/-- The inverse of `imageObjIso` respects the projections to the images. -/
@[reassoc (attr := simp)]
theorem map_imageπ_imageObjIso_inv {X : C} (hG : G.map (p.app X) = q.app (G.obj X)) :
    G.map (imageπ hp X) ≫ (imageObjIso hp hq hG).inv = imageπ hq (G.obj X) :=
  IsImage.e_isoExt_inv (imageFactorisation hq (G.obj X)).toMonoIsImage
    (mapImageFactorisation hp hG).toMonoIsImage

variable (hG : ∀ X, G.map (p.app X) = q.app (G.obj X))

/-- A functor `G` that intertwines the central idempotents `p` and `q` commutes with the projections
to their images, where on the image of `p` the functor `G` acts by restriction. -/
noncomputable def imageFunctorCompIso :
    G ⋙ imageFunctor hq ≅
      imageFunctor hp ⋙ q.isIdentityOn.lift (p.isIdentityOn.ι ⋙ G)
        (fun X => X.property.obj (hG X.obj)) :=
  NatIso.ofComponents (fun X => q.isIdentityOn.isoMk (imageObjIso hp hq (hG X))) (by
    intro X Y f
    refine ObjectProperty.hom_ext _ ?_
    simp only [ObjectProperty.FullSubcategory.comp_hom, Functor.comp_map, ObjectProperty.lift_map,
      ObjectProperty.isoMk_hom, ObjectProperty.homMk_hom, ObjectProperty.ι_map]
    rw [← cancel_mono (G.map (imageι hp Y))]
    simp only [Category.assoc, imageObjIso_hom_map_imageι, imageFunctor_map_hom_imageι,
      ← G.map_comp]
    rw [G.map_comp, imageObjIso_hom_map_imageι_assoc])

/-- The components of `imageFunctorCompIso` are `imageObjIso`. -/
@[simp]
theorem imageFunctorCompIso_hom_app_hom (X : C) :
    ((imageFunctorCompIso hp hq hG).hom.app X).hom = (imageObjIso hp hq (hG X)).hom := (rfl)

/-- The components of the inverse of `imageFunctorCompIso`. -/
@[simp]
theorem imageFunctorCompIso_inv_app_hom (X : C) :
    ((imageFunctorCompIso hp hq hG).inv.app X).hom = (imageObjIso hp hq (hG X)).inv := (rfl)

end Category

section Preadditive

variable {C : Type*} [Category* C] [Preadditive C]

/-- The zero of the centre acts as the identity exactly on the zero objects. -/
@[simp]
lemma isIdentityOn_zero_iff {X : C} : (0 : CatCenter C).isIdentityOn X ↔ IsZero X := by
  rw [isIdentityOn_iff, app_zero, IsZero.iff_id_eq_zero, eq_comm]

/-- The element `1 - p` acts as the identity exactly on the objects on which `p` acts by zero. -/
@[simp]
lemma isIdentityOn_one_sub_iff {p : CatCenter C} {X : C} :
    (1 - p).isIdentityOn X ↔ p.app X = 0 := by
  rw [isIdentityOn_iff, app_sub, app_one, sub_eq_self]

/-- **There are no nonzero morphisms between objects on which two orthogonal central elements act
as the identity.** -/
lemma isIdentityOn.eq_zero_of_mul_eq_zero {p q : CatCenter C} {X Y : C} (hX : p.isIdentityOn X)
    (hY : q.isIdentityOn Y) (h : p * q = 0) (f : X ⟶ Y) : f = 0 := by
  rw [isIdentityOn_iff] at hX hY
  calc
    f = f ≫ p.app Y ≫ q.app Y := by rw [p.naturality_assoc, hX, hY]; simp
    _ = 0 := by rw [← mul_app, h, app_zero, comp_zero]

/-- Let `e i` be a finite complete orthogonal family of idempotents in the centre, and let `X` be a
nonzero object whose only idempotent endomorphisms are `0` and `𝟙 X`. Then exactly one of the `e i`
acts as the identity on `X`. -/
lemma existsUnique_isIdentityOn {I : Type*} [Fintype I] {e : I → CatCenter C}
    (he : CompleteOrthogonalIdempotents e) {X : C} (hX : ¬ IsZero X)
    (h : ∀ p : X ⟶ X, p ≫ p = p → p = 0 ∨ p = 𝟙 X) : ∃! i, (e i).isIdentityOn X := by
  obtain ⟨i, hi⟩ : ∃ i, (e i).isIdentityOn X := by
    by_contra! hne
    refine hX ((IsZero.iff_id_eq_zero X).2 ?_)
    rw [← app_one X, ← he.complete, app_sum]
    exact Finset.sum_eq_zero fun i _ ↦
      (h _ (by rw [← mul_app, (he.idem i).eq])).resolve_right (hne i)
  refine ⟨i, hi, fun j hj ↦ ?_⟩
  by_contra hji
  exact hX ((IsZero.iff_id_eq_zero X).2 (hj.eq_zero_of_mul_eq_zero hi (he.ortho hji) _))

instance additive_imageFunctor [IsIdempotentComplete C] {p : CatCenter C}
    (hp : IsIdempotentElem p) : (imageFunctor hp).Additive where
  map_add {X Y f g} := by
    -- The inclusion of the full subcategory is faithful and additive.
    apply p.isIdentityOn.ι.map_injective
    rw [p.isIdentityOn.ι.map_add]
    simp only [ObjectProperty.ι_map, imageFunctor_map_hom, Preadditive.add_comp,
      Preadditive.comp_add]

instance linear_imageFunctor {R : Type*} [Semiring R] [Linear R C] [IsIdempotentComplete C]
    {p : CatCenter C} (hp : IsIdempotentElem p) : (imageFunctor hp).Linear R where
  map_smul {X Y} f r := by
    apply p.isIdentityOn.ι.map_injective
    rw [p.isIdentityOn.ι.map_smul]
    simp only [ObjectProperty.ι_map, imageFunctor_map_hom, Linear.smul_comp, Linear.comp_smul]

variable {I : Type*} {e : I → CatCenter C}

section BiproductFunctor

variable [HasBiproductsOfShape I C]

variable (e) in
/-- The functor that sends a family of objects, where `e i` acts as the identity on the object with
index `i`, to its biproduct. For a finite complete orthogonal family of idempotents in an
idempotent complete category, it is the inverse of `decompositionFunctor`
(`decompositionEquivalence`). -/
@[expose]
noncomputable def biproductFunctor : (∀ i, (e i).isIdentityOn.FullSubcategory) ⥤ C :=
  Functor.pi (fun i ↦ (e i).isIdentityOn.ι) ⋙ biproduct.functor I C

@[simp]
lemma biproductFunctor_obj (Y : ∀ i, (e i).isIdentityOn.FullSubcategory) :
    (biproductFunctor e).obj Y = ⨁ fun i ↦ (Y i).obj := (rfl)

@[simp]
lemma biproductFunctor_map {Y Z : ∀ i, (e i).isIdentityOn.FullSubcategory} (g : Y ⟶ Z) :
    (biproductFunctor e).map g = biproduct.map fun i ↦ (g i).hom := (rfl)

end BiproductFunctor

variable [IsIdempotentComplete C]

section Orthogonal

variable (he : OrthogonalIdempotents e)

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

/-- The images of two different idempotents of an orthogonal family are orthogonal. -/
@[reassoc]
lemma imageι_imageπ_of_ne {i j : I} (hij : i ≠ j) (X : C) :
    imageι (he.idem i) X ≫ imageπ (he.idem j) X = 0 :=
  (isIdentityOn_image (he.idem i) X).eq_zero_of_mul_eq_zero (isIdentityOn_image (he.idem j) X)
    (he.ortho hij) _

/-- The object `X` with the projections to the images of the idempotents and the inclusions of these
images, as a bicone. -/
@[expose, simps]
noncomputable def imageBicone (X : C) : Bicone fun i ↦ image (he.idem i) X where
  pt := X
  π i := imageπ (he.idem i) X
  ι i := imageι (he.idem i) X
  ι_π i j := by
    split_ifs with hij
    · subst hij
      simp
    · exact imageι_imageπ_of_ne he hij X

/-- The components of a sum of morphisms between the images of the idempotents. -/
private lemma imageι_comp_sum_comp_imageπ [Fintype I] {X Y : C}
    (g : ∀ i, image (he.idem i) X ⟶ image (he.idem i) Y) (j : I) :
    imageι (he.idem j) X ≫ (∑ i, imageπ (he.idem i) X ≫ g i ≫ imageι (he.idem i) Y) ≫
      imageπ (he.idem j) Y = g j := by
  rw [Preadditive.sum_comp, Preadditive.comp_sum, Fintype.sum_eq_single j]
  · simp
  · intro i hij
    simp only [Category.assoc]
    rw [imageι_imageπ_of_ne_assoc he hij.symm, zero_comp]

instance full_decompositionFunctor [Finite I] : (decompositionFunctor he).Full where
  map_surjective {X Y} g := by
    have := Fintype.ofFinite I
    exact ⟨∑ i, imageπ (he.idem i) X ≫ (g i).hom ≫ imageι (he.idem i) Y,
      funext fun j ↦ ObjectProperty.hom_ext _ <| by
        rw [decompositionFunctor_map, imageFunctor_map_hom]
        exact imageι_comp_sum_comp_imageπ he (fun i ↦ (g i).hom) j⟩

/-- If `e i` acts as the identity on `Y i` for each `i`, then the image of `e j` on the biproduct
of the `Y i` is `Y j`. -/
noncomputable def imageBiproductIso (Y : I → C) [HasBiproduct Y]
    (hY : ∀ i, (e i).isIdentityOn (Y i)) (j : I) : image (he.idem j) (⨁ Y) ≅ Y j where
  hom := imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y j
  inv := biproduct.ι Y j ≫ imageπ (he.idem j) (⨁ Y)
  hom_inv_id := by
    have h : (imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y j) ≫ biproduct.ι Y j =
        imageι (he.idem j) (⨁ Y) := by
      refine biproduct.hom_ext _ _ fun i ↦ ?_
      obtain rfl | hij := eq_or_ne j i
      · rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
      · rw [Category.assoc, biproduct.ι_π_ne _ hij, comp_zero]
        exact ((isIdentityOn_image (he.idem j) _).eq_zero_of_mul_eq_zero (hY i)
          (he.ortho hij) _).symm
    rw [← Category.assoc, h, imageι_imageπ]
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

private lemma imageFunctor_map_biproductMap_hom_comp {Y Z : I → C} [HasBiproduct Y]
    [HasBiproduct Z] (g : ∀ i, Y i ⟶ Z i) (j : I) :
    ((imageFunctor (he.idem j)).map (biproduct.map g)).hom ≫
      imageι (he.idem j) (⨁ Z) ≫ biproduct.π Z j =
        (imageι (he.idem j) (⨁ Y) ≫ biproduct.π Y j) ≫ g j := by
  rw [imageFunctor_map_hom_imageι_assoc, biproduct.map_π, Category.assoc]

end Orthogonal

section Complete

variable [Fintype I] (he : CompleteOrthogonalIdempotents e)

/-- A morphism is the sum of its components on the images of the idempotents. -/
lemma sum_imageπ_imageFunctor_map_hom_imageι {X Y : C} (f : X ⟶ Y) :
    ∑ i, imageπ (he.idem i) X ≫ ((imageFunctor (he.idem i)).map f).hom ≫ imageι (he.idem i) Y =
      f := by
  have h (i : I) : imageπ (he.idem i) X ≫ ((imageFunctor (he.idem i)).map f).hom ≫
      imageι (he.idem i) Y = (e i).app X ≫ f := by
    rw [imageπ_imageFunctor_map_hom_assoc, imageπ_imageι, naturality]
  simp only [h]
  rw [← Preadditive.sum_comp, ← app_sum, he.complete, app_one, Category.id_comp]

instance faithful_decompositionFunctor :
    (decompositionFunctor he.toOrthogonalIdempotents).Faithful where
  map_injective {X Y} f g hfg := by
    have h (i : I) : (imageFunctor (he.idem i)).map f = (imageFunctor (he.idem i)).map g :=
      congrFun hfg i
    rw [← sum_imageπ_imageFunctor_map_hom_imageι he f,
      ← sum_imageπ_imageFunctor_map_hom_imageι he g]
    simp only [h]

/-- An object is a biproduct of the images of the idempotents on it. -/
noncomputable def isBilimitImageBicone (X : C) :
    (imageBicone he.toOrthogonalIdempotents X).IsBilimit :=
  have h : ∑ i, imageπ (he.idem i) X ≫ imageι (he.idem i) X = 𝟙 X := by
    simp only [imageπ_imageι]
    rw [← app_sum, he.complete, app_one]
  -- The point of the bicone is `X`, so `h` is the condition on the bicone.
  isBilimitOfTotal _ h

/-- The images of the idempotents on an object have a biproduct. This is not an instance, because
instance search cannot find the hypothesis `he`. -/
lemma hasBiproduct_image (X : C) : HasBiproduct fun i ↦ image (he.idem i) X :=
  .mk ⟨imageBicone he.toOrthogonalIdempotents X, isBilimitImageBicone he X⟩

/-- An object is isomorphic to the biproduct of the images of the idempotents on it. -/
noncomputable def isoBiproductImage (X : C) :
    haveI := hasBiproduct_image he X
    X ≅ ⨁ fun i ↦ image (he.idem i) X :=
  haveI := hasBiproduct_image he X
  biproduct.uniqueUpToIso _ (isBilimitImageBicone he X)

@[simp]
lemma isoBiproductImage_hom (X : C) :
    haveI := hasBiproduct_image he X
    (isoBiproductImage he X).hom = biproduct.lift fun i ↦ imageπ (he.idem i) X := (rfl)

@[simp]
lemma isoBiproductImage_inv (X : C) :
    haveI := hasBiproduct_image he X
    (isoBiproductImage he X).inv = biproduct.desc fun i ↦ imageι (he.idem i) X := (rfl)

variable [HasBiproductsOfShape I C]

private lemma comp_lift_imageπ {X Y : C} (f : X ⟶ Y) :
    f ≫ biproduct.lift (fun i ↦ imageπ (he.idem i) Y) =
      biproduct.lift (fun i ↦ imageπ (he.idem i) X) ≫
        biproduct.map (f := fun i ↦ image (he.idem i) X) (g := fun i ↦ image (he.idem i) Y)
          fun i ↦ ((imageFunctor (he.idem i)).map f).hom := by
  refine biproduct.hom_ext _ _ fun j ↦ ?_
  simp only [Category.assoc, biproduct.lift_π, biproduct.map_π, biproduct.lift_π_assoc]
  exact (imageπ_imageFunctor_map_hom (he.idem j) f).symm

private lemma imageFunctor_map_lift_hom_comp (X : C) (j : I) :
    ((imageFunctor (he.idem j)).map (biproduct.lift fun i ↦ imageπ (he.idem i) X)).hom ≫
      imageι (he.idem j) (⨁ fun i ↦ image (he.idem i) X) ≫ biproduct.π _ j =
        𝟙 (image (he.idem j) X) := by
  rw [imageFunctor_map_hom_imageι_assoc, biproduct.lift_π, imageι_imageπ]

/-- **A finite complete orthogonal family of central idempotents decomposes a category.** If
idempotents split in `C` and `C` has biproducts indexed by the family, then `C` is equivalent to the
product of the full subcategories of the objects on which the idempotents act as the identity. The
inverse sends a family of objects to its biproduct. -/
@[expose]
noncomputable def decompositionEquivalence : C ≌ ∀ i, (e i).isIdentityOn.FullSubcategory where
  functor := decompositionFunctor he.toOrthogonalIdempotents
  inverse := biproductFunctor e
  unitIso := NatIso.ofComponents (fun X ↦ isoBiproductImage he X) fun f ↦ by
    simp only [Functor.id_map, Functor.comp_map, isoBiproductImage_hom, biproductFunctor_map,
      decompositionFunctor_map]
    exact comp_lift_imageπ he f
  counitIso := NatIso.ofComponents
    (fun Y ↦ Pi.isoMk fun j ↦ (e j).isIdentityOn.isoMk
      (imageBiproductIso he.toOrthogonalIdempotents (fun i ↦ (Y i).obj)
        (fun i ↦ (Y i).property) j))
    fun g ↦ by
      refine funext fun j ↦ ObjectProperty.hom_ext _ ?_
      simp only [Functor.comp_map, Functor.id_map, Pi.comp_apply, Pi.isoMk_hom,
        ObjectProperty.FullSubcategory.comp_hom, biproductFunctor_map]
      -- The rest unfolds `decompositionFunctor` at the index `j` and `ObjectProperty.isoMk`.
      exact imageFunctor_map_biproductMap_hom_comp he.toOrthogonalIdempotents
        (fun i ↦ (g i).hom) j
  functor_unitIso_comp X := by
    refine funext fun j ↦ ObjectProperty.hom_ext _ ?_
    simp only [NatIso.ofComponents_hom_app, Pi.comp_apply, Pi.id_apply, Pi.isoMk_hom,
      ObjectProperty.FullSubcategory.id_hom, decompositionFunctor_map]
    -- The rest unfolds the composition in the full subcategory, `ObjectProperty.isoMk` and
    -- `isoBiproductImage`, whose value is `isoBiproductImage_hom`.
    exact imageFunctor_map_lift_hom_comp he X j

@[simp]
lemma decompositionEquivalence_functor :
    (decompositionEquivalence he).functor = decompositionFunctor he.toOrthogonalIdempotents :=
  (rfl)

@[simp]
lemma decompositionEquivalence_inverse :
    (decompositionEquivalence he).inverse = biproductFunctor e := (rfl)

@[simp]
lemma decompositionEquivalence_unitIso_hom_app (X : C) :
    (decompositionEquivalence he).unitIso.hom.app X = (isoBiproductImage he X).hom := (rfl)

@[simp]
lemma decompositionEquivalence_unitIso_inv_app (X : C) :
    (decompositionEquivalence he).unitIso.inv.app X = (isoBiproductImage he X).inv := (rfl)

@[simp]
lemma decompositionEquivalence_counitIso_hom_app_hom
    (Y : ∀ i, (e i).isIdentityOn.FullSubcategory) (j : I) :
    ((decompositionEquivalence he).counitIso.hom.app Y j).hom =
      (imageBiproductIso he.toOrthogonalIdempotents (fun i ↦ (Y i).obj)
        (fun i ↦ (Y i).property) j).hom := (rfl)

@[simp]
lemma decompositionEquivalence_counitIso_inv_app_hom
    (Y : ∀ i, (e i).isIdentityOn.FullSubcategory) (j : I) :
    ((decompositionEquivalence he).counitIso.inv.app Y j).hom =
      (imageBiproductIso he.toOrthogonalIdempotents (fun i ↦ (Y i).obj)
        (fun i ↦ (Y i).property) j).inv := (rfl)

instance isEquivalence_decompositionFunctor :
    (decompositionFunctor he.toOrthogonalIdempotents).IsEquivalence :=
  (decompositionEquivalence he).isEquivalence_functor

end Complete

end Preadditive

end CategoryTheory.CatCenter
