/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Functor.EpiMono
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts

/-!
# Subobjects and chain conditions along a functor

A functor `F : C ⥤ D` that preserves monomorphisms sends a subobject `B` of `X` to the subobject of
`F.obj X` represented by the image of the inclusion of `B`. If `F` also reflects isomorphisms, for
instance if it forgets a grading or another additional structure, this map is strictly monotone.
Hence `X` satisfies the ascending (descending) chain condition on subobjects as soon as `F.obj X`
does.

For an equivalence of categories the map is an order isomorphism, and both implications are
equivalences; see `CategoryTheory.Equivalence.subobjectOrderIso`.

## Main definitions

* `CategoryTheory.Functor.mapSubobject`: the map on subobjects induced by a functor that preserves
  monomorphisms.

## Main results

* `CategoryTheory.Functor.mapSubobject_mk`: the value on the subobject that a monomorphism
  represents.
* `CategoryTheory.Functor.mapSubobject_pullback`, `CategoryTheory.Functor.mapSubobject_inf`: a
  functor that preserves pullbacks commutes with inverse images and infima of subobjects.
* `CategoryTheory.Functor.mapSubobject_kernelSubobject`: compatibility with a kernel that the
  functor preserves.
* `CategoryTheory.Functor.mapSubobject_imageSubobject`,
  `CategoryTheory.Functor.mapSubobject_exists`: a functor that preserves monomorphisms and
  epimorphisms, with balanced target, commutes with images, if morphisms of the source map onto
  their images by epimorphisms.
* `CategoryTheory.Functor.mapSubobject_sup`, `CategoryTheory.Functor.mapSubobject_finset_sup`: if it
  also preserves binary coproducts, it commutes with finite suprema. For abelian categories this
  holds for each additive functor that preserves monomorphisms and epimorphisms, exact or not.
* `CategoryTheory.Functor.mapSubobject_surjective_of_isLocalization`: every subobject of `F.obj X`
  comes from a subobject of `X`, if `F` is the localization functor of a class of morphisms with a
  calculus of right fractions, and preserves monomorphisms and epimorphisms.
* `CategoryTheory.Functor.mapSubobject_le_iff_le`: a functor that preserves pullbacks and reflects
  isomorphisms reflects the order of subobjects.
* `CategoryTheory.Functor.mapSubobject_strictMono`: a functor that preserves monomorphisms
  and reflects isomorphisms is strictly monotone on subobjects.
* `CategoryTheory.Functor.isNoetherianObject_of_obj` and
  `CategoryTheory.Functor.isArtinianObject_of_obj`: such a functor reflects Noetherian and Artinian
  objects.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [F.PreservesMonomorphisms] (X : C)

/-- A functor that preserves monomorphisms sends a subobject `B` of `X` to the subobject of
`F.obj X` represented by the image of the inclusion of `B`. -/
noncomputable def mapSubobject : Subobject X →o Subobject (F.obj X) :=
  (Subobject.lower (MonoOver.lift (Over.post F) fun f ↦ by dsimp; infer_instance)).toOrderHom

variable {X} in
/-- The subobject represented by a monomorphism `f` is sent to the one represented by `F.map f`. -/
@[simp]
theorem mapSubobject_mk {A : C} (f : A ⟶ X) [Mono f] :
    F.mapSubobject X (Subobject.mk f) = Subobject.mk (F.map f) :=
  -- `Subobject.lower` is defined on representatives, and Mathlib has no lemma for its value on
  -- `Subobject.mk f`.
  (rfl)

/-- The value of `mapSubobject` on `B` is represented by the image of the inclusion of `B`. -/
theorem mapSubobject_apply (B : Subobject X) :
    F.mapSubobject X B = Subobject.mk (F.map B.arrow) := by
  rw [← mapSubobject_mk, Subobject.mk_arrow]

variable {X} in
/-- The map on subobjects commutes with composition with a monomorphism. -/
@[simp]
theorem mapSubobject_map {Y : C} (f : X ⟶ Y) [Mono f] (B : Subobject X) :
    F.mapSubobject Y ((Subobject.map f).obj B) =
      (Subobject.map (F.map f)).obj (F.mapSubobject X B) := by
  rw [← Subobject.mk_arrow B]
  simp only [Subobject.map_mk, mapSubobject_mk, F.map_comp]

/-- A functor that preserves monomorphisms sends the largest subobject to the largest one. -/
@[simp]
theorem mapSubobject_top : F.mapSubobject X ⊤ = ⊤ := by
  rw [mapSubobject_apply]
  exact Subobject.mk_eq_top_of_isIso _

section Zero

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]

/-- A functor that preserves monomorphisms and zero morphisms sends the zero subobject to the zero
subobject. -/
@[simp]
theorem mapSubobject_bot [HasZeroObject C] [HasZeroObject D] : F.mapSubobject X ⊥ = ⊥ := by
  rw [mapSubobject_apply, Subobject.mk_eq_bot_iff_zero, Subobject.bot_arrow, F.map_zero]

variable {X} in
/-- A functor that preserves the kernel of `f` sends the kernel subobject of `f` to that of
`F.map f`. -/
-- `kernelSubobject` abbreviates a `Subobject.mk`, so this must come before `mapSubobject_mk`.
@[simp high]
theorem mapSubobject_kernelSubobject {Y : C} (f : X ⟶ Y) [HasKernel f] [HasKernel (F.map f)]
    [PreservesLimit (parallelPair f 0) F] :
    F.mapSubobject X (kernelSubobject f) = kernelSubobject (F.map f) := by
  rw [mapSubobject_mk]
  exact Subobject.mk_eq_mk_of_comm _ _ (PreservesKernel.iso F f)
    (by rw [PreservesKernel.iso_hom, kernelComparison_comp_ι])

end Zero

section Images

variable [F.PreservesEpimorphisms] [Balanced D] {X} {Y : C}

/-- A functor that preserves monomorphisms and epimorphisms, with balanced target, commutes with
the image of a morphism `f` if `f` and `F.map f` have images and `f` maps onto its image by an
epimorphism. -/
-- `imageSubobject` abbreviates a `Subobject.mk`, so this must come before `mapSubobject_mk`.
@[simp high]
theorem mapSubobject_imageSubobject (f : X ⟶ Y) [HasImage f] [HasImage (F.map f)]
    [Epi (factorThruImage f)] :
    F.mapSubobject Y (imageSubobject f) = imageSubobject (F.map f) := by
  -- `F` sends the image factorization of `f` to an epimorphism followed by a monomorphism.
  let Φ : MonoFactorisation (F.map f) :=
    { I := F.obj (image f)
      m := F.map (image.ι f)
      e := F.map (factorThruImage f)
      fac := by rw [← F.map_comp, image.fac] }
  have : Epi Φ.e := F.map_epi (factorThruImage f)
  -- The comparison with the image of `F.map f` is a monomorphism and an epimorphism.
  have : Epi (image.lift Φ) := epi_of_epi_fac (image.fac_lift Φ)
  have : IsIso (image.lift Φ) := isIso_of_mono_of_epi _
  rw [mapSubobject_mk]
  exact (Subobject.mk_eq_mk_of_comm _ _ (asIso (image.lift Φ)) (image.lift_fac Φ)).symm

variable [HasImages C] [HasImages D] [∀ {A B : C} (g : A ⟶ B), Epi (factorThruImage g)]

/-- A functor that preserves monomorphisms and epimorphisms, with balanced target, commutes with
images of subobjects, if each morphism of the source maps onto its image by an epimorphism. -/
@[simp]
theorem mapSubobject_exists (f : X ⟶ Y) (B : Subobject X) :
    F.mapSubobject Y ((Subobject.exists f).obj B) =
      (Subobject.exists (F.map f)).obj (F.mapSubobject X B) := by
  rw [Subobject.exists_eq_imageSubobject, mapSubobject_imageSubobject, F.map_comp,
    mapSubobject_apply, Subobject.exists_mk_eq_imageSubobject]

variable [HasBinaryCoproducts C] [HasBinaryCoproducts D]
  [PreservesColimitsOfShape (Discrete WalkingPair) F]

/-- A functor that preserves monomorphisms, epimorphisms and binary coproducts, with balanced
target, commutes with suprema of subobjects, if each morphism of the source maps onto its image by
an epimorphism. -/
@[simp]
theorem mapSubobject_sup (A B : Subobject X) :
    F.mapSubobject X (A ⊔ B) = F.mapSubobject X A ⊔ F.mapSubobject X B := by
  refine le_antisymm ?_ ((F.mapSubobject X).monotone.le_map_sup A B)
  have hA := (F.mapSubobject_apply X A).ge.trans
    (le_sup_left : _ ≤ F.mapSubobject X A ⊔ F.mapSubobject X B)
  have hB := (F.mapSubobject_apply X B).ge.trans
    (le_sup_right : _ ≤ F.mapSubobject X A ⊔ F.mapSubobject X B)
  -- The left side is the image of `F.obj (A ⨿ B) ≅ F.obj A ⨿ F.obj B ⟶ F.obj X`.
  rw [Subobject.sup_eq_imageSubobject A B, mapSubobject_imageSubobject]
  refine imageSubobject_le _ (CategoryTheory.inv (coprodComparison F (A : C) (B : C)) ≫
    coprod.desc (Subobject.ofMkLE _ _ hA) (Subobject.ofMkLE _ _ hB)) ?_
  rw [Category.assoc, IsIso.inv_comp_eq]
  ext <;> simp [← F.map_comp]

open scoped ZeroObject in
/-- A functor that preserves monomorphisms, epimorphisms and binary coproducts, with balanced
target, commutes with finite suprema of subobjects, if each morphism of the source maps onto its
image by an epimorphism. -/
@[simp]
theorem mapSubobject_finset_sup [HasZeroObject C] [HasZeroObject D] {ι : Type*} (s : Finset ι)
    (B : ι → Subobject X) :
    F.mapSubobject X (s.sup B) = s.sup fun i ↦ F.mapSubobject X (B i) := by
  let := HasZeroObject.zeroMorphismsOfZeroObject (C := C)
  let := HasZeroObject.zeroMorphismsOfZeroObject (C := D)
  -- The two inclusions `0 ⟶ 0 ⨿ 0` agree, so the identity of `F.obj 0` is zero.
  have h0 : IsZero (F.obj (0 : C)) := by
    have h : (coprod.inl : F.obj (0 : C) ⟶ F.obj 0 ⨿ F.obj 0) = coprod.inr := by
      rw [← cancel_mono (coprodComparison F (0 : C) (0 : C)), inl_coprodComparison,
        inr_coprodComparison, (isZero_zero C).eq_of_src coprod.inl coprod.inr]
    rw [IsZero.iff_id_eq_zero,
      ← coprod.inl_desc (𝟙 (F.obj (0 : C))) (0 : F.obj (0 : C) ⟶ F.obj 0), h, coprod.inr_desc]
  have := preservesZeroMorphisms_of_map_zero_object (F := F) h0.isoZero
  exact Finset.apply_sup_eq_sup_comp _ F.mapSubobject_sup (F.mapSubobject_bot X)

end Images

/-- Let `F` be the localization functor of a class of morphisms with a calculus of right fractions.
If `F` preserves monomorphisms and epimorphisms, with balanced target, and each morphism of the
source maps onto its image by an epimorphism, then every subobject of `F.obj X` is the image of a
subobject of `X`. -/
theorem mapSubobject_surjective_of_isLocalization [F.PreservesEpimorphisms] [Balanced D]
    [HasImages C] [∀ {A B : C} (g : A ⟶ B), Epi (factorThruImage g)] (W : MorphismProperty C)
    [W.HasRightCalculusOfFractions] [F.IsLocalization W] :
    Function.Surjective (F.mapSubobject X) := fun K ↦ by
  have := Localization.essSurj F W
  let e := F.objObjPreimageIso (K : D)
  -- Write the inclusion of `K` as a right fraction, and take the image of its numerator.
  obtain ⟨φ, hφ⟩ := Localization.exists_rightFraction F W (e.hom ≫ K.arrow)
  have := Localization.inverts F W φ.s φ.hs
  have h : F.map φ.f = (F.map φ.s ≫ e.hom) ≫ K.arrow := by
    rw [Category.assoc, hφ, φ.map_s_comp_map]
  have : Mono (F.map φ.f) := h ▸ mono_comp _ _
  refine ⟨imageSubobject φ.f, ?_⟩
  rw [mapSubobject_imageSubobject, imageSubobject_mono]
  exact Subobject.mk_eq_of_comm _ (asIso (F.map φ.s ≫ e.hom)) h.symm

section ReflectsIsomorphisms

variable [F.ReflectsIsomorphisms]

/-- A functor that preserves monomorphisms and reflects isomorphisms is strictly monotone on
subobjects. -/
theorem mapSubobject_strictMono : StrictMono (F.mapSubobject X) := by
  intro B B' h
  rw [mapSubobject_apply, mapSubobject_apply]
  have hcomp : F.map (Subobject.ofLE B B' h.le) ≫ F.map B'.arrow = F.map B.arrow := by
    rw [← F.map_comp, Subobject.ofLE_arrow]
  refine Subobject.mk_lt_mk_of_comm _ hcomp fun _ ↦ h.not_ge ?_
  -- `F` maps the inclusion `B ⟶ B'` to an isomorphism, so it is one.
  have := isIso_of_reflects_iso (Subobject.ofLE B B' h.le) F
  exact Subobject.le_of_comm (CategoryTheory.inv (Subobject.ofLE B B' h.le)) (by simp)

/-- A functor that preserves monomorphisms and reflects isomorphisms reflects Noetherian objects. -/
theorem isNoetherianObject_of_obj [IsNoetherianObject (F.obj X)] : IsNoetherianObject X :=
  ⟨(F.mapSubobject_strictMono X).wellFoundedGT⟩

/-- A functor that preserves monomorphisms and reflects isomorphisms reflects Artinian objects. -/
theorem isArtinianObject_of_obj [IsArtinianObject (F.obj X)] : IsArtinianObject X :=
  ⟨(F.mapSubobject_strictMono X).wellFoundedLT⟩

end ReflectsIsomorphisms

end CategoryTheory.Functor

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) [HasPullbacks C]
  [PreservesLimitsOfShape WalkingCospan F] {X Y : C}

/-- A functor that preserves pullbacks commutes with inverse images of subobjects. -/
@[simp]
theorem mapSubobject_pullback [HasPullbacks D] (f : X ⟶ Y) (B : Subobject Y) :
    F.mapSubobject X ((Subobject.pullback f).obj B) =
      (Subobject.pullback (F.map f)).obj (F.mapSubobject Y B) := by
  rw [mapSubobject_apply, mapSubobject_apply,
    Subobject.pullback_obj_mk ((Subobject.isPullback f B).map F)]

/-- A functor that preserves pullbacks commutes with infima of subobjects. -/
@[simp]
theorem mapSubobject_inf [HasPullbacks D] (A B : Subobject X) :
    F.mapSubobject X (A ⊓ B) = F.mapSubobject X A ⊓ F.mapSubobject X B := by
  rw [Subobject.inf_eq_map_pullback, mapSubobject_map, mapSubobject_pullback,
    F.mapSubobject_apply X A]
  -- `Subobject.mk f` is by definition the class of `MonoOver.mk f`, for which Mathlib states the
  -- formula. The version `Subobject.inf_eq_map_pullback` is only for the chosen arrow.
  exact (Subobject.inf_eq_map_pullback' (MonoOver.mk (F.map A.arrow)) _).symm

variable [F.ReflectsIsomorphisms]

/-- A functor that preserves pullbacks and reflects isomorphisms reflects the order of
subobjects. -/
@[simp]
theorem mapSubobject_le_iff_le {A B : Subobject X} :
    F.mapSubobject X A ≤ F.mapSubobject X B ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ (F.mapSubobject X).monotone h⟩
  -- `F` sends `A ⊓ B` to a pullback, so `A` and `A ⊓ B` have the same image.
  by_contra hAB
  refine (F.mapSubobject_strictMono X (inf_lt_left.2 hAB)).not_ge ?_
  rw [mapSubobject_apply, mapSubobject_apply] at h ⊢
  have sq := (Subobject.inf_isPullback A B).map F
  exact Subobject.mk_le_mk_of_comm (sq.lift (𝟙 _) (Subobject.ofMkLEMk _ _ h) (by simp)) (by
    rw [← Subobject.inf_comp_left, F.map_comp, sq.lift_fst_assoc, Category.id_comp])

/-- A functor that preserves pullbacks and reflects isomorphisms is injective on subobjects. -/
theorem mapSubobject_injective : Function.Injective (F.mapSubobject X) := fun _ _ h ↦
  le_antisymm (F.mapSubobject_le_iff_le.1 h.le) (F.mapSubobject_le_iff_le.1 h.ge)

end CategoryTheory.Functor
