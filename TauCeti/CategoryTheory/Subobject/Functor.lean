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
public import Mathlib.CategoryTheory.Subobject.ArtinianObject
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.CategoryTheory.Subobject.NoetherianObject
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import TauCeti.CategoryTheory.Subobject.Image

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
  epimorphisms, with balanced target, commutes with images.
* `CategoryTheory.Functor.mapSubobject_sup`, `CategoryTheory.Functor.mapSubobject_finset_sup`: if it
  also preserves binary coproducts, it commutes with finite suprema. For abelian categories this
  holds for each additive functor that preserves monomorphisms and epimorphisms, exact or not.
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
noncomputable def mapSubobject : Subobject X →o Subobject (F.obj X) where
  toFun B := Subobject.mk (F.map B.arrow)
  monotone' A B h := Subobject.mk_le_mk_of_comm (F.map (Subobject.ofLE A B h))
    (by rw [← F.map_comp, Subobject.ofLE_arrow])

/-- The value of `mapSubobject` on `B` is represented by the image of the inclusion of `B`. -/
theorem mapSubobject_apply (B : Subobject X) :
    F.mapSubobject X B = Subobject.mk (F.map B.arrow) :=
  (rfl)

variable {X} in
/-- The subobject represented by a monomorphism `f` is sent to the one represented by `F.map f`. -/
@[simp]
theorem mapSubobject_mk {A : C} (f : A ⟶ X) [Mono f] :
    F.mapSubobject X (Subobject.mk f) = Subobject.mk (F.map f) :=
  Subobject.mk_eq_mk_of_comm _ _ (F.mapIso (Subobject.underlyingIso f)) (by simp [← F.map_comp])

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
theorem mapSubobject_top : F.mapSubobject X ⊤ = ⊤ :=
  (Subobject.isIso_iff_mk_eq_top (F.map (⊤ : Subobject X).arrow)).1 inferInstance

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

variable [F.PreservesEpimorphisms] [HasImages C] [HasEqualizers C] [Balanced D] [HasImages D]
  [HasEqualizers D] {X} {Y : C}

/-- A functor that preserves monomorphisms and epimorphisms, with balanced target, commutes with
images of morphisms. -/
-- `imageSubobject` abbreviates a `Subobject.mk`, so this must come before `mapSubobject_mk`.
@[simp high]
theorem mapSubobject_imageSubobject (f : X ⟶ Y) :
    F.mapSubobject Y (imageSubobject f) = imageSubobject (F.map f) := by
  rw [mapSubobject_apply, ← imageSubobject_mono,
    ← imageSubobject_comp_eq_of_epi (F.map (factorThruImageSubobject f)), ← F.map_comp,
    imageSubobject_arrow_comp]

/-- A functor that preserves monomorphisms and epimorphisms, with balanced target, commutes with
images of subobjects. -/
@[simp]
theorem mapSubobject_exists (f : X ⟶ Y) (B : Subobject X) :
    F.mapSubobject Y ((Subobject.exists f).obj B) =
      (Subobject.exists (F.map f)).obj (F.mapSubobject X B) := by
  rw [Subobject.exists_eq_imageSubobject, mapSubobject_imageSubobject, F.map_comp,
    ← Subobject.exists_obj_imageSubobject, imageSubobject_mono, mapSubobject_apply]

variable [HasBinaryCoproducts C] [HasBinaryCoproducts D]
  [PreservesColimitsOfShape (Discrete WalkingPair) F]

/-- A functor that preserves monomorphisms, epimorphisms and binary coproducts, with balanced
target, commutes with suprema of subobjects. -/
@[simp]
theorem mapSubobject_sup (A B : Subobject X) :
    F.mapSubobject X (A ⊔ B) = F.mapSubobject X A ⊔ F.mapSubobject X B := by
  refine le_antisymm ?_ ((F.mapSubobject X).monotone.le_map_sup A B)
  -- `A ⊔ B` is contained in the image of `A ⨿ B ⟶ X`, and `F` preserves this image.
  have h : A ⊔ B ≤ imageSubobject (coprod.desc A.arrow B.arrow) := sup_le
    (Subobject.le_of_comm (coprod.inl ≫ factorThruImageSubobject _) (by simp))
    (Subobject.le_of_comm (coprod.inr ≫ factorThruImageSubobject _) (by simp))
  refine ((F.mapSubobject X).monotone h).trans ?_
  rw [mapSubobject_imageSubobject]
  let S := F.mapSubobject X A ⊔ F.mapSubobject X B
  have hA : Subobject.mk (F.map A.arrow) ≤ S := le_sup_left
  have hB : Subobject.mk (F.map B.arrow) ≤ S := le_sup_right
  have hc := isColimitOfHasBinaryCoproductOfPreservesColimit F (A : C) (B : C)
  obtain ⟨l, hl, hr⟩ := BinaryCofan.IsColimit.desc' hc (Subobject.ofMkLE _ S hA)
    (Subobject.ofMkLE _ S hB)
  refine imageSubobject_le _ l (BinaryCofan.IsColimit.hom_ext hc ?_ ?_)
  · rw [reassoc_of% hl, Subobject.ofMkLE_arrow]
    simp [← F.map_comp]
  · rw [reassoc_of% hr, Subobject.ofMkLE_arrow]
    simp [← F.map_comp]

open scoped ZeroObject in
/-- A functor that preserves monomorphisms, epimorphisms and binary coproducts, with balanced
target, commutes with finite suprema of subobjects. -/
theorem mapSubobject_finset_sup [HasZeroObject C] [HasZeroObject D] {ι : Type*} (s : Finset ι)
    (B : ι → Subobject X) :
    F.mapSubobject X (s.sup B) = s.sup fun i ↦ F.mapSubobject X (B i) := by
  let := HasZeroObject.zeroMorphismsOfZeroObject (C := C)
  let := HasZeroObject.zeroMorphismsOfZeroObject (C := D)
  -- The two inclusions `0 ⟶ 0 ⨿ 0` agree, so the identity of `F.obj 0` is zero.
  have h0 : IsZero (F.obj (0 : C)) := by
    obtain ⟨l, hl, hr⟩ := BinaryCofan.IsColimit.desc'
      (isColimitOfHasBinaryCoproductOfPreservesColimit F (0 : C) (0 : C)) (𝟙 _) 0
    rw [IsZero.iff_id_eq_zero, ← hl, ← hr]
    exact congrArg (F.map · ≫ l) ((isZero_zero C).eq_of_src _ _)
  have := preservesZeroMorphisms_of_map_zero_object (F := F) h0.isoZero
  exact Finset.apply_sup_eq_sup_comp _ F.mapSubobject_sup (F.mapSubobject_bot X)

end Images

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
  rw [mapSubobject_apply, mapSubobject_apply] at h
  -- After applying `F`, the projection from `A ×[X] B` to `A` has a section, so it is an
  -- isomorphism.
  let s := ((IsPullback.of_hasPullback A.arrow B.arrow).map F).lift (𝟙 _)
    (Subobject.ofMkLEMk _ _ h) (by simp)
  have hs : s ≫ F.map (pullback.fst A.arrow B.arrow) = 𝟙 _ := IsPullback.lift_fst ..
  have : IsSplitEpi (F.map (pullback.fst A.arrow B.arrow)) := ⟨⟨⟨s, hs⟩⟩⟩
  have : IsIso (F.map (pullback.fst A.arrow B.arrow)) := isIso_of_mono_of_isSplitEpi _
  have := isIso_of_reflects_iso (pullback.fst A.arrow B.arrow) F
  exact Subobject.le_of_comm
    (CategoryTheory.inv (pullback.fst A.arrow B.arrow) ≫ pullback.snd A.arrow B.arrow)
    (by rw [Category.assoc, ← pullback.condition, IsIso.inv_hom_id_assoc])

/-- A functor that preserves pullbacks and reflects isomorphisms is injective on subobjects. -/
theorem mapSubobject_injective : Function.Injective (F.mapSubobject X) := fun _ _ h ↦
  le_antisymm (F.mapSubobject_le_iff_le.1 h.le) (F.mapSubobject_le_iff_le.1 h.ge)

end CategoryTheory.Functor
