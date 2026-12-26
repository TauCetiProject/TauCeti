/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.CategoryTheory.Subobject.Functor
import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.Pullback

/-!
# Subobjects along an exact functor

An exact functor `F : C ⥤ D` between abelian categories sends subobjects of `X` to subobjects of
`F.obj X` (`CategoryTheory.Functor.mapSubobject`). This map commutes with images and inverse images
along morphisms, with kernels, and with finite infima and suprema. If `F` is also faithful, it
reflects the order. Hence identities between subobjects that are built from these operations can be
checked after applying a faithful exact functor, for instance the Freyd-Mitchell embedding into a
category of modules.

## Main results

* `CategoryTheory.Functor.mapSubobject_exists`, `CategoryTheory.Functor.mapSubobject_pullback`:
  compatibility with images and inverse images.
* `CategoryTheory.Functor.mapSubobject_inf`, `CategoryTheory.Functor.mapSubobject_sup`:
  compatibility with infima and suprema.
* `CategoryTheory.Functor.mapSubobject_le_iff_le`: a faithful exact functor reflects the order of
  subobjects.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [PreservesFiniteLimits F] {X Y : C}

@[simp]
theorem mapSubobject_bot : F.mapSubobject X ⊥ = ⊥ := by
  rw [mapSubobject_apply, Subobject.mk_eq_bot_iff_zero, Subobject.bot_arrow, F.map_zero]

/-- A left exact functor commutes with inverse images of subobjects. -/
@[simp]
theorem mapSubobject_pullback (f : X ⟶ Y) (B : Subobject Y) :
    F.mapSubobject X ((Subobject.pullback f).obj B) =
      (Subobject.pullback (F.map f)).obj (F.mapSubobject Y B) := by
  rw [mapSubobject_apply, mapSubobject_apply,
    Subobject.pullback_obj_mk ((Subobject.isPullback f B).map F)]

/-- A left exact functor commutes with kernels. -/
@[simp]
theorem mapSubobject_kernelSubobject (f : X ⟶ Y) :
    F.mapSubobject X (kernelSubobject f) = kernelSubobject (F.map f) := by
  rw [← Subobject.pullback_bot, mapSubobject_pullback, mapSubobject_bot, Subobject.pullback_bot]

variable [PreservesFiniteColimits F]

/-- An exact functor commutes with images of morphisms. -/
@[simp]
theorem mapSubobject_imageSubobject (f : X ⟶ Y) :
    F.mapSubobject Y (imageSubobject f) = imageSubobject (F.map f) := by
  have : StrongEpi (F.map (factorThruImageSubobject f)) := strongEpi_of_epi _
  have h : F.map (factorThruImageSubobject f) ≫ F.map (imageSubobject f).arrow = F.map f := by
    rw [← F.map_comp, imageSubobject_arrow_comp]
  rw [mapSubobject_apply, Subobject.mk_eq_imageSubobject_of_mono _ _ h]

/-- An exact functor commutes with images of subobjects. -/
@[simp]
theorem mapSubobject_exists (f : X ⟶ Y) (B : Subobject X) :
    F.mapSubobject Y ((Subobject.exists f).obj B) =
      (Subobject.exists (F.map f)).obj (F.mapSubobject X B) := by
  rw [Subobject.exists_eq_imageSubobject, mapSubobject_imageSubobject, F.map_comp,
    ← Subobject.exists_obj_imageSubobject, imageSubobject_mono, mapSubobject_apply]

/-- An exact functor commutes with infima of subobjects. -/
@[simp]
theorem mapSubobject_inf (A B : Subobject X) :
    F.mapSubobject X (A ⊓ B) = F.mapSubobject X A ⊓ F.mapSubobject X B := by
  have h := Subobject.exists_pullback_eq_inf_of_mono B.arrow A
  rw [Subobject.mk_arrow] at h
  rw [← h, mapSubobject_exists, mapSubobject_pullback, Subobject.exists_pullback_eq_inf_of_mono,
    F.mapSubobject_apply X B]

/-- An exact functor commutes with suprema of subobjects. -/
@[simp]
theorem mapSubobject_sup (A B : Subobject X) :
    F.mapSubobject X (A ⊔ B) = F.mapSubobject X A ⊔ F.mapSubobject X B := by
  have h : kernelSubobject (cokernel.π A.arrow) = A := by
    rw [kernelSubobject_cokernel_π_of_isNormalMonoCategory, Subobject.mk_arrow]
  rw [← h, ← Subobject.pullback_exists_eq_kernelSubobject_sup, mapSubobject_pullback,
    mapSubobject_exists, Subobject.pullback_exists_eq_kernelSubobject_sup,
    mapSubobject_kernelSubobject]

/-- An exact functor commutes with finite suprema of subobjects. -/
theorem mapSubobject_finset_sup {ι : Type*} (s : Finset ι) (B : ι → Subobject X) :
    F.mapSubobject X (s.sup B) = s.sup fun i ↦ F.mapSubobject X (B i) :=
  Finset.apply_sup_eq_sup_comp _ F.mapSubobject_sup F.mapSubobject_bot

variable [F.Faithful]

/-- A faithful exact functor reflects the order of subobjects. -/
@[simp]
theorem mapSubobject_le_iff_le {A B : Subobject X} :
    F.mapSubobject X A ≤ F.mapSubobject X B ↔ A ≤ B := by
  refine ⟨fun h ↦ ?_, fun h ↦ (F.mapSubobject X).monotone h⟩
  by_contra hAB
  have hlt := F.subobjectMk_map_arrow_strictMono X (inf_lt_left.2 hAB)
  simp only [← mapSubobject_apply] at hlt
  exact hlt.ne ((F.mapSubobject_inf A B).trans (inf_eq_left.2 h))

/-- A faithful exact functor is injective on subobjects. -/
theorem mapSubobject_injective : Function.Injective (F.mapSubobject X) := fun _ _ h ↦
  le_antisymm (F.mapSubobject_le_iff_le.1 h.le) (F.mapSubobject_le_iff_le.1 h.ge)

end CategoryTheory.Functor
