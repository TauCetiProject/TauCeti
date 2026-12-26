/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Subobject.Limits
public import TauCeti.CategoryTheory.Subobject.Functor
import TauCeti.CategoryTheory.Abelian.Subobject
import TauCeti.CategoryTheory.Subobject.Image
import TauCeti.CategoryTheory.Subobject.Pullback

/-!
# Subobjects along an exact functor

An exact functor `F : C ⥤ D` between abelian categories sends subobjects of `X` to subobjects of
`F.obj X` (`CategoryTheory.Functor.mapSubobject`). This map commutes with images along morphisms and
with finite suprema. Inverse images, kernels and infima need only a functor that preserves pullbacks
or the kernel in question, and a faithful exact functor reflects the order; see
`TauCeti.CategoryTheory.Subobject.Functor`. Hence identities between subobjects that are built from
these operations can be checked after applying a faithful exact functor, for instance the
Freyd-Mitchell embedding into a category of modules.

## Main results

* `CategoryTheory.Functor.mapSubobject_imageSubobject`,
  `CategoryTheory.Functor.mapSubobject_exists`: a functor between abelian categories that preserves
  monomorphisms and epimorphisms commutes with images.
* `CategoryTheory.Functor.mapSubobject_sup`, `CategoryTheory.Functor.mapSubobject_finset_sup`: an
  exact functor commutes with finite suprema.
-/

public section

open CategoryTheory Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D) {X Y : C}

section Images

variable [F.PreservesMonomorphisms] [F.PreservesEpimorphisms]

/-- A functor that preserves monomorphisms and epimorphisms commutes with images of
morphisms. -/
-- `imageSubobject` abbreviates a `Subobject.mk`, so this must come before `mapSubobject_mk`.
@[simp high]
theorem mapSubobject_imageSubobject (f : X ⟶ Y) :
    F.mapSubobject Y (imageSubobject f) = imageSubobject (F.map f) := by
  have : StrongEpi (F.map (factorThruImageSubobject f)) := strongEpi_of_epi _
  have h : F.map (factorThruImageSubobject f) ≫ F.map (imageSubobject f).arrow = F.map f := by
    rw [← F.map_comp, imageSubobject_arrow_comp]
  rw [mapSubobject_apply, Subobject.mk_eq_imageSubobject_of_mono _ _ h]

/-- A functor that preserves monomorphisms and epimorphisms commutes with images of
subobjects. -/
@[simp]
theorem mapSubobject_exists (f : X ⟶ Y) (B : Subobject X) :
    F.mapSubobject Y ((Subobject.exists f).obj B) =
      (Subobject.exists (F.map f)).obj (F.mapSubobject X B) := by
  rw [Subobject.exists_eq_imageSubobject, mapSubobject_imageSubobject, F.map_comp,
    ← Subobject.exists_obj_imageSubobject, imageSubobject_mono, mapSubobject_apply]

end Images

variable [PreservesFiniteLimits F] [PreservesFiniteColimits F]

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
  Finset.apply_sup_eq_sup_comp _ F.mapSubobject_sup (F.mapSubobject_bot X)

end CategoryTheory.Functor
