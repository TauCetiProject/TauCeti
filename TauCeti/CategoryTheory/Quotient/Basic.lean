/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.EssentialImage

/-!
# Fullness and faithfulness of functors on quotient categories

Let `F : C ⥤ D` be a functor that takes equal values on morphisms related by `r`. This file records
when the functor `Quotient.lift r F H : Quotient r ⥤ D` is full and when it is faithful.

## Main declarations

* `CategoryTheory.Quotient.full_lift`: it is full if `F` is full.
* `CategoryTheory.Quotient.faithful_lift` and `CategoryTheory.Quotient.faithful_lift_iff`: it is
  faithful if `r` relates all morphisms that `F` identifies, and conversely for a congruence `r`.
-/

public section

namespace CategoryTheory.Quotient

variable {C D : Type*} [Category* C] [Category* D] (r : HomRel C) (F : C ⥤ D)
  (H : ∀ (X Y : C) (f g : X ⟶ Y), r f g → F.map f = F.map g)

/-- The functor on a quotient category that a full functor induces is full. -/
instance full_lift [F.Full] : (lift r F H).Full :=
  Functor.full_of_comp_essSurj _ (functor r) fun _ _ φ ↦ by
    obtain ⟨f, hf⟩ := F.map_surjective φ
    exact ⟨(functor r).map f, (lift_map_functor_map r F H f).trans hf⟩

/-- The functor that `F` induces on the quotient by `r` is faithful if `r` relates all morphisms
that `F` identifies. -/
theorem faithful_lift (hr : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g → r f g) :
    (lift r F H).Faithful :=
  Functor.faithful_of_comp_essSurj _ (functor r) fun X Y f g hfg ↦ by
    obtain ⟨f, rfl⟩ := (functor r).map_surjective f
    obtain ⟨g, rfl⟩ := (functor r).map_surjective g
    exact Quotient.sound r (hr f g (by simpa only [lift_map_functor_map] using hfg))

/-- The functor that `F` induces on the quotient by a congruence `r` is faithful exactly when `r`
relates all morphisms that `F` identifies. -/
theorem faithful_lift_iff [Congruence r] :
    (lift r F H).Faithful ↔ ∀ ⦃X Y : C⦄ (f g : X ⟶ Y), F.map f = F.map g → r f g := by
  refine ⟨fun _ X Y f g h ↦ ?_, faithful_lift r F H⟩
  rw [← functor_map_eq_iff r]
  apply (lift r F H).map_injective
  simpa only [lift_map_functor_map] using h

end CategoryTheory.Quotient
