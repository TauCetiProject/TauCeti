/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Action.Basic

/-!
# The essential image of a functor on objects with an action

Let `F` be a fully faithful functor and `G` a monoid. An action of `G` on `F.obj X` comes from a
unique action on `X`. This file describes the essential image of `F.mapAction G`.

## Main results

* `CategoryTheory.Functor.essImage_mapAction`: an object with an action of `G` is in the essential
  image of `F.mapAction G` exactly when its underlying object is in the essential image of `F`.
-/

public section

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) (G : Type*) [Monoid G]

/-- **Transport of actions.** For a fully faithful functor `F`, an object with an action of a monoid
is in the essential image of `F.mapAction G` exactly when its underlying object is in the essential
image of `F`. -/
theorem essImage_mapAction [F.Full] [F.Faithful] :
    (F.mapAction G).essImage = F.essImage.inverseImage (Action.forget D G) := by
  ext Y
  refine ⟨fun ⟨X, ⟨e⟩⟩ ↦ ⟨X.V, ⟨(Action.forget D G).mapIso e⟩⟩, fun ⟨X, ⟨e⟩⟩ ↦ ?_⟩
  replace e : F.obj X ≅ Y.V := e
  let hF := FullyFaithful.ofFullyFaithful F
  let ρ : G →* End X :=
    ((hF.mulEquivEnd X).symm.toMonoidHom.comp e.symm.conj.toMonoidHom).comp Y.ρ
  have hρ (g : G) : (((F.mapAction G).obj { V := X, ρ := ρ }).ρ g).asHom =
      e.hom ≫ (Y.ρ g).asHom ≫ e.inv := by
    rw [mapAction_obj_ρ_apply_asHom]
    simp [ρ, Iso.conj_apply_asHom]
  refine ⟨{ V := X, ρ := ρ }, ⟨Action.mkIso e fun g ↦ (congrArg (· ≫ e.hom) (hρ g)).trans ?_⟩⟩
  simp

end CategoryTheory.Functor
