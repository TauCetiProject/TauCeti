/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FGModuleCat.Tilting.Perpendicular
public import TauCeti.CategoryTheory.Preadditive.Projectivization.Presentation

/-!
# Projectivization on the tilting perpendicular

For a classical tilting module `T` with contravariantly finite additive closure,
`Hom(T, -)` is fully faithful on the positive right perpendicular of `T` and
preserves short exact sequences there. Its values are finitely generated left
modules over the opposite endomorphism ring, even without Noetherianity of that ring.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Abelian CategoryTheory.ObjectProperty TauCeti

universe u

attribute [local instance] hasExt_of_enoughProjectives

variable {A : Type u} [Ring A] [IsNoetherianRing A] {T : FGModuleCat.{u} A}

/-- Restrict `Hom(T, -)` to the positive right perpendicular and take values in finite
modules. Right approximations ensure finite generation, even for non-tilting `T`. -/
@[expose] noncomputable def perpendicularHomFunctor
    (hfin : (additiveClosure T).IsContravariantlyFinite) :
    (additiveClosure T).positiveExtRightOrthogonal.{u}.FullSubcategory ⥤
      FGModuleCat.{u} (End T)ᵐᵒᵖ :=
  (ModuleCat.isFG _).lift
    ((additiveClosure T).positiveExtRightOrthogonal.{u}.ι ⋙ preadditiveCoyonedaObj T) fun X ↦ by
      obtain ⟨_, _, hp⟩ := isContravariantlyFinite_iff.mp hfin X.obj
      exact isFG_preadditiveCoyonedaObj_obj_of_isRightApproximation hp

/-- For a tilting module the functor to finite modules over its opposite endomorphism
ring is fully faithful on the positive right perpendicular. -/
noncomputable def IsClassicalTilting.fullyFaithfulPerpendicularHomFunctor
    (hT : T.IsClassicalTilting) (hfin : (additiveClosure T).IsContravariantlyFinite) :
    (perpendicularHomFunctor hfin).FullyFaithful := by
  apply Functor.FullyFaithful.ofCompFaithful (G := (ModuleCat.isFG _).ι)
  apply Nonempty.some
  refine (Functor.FullyFaithful.nonempty_iff_map_bijective _).mpr fun X Y ↦ ?_
  have h := preadditiveCoyonedaObj_map_bijective_of_positiveExtRightOrthogonal
    (hT.exists_epi hfin) X.property Y.obj
  exact ⟨fun _ _ e ↦ ObjectProperty.hom_ext _ (h.1 e), fun φ ↦ by
    obtain ⟨f, hf⟩ := h.2 φ
    exact ⟨homMk f, hf⟩⟩

end FGModuleCat
