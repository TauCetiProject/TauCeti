/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Adjunction
public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.IsoCat

/-!
# The Kleisli comparison of an adjunction

For an adjunction `L ⊣ R`, the Kleisli category of its induced monad embeds fully
faithfully in the target of `L`. Its objects are sent to `L.obj X`, and its maps
are sent to their adjunction transposes. Thus, if `L` is bijective on objects,
the comparison is an isomorphism of categories. This describes categories whose
objects are uniquely obtained by applying a left adjoint, without requiring that
left adjoint itself be fully faithful.

The construction uses Mathlib's Kleisli category by Wojciech Nawrocki and
Bhavik Mehta, and its strict category inverse API by Fernando Chu.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)

/-- The comparison from the Kleisli category to the category realizing an adjunction.
It sends a Kleisli map to its adjunction transpose. Its object map is exposed so
the boundary types of the transpose compute. -/
@[expose]
def kleisliComparison : Kleisli adj.toMonad ⥤ D where
  obj X := L.obj X.of
  map {X Y} f := (adj.homEquiv X.of (L.obj Y.of)).symm f.of
  map_id X := adj.homEquiv_symm_unit X.of
  map_comp {X Y Z} f g := by
    -- Expose Kleisli composition and the induced multiplication while retaining
    -- the named monad in the dependent types of X, Y and Z.
    change (adj.homEquiv X.of (L.obj Z.of)).symm
      (f.of ≫ R.map (L.map g.of) ≫ R.map (adj.counit.app (L.obj Z.of))) = _
    -- Extended rewriting identifies the induced monad's object map with R.obj ∘ L.obj.
    erw [← R.map_comp, adj.homEquiv_naturality_right_symm]
    rfl

@[simp]
theorem kleisliComparison_obj (X : Kleisli adj.toMonad) :
    adj.kleisliComparison.obj X = L.obj X.of := (rfl)

/-- The comparison map is the inverse of the adjunction hom equivalence. -/
@[simp]
theorem kleisliComparison_map {X Y : Kleisli adj.toMonad} (f : X ⟶ Y) :
    adj.kleisliComparison.map f = (adj.homEquiv X.of (L.obj Y.of)).symm f.of := (rfl)

/-- The comparison carries the free Kleisli functor to the original left adjoint. -/
@[simp]
theorem toKleisli_comp_kleisliComparison :
    Kleisli.Adjunction.toKleisli adj.toMonad ⋙ adj.kleisliComparison = L := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  -- Expose the free Kleisli map while keeping the transpose's endpoints in D.
  change (adj.homEquiv X (L.obj Y)).symm (f ≫ adj.unit.app Y) = L.map f
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_symm_unit, Category.comp_id]

/-- Following the comparison by the right adjoint recovers the Kleisli right adjoint. -/
@[simp]
theorem kleisliComparison_comp_right :
    adj.kleisliComparison ⋙ R = Kleisli.Adjunction.fromKleisli adj.toMonad := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  -- The Kleisli right adjoint uses the multiplication R.map of the counit.
  change R.map ((adj.homEquiv X.of (L.obj Y.of)).symm f.of) =
    R.map (L.map f.of) ≫ R.map (adj.counit.app (L.obj Y.of))
  -- The source of f.of contains the induced monad wrapper.
  erw [adj.homEquiv_counit, R.map_comp]
  rfl

/-- Every map between images of the left adjoint is a Kleisli map. -/
instance : adj.kleisliComparison.Full where
  map_surjective {X Y} f :=
    ⟨⟨adj.homEquiv X.of (L.obj Y.of) f⟩, (adj.homEquiv _ _).symm_apply_apply f⟩

/-- Distinct Kleisli maps have distinct adjunction transposes. -/
instance : adj.kleisliComparison.Faithful where
  map_injective h := Kleisli.hom_ext ((adj.homEquiv _ _).symm.injective h)

/-- The comparison is bijective on objects precisely when the left adjoint is. -/
theorem kleisliComparison_obj_bijective_iff :
    Function.Bijective adj.kleisliComparison.obj ↔ Function.Bijective L.obj := by
  constructor
  · rintro ⟨hi, hs⟩
    constructor
    · intro X Y h
      exact congrArg Kleisli.of (hi (a₁ := Kleisli.mk _ X) (a₂ := Kleisli.mk _ Y) h)
    · intro Y
      obtain ⟨X, h⟩ := hs Y
      exact ⟨X.of, h⟩
  · rintro ⟨hi, hs⟩
    constructor
    · rintro ⟨X⟩ ⟨Y⟩ h
      exact congrArg (Kleisli.mk _) (hi h)
    · intro Y
      obtain ⟨X, h⟩ := hs Y
      exact ⟨Kleisli.mk _ X, h⟩

/-- An adjunction with bijective left object map presents its target as a Kleisli
category, with strict inverse functor laws. Its forward object map is exposed
so cells can be stated with their original boundaries. -/
@[expose]
noncomputable def kleisliIso (h : Function.Bijective L.obj) :
    IsoCat (Kleisli adj.toMonad) D := by
  letI : adj.kleisliComparison.IsIso :=
    { bijective_obj := adj.kleisliComparison_obj_bijective_iff.mpr h }
  exact adj.kleisliComparison.asIsomorphism

@[simp]
theorem kleisliIso_functor (h : Function.Bijective L.obj) :
    (adj.kleisliIso h).functor = adj.kleisliComparison := (rfl)

end CategoryTheory.Adjunction
