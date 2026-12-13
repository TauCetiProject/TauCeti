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

/-- Applying the right adjoint to a transpose is Kleisli extension for the induced monad. -/
theorem map_homEquiv_symm_toMonad {X Y : C} (g : X ⟶ R.obj (L.obj Y)) :
    R.map ((adj.homEquiv X (L.obj Y)).symm g) =
      adj.toMonad.map g ≫ adj.toMonad.μ.app Y := by
  rw [adj.homEquiv_counit, R.map_comp]
  -- Normalize the induced monad's dependent object types and multiplication.
  rfl

/-- The comparison from the Kleisli category to the category realizing an adjunction.
It sends a Kleisli map to its adjunction transpose. Its object map is exposed so
the boundary types of the transpose compute. -/
@[expose]
def kleisliComparison : Kleisli adj.toMonad ⥤ D where
  obj X := L.obj X.of
  map {X Y} f := (adj.homEquiv X.of (L.obj Y.of)).symm f.of
  map_id X := adj.homEquiv_symm_unit X.of
  map_comp {X Y Z} f g := by
    simp only [Kleisli.category_comp_of]
    have hg := adj.map_homEquiv_symm_toMonad g.of
    -- Normalize the monad's dependent object types before substituting its map identity.
    dsimp only [toMonad, Functor.comp_map, Functor.comp_obj] at hg ⊢
    rw [← hg, adj.homEquiv_naturality_right_symm]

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
  simp only [Functor.comp_map, kleisliComparison_map, Kleisli.Adjunction.toKleisli_map_of,
    Kleisli.Adjunction.toKleisli_obj_of, toMonad_η]
  -- Re-elaborate the transpose to normalize the unit's dependent target after rewriting.
  change (adj.homEquiv X (L.obj Y)).symm (f ≫ adj.unit.app Y) = L.map f
  rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_symm_unit, Category.comp_id]

/-- Following the comparison by the right adjoint recovers the Kleisli right adjoint. -/
@[simp]
theorem kleisliComparison_comp_right :
    adj.kleisliComparison ⋙ R = Kleisli.Adjunction.fromKleisli adj.toMonad := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  simp only [Functor.comp_map, kleisliComparison_map, Kleisli.Adjunction.fromKleisli_map]
  exact adj.map_homEquiv_symm_toMonad f.of

/-- The comparison is fully faithful, with adjunction transposition as its computable inverse
on morphisms. The body is exposed so this inverse computes. -/
@[expose, simps]
def fullyFaithfulKleisliComparison : adj.kleisliComparison.FullyFaithful where
  preimage {X Y} g := ⟨adj.homEquiv X.of (L.obj Y.of) g⟩
  map_preimage g := (adj.homEquiv _ _).symm_apply_apply g
  preimage_map f := Kleisli.hom_ext ((adj.homEquiv _ _).apply_symm_apply f.of)

/-- Every map between images of the left adjoint is a Kleisli map. -/
instance : adj.kleisliComparison.Full := adj.fullyFaithfulKleisliComparison.full

/-- Distinct Kleisli maps have distinct adjunction transposes. -/
instance : adj.kleisliComparison.Faithful := adj.fullyFaithfulKleisliComparison.faithful

/-- The preimage of a map under the comparison is its adjunction transpose. -/
@[simp]
theorem kleisliComparison_preimage {X Y : Kleisli adj.toMonad}
    (g : L.obj X.of ⟶ L.obj Y.of) :
    adj.kleisliComparison.preimage g = ⟨adj.homEquiv X.of (L.obj Y.of) g⟩ := by
  simpa only [kleisliComparison_map, Equiv.symm_apply_apply] using
    adj.kleisliComparison.preimage_map
      (⟨adj.homEquiv X.of (L.obj Y.of) g⟩ : X ⟶ Y)

/-- The comparison is bijective on objects precisely when the left adjoint is. -/
theorem kleisliComparison_obj_bijective_iff :
    Function.Bijective adj.kleisliComparison.obj ↔ Function.Bijective L.obj := by
  let e : Kleisli adj.toMonad ≃ C :=
    ⟨Kleisli.of, Kleisli.mk _, Kleisli.mk_of, Kleisli.of_mk⟩
  have hobj : adj.kleisliComparison.obj = L.obj ∘ e := funext adj.kleisliComparison_obj
  rw [hobj]
  exact e.bijective_comp L.obj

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

/-- The inverse comparison recovers the object that a left adjoint was applied to. -/
@[simp]
theorem kleisliIso_inverse_obj_obj (h : Function.Bijective L.obj) (X : C) :
    (adj.kleisliIso h).inverse.obj (L.obj X) = Kleisli.mk _ X := by
  simpa only [IsoCat.objEquiv_apply, IsoCat.objEquiv_symm_apply, kleisliIso_functor,
    kleisliComparison_obj, Kleisli.of_mk] using
    (adj.kleisliIso h).objEquiv.symm_apply_apply (Kleisli.mk _ X)

/-- On images of the left adjoint, the inverse comparison is adjunction transposition,
with equality transports identifying the recovered objects. -/
@[simp]
theorem kleisliIso_inverse_map (h : Function.Bijective L.obj) {X Y : C}
    (g : L.obj X ⟶ L.obj Y) :
    (adj.kleisliIso h).inverse.map g =
      eqToHom (adj.kleisliIso_inverse_obj_obj h X) ≫
        (⟨adj.homEquiv X (L.obj Y) g⟩ : Kleisli.mk _ X ⟶ Kleisli.mk _ Y) ≫
        eqToHom (adj.kleisliIso_inverse_obj_obj h Y).symm := by
  -- Congruence of the strict inverse law supplies exactly the endpoint transports.
  convert! Functor.congr_hom (adj.kleisliIso h).unit_eq.symm
    (⟨adj.homEquiv X (L.obj Y) g⟩ : Kleisli.mk _ X ⟶ Kleisli.mk _ Y) using 1
  simp only [Functor.comp_map]
  congr 1
  symm
  apply eq_of_heq
  refine (Functor.hcongr_hom (adj.kleisliIso_functor h) _).trans ?_
  exact heq_of_eq (adj.fullyFaithfulKleisliComparison.map_preimage g)

end CategoryTheory.Adjunction
