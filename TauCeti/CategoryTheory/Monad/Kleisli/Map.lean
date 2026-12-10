/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monad.Kleisli
public import Mathlib.CategoryTheory.IsoCat

/-!
# Transporting Kleisli categories along functors

A functor `F : C ⥤ D` with a natural comparison `T ⋙ F ⟶ F ⋙ S` that respects
monad units and multiplications induces a functor `Kleisli T ⥤ Kleisli S`.
It sends a Kleisli arrow `a ⟶ T b` to its image under `F`, followed by the
comparison at `b`. The induced functor commutes strictly with the free Kleisli functors,
and compares with the forgetful Kleisli functors via a natural transformation
`fromKleisliCompHom` (which is a natural isomorphism when the comparison components are
isomorphisms, and yields strict commutation when they are equality transports).

Faithfulness passes from `F` when the comparison components are monomorphisms;
fullness passes when they are split epimorphisms. With invertible comparison,
an isomorphism of categories `F` induces an isomorphism, with strict two-sided
inverse laws. This allows a comparison of monads on different categories to
identify their Kleisli presentations.

Reuse the Kleisli construction of Wojciech Nawrocki and Bhavik Mehta, and the
strict category isomorphism API of Fernando Chu, in Mathlib.
-/

public section

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.Functor

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable (F : C ⥤ D) (T : Monad C) (S : Monad D)
variable (τ : (T : C ⥤ C) ⋙ F ⟶ F ⋙ (S : D ⥤ D))
variable (hη : ∀ X, F.map (T.η.app X) ≫ τ.app X = S.η.app (F.obj X))
variable (hμ : ∀ X, F.map (T.μ.app X) ≫ τ.app X =
  τ.app (T.obj X) ≫ S.map (τ.app X) ≫ S.μ.app (F.obj X))

/-- A unit- and multiplication-preserving monad comparison lifts a functor to
Kleisli categories. The comparison need not be invertible for this construction.
The body is exposed so that the underlying objects in dependent map formulas compute. -/
@[expose]
def mapKleisli : Kleisli T ⥤ Kleisli S where
  obj X := .mk S (F.obj X.of)
  map f := ⟨F.map f.of ≫ τ.app _⟩
  map_id X := Kleisli.hom_ext (hη X.of)
  map_comp {X Y Z} f g := by
    apply Kleisli.hom_ext
    dsimp only [Kleisli.category_comp_of]
    simp [hμ, reassoc_of% (τ.naturality g.of)]

/-- The lifted functor applies the original object map to the underlying object. -/
@[simp]
theorem mapKleisli_obj_of (X : Kleisli T) :
    ((F.mapKleisli T S τ hη hμ).obj X).of = F.obj X.of := (rfl)

/-- A lifted Kleisli map is the image of the original arrow followed by the comparison. -/
@[simp]
theorem mapKleisli_map_of {X Y : Kleisli T} (f : X ⟶ Y) :
    ((F.mapKleisli T S τ hη hμ).map f).of = F.map f.of ≫ τ.app Y.of := (rfl)

/-- Lifting a monad comparison commutes strictly with the free Kleisli functors. -/
theorem toKleisli_comp_mapKleisli :
    Kleisli.Adjunction.toKleisli T ⋙ F.mapKleisli T S τ hη hμ =
      F ⋙ Kleisli.Adjunction.toKleisli S := by
  refine Functor.hext (fun _ ↦ rfl) ?_
  intro X Y f
  apply heq_of_eq
  apply Kleisli.hom_ext
  simp only [comp_map, Kleisli.Adjunction.toKleisli_map_of,
    mapKleisli_map_of, F.map_comp, Category.assoc]
  exact congrArg (F.map f ≫ ·) (hη Y)

/-- A monad comparison induces a natural transformation comparing the forgetful
Kleisli functors with the lifted Kleisli functor. -/
def fromKleisliCompHom :
    Kleisli.Adjunction.fromKleisli T ⋙ F ⟶
      F.mapKleisli T S τ hη hμ ⋙ Kleisli.Adjunction.fromKleisli S where
  app X := τ.app X.of
  naturality X Y α := by
    dsimp only [comp_map, Kleisli.Adjunction.fromKleisli, mapKleisli]
    rw [F.map_comp, Category.assoc, hμ, reassoc_of% (τ.naturality α.of),
      S.map_comp, Category.assoc]

/-- The component of `fromKleisliCompHom` at a Kleisli object is the monad
comparison at the underlying object. -/
@[simp]
theorem fromKleisliCompHom_app (X : Kleisli T) :
    (F.fromKleisliCompHom T S τ hη hμ).app X = τ.app X.of := (rfl)

/-- When the monad comparison components are isomorphisms, `fromKleisliCompHom`
is a natural isomorphism. -/
instance [∀ X, IsIso (τ.app X)] : IsIso (F.fromKleisliCompHom T S τ hη hμ) := by
  have (X : Kleisli T) : IsIso ((F.fromKleisliCompHom T S τ hη hμ).app X) :=
    inferInstanceAs (IsIso (τ.app X.of))
  exact NatIso.isIso_of_isIso_app _

/-- Lifting a monad comparison whose components are equality transports commutes strictly
with the forgetful Kleisli functors. -/
theorem mapKleisli_comp_fromKleisli
    (hobj : ∀ X, F.obj (T.obj X) = S.obj (F.obj X))
    (hτ : ∀ X, τ.app X = eqToHom (hobj X)) :
    F.mapKleisli T S τ hη hμ ⋙ Kleisli.Adjunction.fromKleisli S =
      Kleisli.Adjunction.fromKleisli T ⋙ F := by
  have (X : C) : IsIso (τ.app X) := by
    rw [hτ X]
    infer_instance
  symm
  exact Functor.ext_of_iso (asIso (F.fromKleisliCompHom T S τ hη hμ))
    (fun X ↦ hobj X.of) (fun X ↦ hτ X.of)

/-- A faithful functor induces a faithful Kleisli functor when the comparison
components are monomorphisms. -/
instance [F.Faithful] [∀ X, Mono (τ.app X)] : (F.mapKleisli T S τ hη hμ).Faithful where
  map_injective {X Y} f g h := by
    apply Kleisli.hom_ext
    apply F.map_injective
    apply (cancel_mono (τ.app Y.of)).mp
    exact congrArg Kleisli.Hom.of h

/-- A full functor induces a full Kleisli functor when the comparison components
are split epimorphisms. -/
instance [F.Full] [∀ X, IsSplitEpi (τ.app X)] : (F.mapKleisli T S τ hη hμ).Full where
  map_surjective {X Y} f := by
    let s := section_ (τ.app Y.of)
    have hs := IsSplitEpi.id (τ.app Y.of)
    obtain ⟨g, hg⟩ := F.map_surjective
      (f.of ≫ s : F.obj X.of ⟶ F.obj (T.obj Y.of))
    refine ⟨⟨g⟩, Kleisli.hom_ext ?_⟩
    simp only [mapKleisli_map_of, hg]
    exact (Category.assoc _ _ _).trans
      ((congrArg (f.of ≫ ·) hs).trans (Category.comp_id _))

/-- An invertible monad comparison over a category isomorphism gives a category
isomorphism on Kleisli categories, rather than merely an equivalence. -/
instance [F.IsIso] [IsIso τ] : (F.mapKleisli T S τ hη hμ).IsIso where
  bijective_obj := by
    constructor
    · intro X Y h
      have h' := F.bijective_obj.injective (congrArg Kleisli.of h)
      cases X
      cases Y
      exact congrArg (Kleisli.mk T) h'
    · intro Y
      obtain ⟨X, hX⟩ := F.bijective_obj.surjective Y.of
      refine ⟨.mk T X, ?_⟩
      cases Y
      exact congrArg (Kleisli.mk S) hX

end CategoryTheory.Functor
