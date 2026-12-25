/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Local

/-!
# Local lifts along a homomorphism with a right inverse

For a homomorphism `φ : B ⟶ D` of sheaves of groups on a slice site with a right inverse `s`, every
`D`-torsor `P` has a lift, so its restriction along every `f : V ⟶ U` has the restricted lift,
without passing to a cover. The homomorphism `φ` is locally surjective, so any two lifts are locally
isomorphic. The site is one whose object universe is larger than its arrow and coefficient
universes, as for the big étale site.
-/

public section

noncomputable section

open CategoryTheory Opposite
open CategoryTheory.Sheaf CategoryTheory.Sheaf.Torsor

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [∀ V, HasWeakSheafify (J.over V) (Type u)] [∀ V, (J.over V).WEqualsLocallyBijective (Type u)]
  {U : C} {B D : Sheaf (J.over U) GrpCat.{u}} {φ : B ⟶ D} (s : D ⟶ B) (hs : s ≫ φ = 𝟙 D)
  (P : Torsor D)

include hs

example {V : C} (f : V ⟶ U) :
    Nonempty (LiftingFiber ((J.overMapPullback GrpCat.{u} f).map φ)
      (P.restrict (J.over V) (Over.map f))) :=
  (LiftingFiber.nonempty_of_split φ P s hs).map (LiftingFiber.restrict _ (Over.map f) φ P).obj

example (L M : LiftingFiber φ P) : ∃ S ∈ J U, ∀ ⦃V : C⦄ (f : V ⟶ U), S f →
    Nonempty ((LiftingFiber.restrict (J.over V) (Over.map f) φ P).obj L ≅
      (LiftingFiber.restrict (J.over V) (Over.map f) φ P).obj M) := by
  have : Presheaf.IsLocallySurjective (J.over U) (s.hom ≫ φ.hom) := by
    rw [← ObjectProperty.FullSubcategory.comp_hom, hs]
    exact Sheaf.isLocallySurjective_of_iso (𝟙 D)
  have : Sheaf.IsLocallySurjective φ :=
    Presheaf.isLocallySurjective_of_isLocallySurjective (J.over U) s.hom φ.hom
  exact LiftingFiber.exists_mem_forall_nonempty_iso L M
