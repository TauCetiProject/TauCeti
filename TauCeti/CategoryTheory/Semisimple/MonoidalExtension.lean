/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Semisimple.NaturalExtension
public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import Mathlib.CategoryTheory.Monoidal.Preadditive

/-!
# Checking monoidality on simple objects

For additive functors from a finite semisimple category, tensor products of maps from simple
objects are jointly epimorphic. Consequently the tensor compatibility of a natural transformation
can be checked on pairs of simple objects, while the unit compatibility remains a separate input.
-/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Functor.LaxMonoidal

namespace TauCeti

universe v u v' u'

variable {C : Type u} [Category.{v} C] [Abelian C] [IsFiniteSemisimpleCategory C]
  {D : Type u'} [Category.{v'} D] [Preadditive D] [MonoidalCategory D]
  [MonoidalPreadditive D] {F G : C ⥤ D} [F.Additive] [G.Additive]

/-- Tensor products of maps from simple objects jointly detect morphisms from tensor products
of images under additive functors. -/
theorem tensor_hom_ext_of_simple {X Y : C} {Z : D}
    {f g : F.obj X ⊗ G.obj Y ⟶ Z}
    (h : ∀ (S T : C) [Simple S] [Simple T] (s : S ⟶ X) (t : T ⟶ Y),
      (F.map s ⊗ₘ G.map t) ≫ f = (F.map s ⊗ₘ G.map t) ≫ g) : f = g := by
  apply (F ⋙ tensorRight (G.obj Y)).hom_ext_of_simple
  intro S _ s
  apply (G ⋙ tensorLeft (F.obj S)).hom_ext_of_simple
  intro T _ t
  change (F.obj S ◁ G.map t) ≫ (F.map s ▷ G.obj Y) ≫ f =
    (F.obj S ◁ G.map t) ≫ (F.map s ▷ G.obj Y) ≫ g
  simpa only [← Category.assoc, ← tensorHom_def'] using h S T s t

variable [MonoidalCategory C] [F.LaxMonoidal] [G.LaxMonoidal]

omit [G.Additive] in
/-- A natural transformation with additive source between lax monoidal functors is monoidal when it is
compatible with the unit and with tensor products of simple objects. -/
theorem isMonoidal_of_simple (a : F ⟶ G)
    (hunit : ε F ≫ a.app (𝟙_ C) = ε G)
    (htensor : ∀ (S T : C) [Simple S] [Simple T],
      μ F S T ≫ a.app (S ⊗ T) = (a.app S ⊗ₘ a.app T) ≫ μ G S T) :
    NatTrans.IsMonoidal a where
  unit := hunit
  tensor X Y := by
    apply tensor_hom_ext_of_simple (F := F) (G := F)
    intro S T _ _ s t
    calc
      _ = μ F S T ≫ F.map (s ⊗ₘ t) ≫ a.app (X ⊗ Y) := by
        rw [← Category.assoc, μ_natural, Category.assoc]
      _ = μ F S T ≫ a.app (S ⊗ T) ≫ G.map (s ⊗ₘ t) := by
        rw [a.naturality]
      _ = (a.app S ⊗ₘ a.app T) ≫ μ G S T ≫ G.map (s ⊗ₘ t) := by
        rw [← Category.assoc, htensor, Category.assoc]
      _ = (a.app S ⊗ₘ a.app T) ≫ (G.map s ⊗ₘ G.map t) ≫ μ G X Y := by
        rw [← μ_natural]
      _ = (F.map s ⊗ₘ F.map t) ≫ (a.app X ⊗ₘ a.app Y) ≫ μ G X Y := by
        simp only [← Category.assoc, tensorHom_comp_tensorHom, ← a.naturality]

end TauCeti
