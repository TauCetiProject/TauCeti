/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import TauCeti.CategoryTheory.Monoidal.Functor.TensorObjHom
import TauCeti.CategoryTheory.Monoidal.Braided.Basic

/-!
# Braiding of tensor products of structure morphisms

For braided functors, the braiding interchanges the two tensor factors of a structure morphism.
The result `CategoryTheory.Functor.map_braiding_hom_comp_δ_tensorHom_μ` gives the coherence
square used by the inserter and categorical pullback.
-/

public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Functor

open LaxMonoidal OplaxMonoidal

variable {A C D : Type*} [Category* A] [Category* C] [Category* D]
  [MonoidalCategory A] [MonoidalCategory C] [MonoidalCategory D]

/-- The tensor products in the two orders agree up to the braidings. -/
theorem map_braiding_hom_comp_δ_tensorHom_μ
    [BraidedCategory A] [BraidedCategory C] [BraidedCategory D]
    {F : A ⥤ D} {G : C ⥤ D} [F.Braided] [G.LaxBraided] {X Y : A} {X' Y' : C}
    (x : F.obj X ⟶ G.obj X') (y : F.obj Y ⟶ G.obj Y') :
    F.map (β_ X Y).hom ≫ tensorObjHom F G y x =
      tensorObjHom F G x y ≫ G.map (β_ X' Y').hom := by
  simp only [tensorObjHom_def, Category.assoc]
  rw [← δ_braiding_assoc, LaxBraided.braided, BraidedCategory.braiding_naturality_assoc]

end CategoryTheory.Functor
