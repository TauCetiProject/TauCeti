/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Torsion-free objects of a preadditive category

An object `X` of a preadditive category is torsion-free if multiplication by every nonzero integer
is a monomorphism of `X`. For abelian groups this is the usual notion, and a sheaf of abelian groups
is torsion-free exactly when its groups of sections are. Torsion-free objects are closed under
subobjects, and additive functors which preserve monomorphisms preserve them.

## Main declarations

* `CategoryTheory.ObjectProperty.torsionFree C`: the torsion-free objects of `C`.
* `CategoryTheory.ObjectProperty.torsionFree.map`: additive functors which preserve monomorphisms
  preserve torsion-free objects.
-/

public section

open CategoryTheory

namespace CategoryTheory.ObjectProperty

variable (C : Type*) [Category* C] [Preadditive C]

/-- An object of a preadditive category is torsion-free if multiplication by every nonzero integer
is a monomorphism. -/
def torsionFree : ObjectProperty C := fun X ↦ ∀ m : ℤ, m ≠ 0 → Mono (m • 𝟙 X)

variable {C}

/-- The definition of torsion-free objects. -/
lemma torsionFree_iff (X : C) : torsionFree C X ↔ ∀ m : ℤ, m ≠ 0 → Mono (m • 𝟙 X) :=
  Iff.rfl

/-- Subobjects of torsion-free objects are torsion-free. -/
instance isClosedUnderSubobjects_torsionFree : (torsionFree C).IsClosedUnderSubobjects where
  prop_of_mono {X Y} f _ hY m hm := by
    have := hY m hm
    have h : (m • 𝟙 X) ≫ f = f ≫ (m • 𝟙 Y) := by
      rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, Category.id_comp, Category.comp_id]
    exact mono_of_mono_fac h

/-- An additive functor which preserves monomorphisms preserves torsion-free objects. -/
lemma torsionFree.map {D : Type*} [Category* D] [Preadditive D] {X : C} (hX : torsionFree C X)
    (F : C ⥤ D) [F.Additive] [F.PreservesMonomorphisms] : torsionFree D (F.obj X) := fun m hm ↦ by
  have := hX m hm
  have h : m • 𝟙 (F.obj X) = F.map (m • 𝟙 X) := by rw [F.map_zsmul, F.map_id]
  rw [h]
  infer_instance

end CategoryTheory.ObjectProperty
