/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import TauCeti.Algebra.Homology.Ext.Basic

/-!
# Extension classes in shifted corners of a biproduct

For a biproduct of a family `H` and an endofunctor `F`, a class from `H i` to
`F.obj (H j)` defines a class from the whole biproduct to its image under `F`.
Restricting to the original source and projecting to the original target recovers that class.
When `F` is exact, these insertions respect shifted Yoneda composition at a common middle index.
-/

public noncomputable section

namespace TauCeti.ExtCorner

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]
  {I : Type*} (H : I → C) [HasBiproduct H] (F : C ⥤ C)

/-- Insert an extension into the biproduct by projecting to its source and including its
shifted target. The first index is its source. -/
def insert {i j : I} {n : ℕ} (x : Ext.{w} (H i) (F.obj (H j)) n) :
    Ext.{w} (⨁ H) (F.obj (⨁ H)) n :=
  (Ext.mk₀ (biproduct.π H i)).comp
    (x.comp (Ext.mk₀ (F.map (biproduct.ι H j))) (add_zero _)) (zero_add _)

/-- Read the specified source and target from a whole-sum extension. -/
def entry (i j : I) {n : ℕ} (x : Ext.{w} (⨁ H) (F.obj (⨁ H)) n) :
    Ext.{w} (H i) (F.obj (H j)) n :=
  (Ext.mk₀ (biproduct.ι H i)).comp
    (x.comp (Ext.mk₀ (F.map (biproduct.π H j))) (add_zero _)) (zero_add _)

/-- Extracting an inserted corner recovers its original extension class. -/
@[simp]
theorem entry_insert {i j : I} {n : ℕ} (x : Ext.{w} (H i) (F.obj (H j)) n) :
    entry H F i j (insert H F x) = x := by
  simp only [entry, insert, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    biproduct.ι_π_self, Ext.mk₀_id_comp, Ext.mk₀_comp_mk₀, ← F.map_comp, F.map_id,
    Ext.comp_mk₀_id]

/-- Extracting an inserted corner at a different source index gives zero. -/
@[simp]
theorem entry_insert_of_ne_left {i i' j j' : I} {n : ℕ} (x : Ext.{w} (H i) (F.obj (H j)) n)
    (h : i' ≠ i) : entry H F i' j' (insert H F x) = 0 := by
  simp only [entry, insert, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc,
    biproduct.ι_π_ne H h, Ext.mk₀_zero, Ext.zero_comp]

/-- Extracting an inserted corner at a different target index gives zero if `F` preserves zero
morphisms. -/
@[simp]
theorem entry_insert_of_ne_right [F.PreservesZeroMorphisms] {i i' j j' : I} {n : ℕ}
    (x : Ext.{w} (H i) (F.obj (H j)) n) (h : j ≠ j') :
    entry H F i' j' (insert H F x) = 0 := by
  simp only [entry, insert, Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, ← F.map_comp,
    biproduct.ι_π_ne H h, F.map_zero, Ext.mk₀_zero, Ext.comp_zero]

/-- Corner insertion preserves addition. -/
@[simp]
theorem insert_add {i j : I} {n : ℕ} (x y : Ext.{w} (H i) (F.obj (H j)) n) :
    insert H F (x + y) = insert H F x + insert H F y := by
  simp only [insert, Ext.add_comp, Ext.comp_add]

/-- Corner insertion preserves negation. -/
@[simp]
theorem insert_neg {i j : I} {n : ℕ} (x : Ext.{w} (H i) (F.obj (H j)) n) :
    insert H F (-x) = -insert H F x := by
  simp only [insert, Ext.neg_comp, Ext.comp_neg]

/-- Corner insertion reflects vanishing for every shift and degree. -/
@[simp]
theorem insert_eq_zero_iff {i j : I} {n : ℕ} (x : Ext.{w} (H i) (F.obj (H j)) n) :
    insert H F x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    rw [← entry_insert H F x, hx]
    simp [entry]
  · rintro rfl
    simp [insert]

/-- The shifted product of inserted classes with a common middle summand is the insertion of
their shifted product. The second class is mapped by `F` before composition. -/
theorem insert_comp_mapExactFunctor (G : C ⥤ C) [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] {i j l : I} {p q : ℕ}
    (x : Ext.{w} (H i) (F.obj (H j)) p) (y : Ext.{w} (H j) (G.obj (H l)) q) :
    letI : F.Additive := Functor.additive_of_preserves_binary_products F
    (insert H F x).comp ((insert H G y).mapExactFunctor F) rfl =
      insert H (G ⋙ F) (x.comp (y.mapExactFunctor F) rfl) := by
  simp only [insert, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀, Functor.comp_map,
    Ext.comp_assoc_of_first_deg_zero, Ext.comp_assoc_of_second_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀_assoc, ← F.map_comp,
    biproduct.ι_π_self, F.map_id, Ext.mk₀_id_comp]

end TauCeti.ExtCorner
