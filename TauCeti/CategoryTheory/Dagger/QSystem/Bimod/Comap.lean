/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Dagger.QSystem.Bimod
public import TauCeti.CategoryTheory.Dagger.QSystem.Hom
public import TauCeti.CategoryTheory.Monoidal.Bimod.Comap

/-!
# Restriction of dagger Frobenius bimodules along unitary equivalences

Restricting the scalars of a dagger Frobenius bimodule along unitary isomorphisms of monoid objects
gives a dagger Frobenius bimodule, and the balanced projector over the middle monoid object does not
change. So the relative tensor product over a Q-system can be computed after a unitary
identification of the Q-system with another one.

## Main declarations

* `TauCeti.DaggerFrobeniusBimod.comap`: the Frobenius equations are preserved.
* `Bimod.balancedProjector_comap`: the balanced projector is preserved.
-/

public section

universe v u

open CategoryTheory MonoidalCategory TauCeti
open scoped MonObj

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C]
  [DaggerMonoidalCategory C] {P P' Q Q' R R' : Mon C}

/-- The restriction of a dagger Frobenius bimodule along unitary isomorphisms of monoid objects is
a dagger Frobenius bimodule. -/
instance TauCeti.DaggerFrobeniusBimod.comap (f : P'.X ⟶ P.X) [IsQSystemEquiv f]
    (g : Q'.X ⟶ Q.X) [IsQSystemEquiv g] (M : Bimod P Q) [DaggerFrobeniusBimod M] :
    DaggerFrobeniusBimod ((Bimod.comap f g).obj M) where
  actLeft_comp_dagger_actLeft := by
    have hf := (IsQSystemEquiv.isUnitary f).hom_dagger_id
    simp only [Bimod.comap_obj_X, Bimod.comap_obj_actLeft, dagger_comp, dagger_whiskerRight,
      Category.assoc]
    rw [DaggerFrobeniusBimod.actLeft_comp_dagger_actLeft_assoc, ← comp_whiskerRight_assoc,
      IsQSystemEquiv.comp_dagger_mul, whisker_exchange, tensorHom_def']
    simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
      associator_naturality_left_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← comp_whiskerRight_assoc, hf, id_whiskerRight, Category.id_comp]
  actRight_comp_dagger_actRight := by
    have hg := (IsQSystemEquiv.isUnitary g).hom_dagger_id
    simp only [Bimod.comap_obj_X, Bimod.comap_obj_actRight, dagger_comp, dagger_whiskerLeft,
      Category.assoc]
    rw [DaggerFrobeniusBimod.actRight_comp_dagger_actRight_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc, IsQSystemEquiv.comp_dagger_mul,
      ← whisker_exchange, MonoidalCategory.tensorHom_def]
    simp only [comp_whiskerRight, Category.assoc, associator_inv_naturality_middle_assoc,
      associator_inv_naturality_right_assoc, MonoidalCategory.whiskerLeft_comp]
    rw [← MonoidalCategory.whiskerLeft_comp_assoc, hg, MonoidalCategory.whiskerLeft_id,
      Category.id_comp]

/-- Restriction of scalars does not change the balanced projector, when the two restrictions over
the middle monoid object are along the same unitary isomorphism `g`. -/
@[simp]
theorem Bimod.balancedProjector_comap (f : P'.X ⟶ P.X) [IsMonHom f] (g : Q'.X ⟶ Q.X)
    [IsQSystemEquiv g] (h : R'.X ⟶ R.X) [IsMonHom h] (M : Bimod P Q) (N : Bimod Q R) :
    balancedProjector ((comap f g).obj M) ((comap g h).obj N) = balancedProjector M N := by
  have hg : η[Q.X] ≫ dagger μ[Q.X] = (η[Q'.X] ≫ dagger μ[Q'.X]) ≫ (g ⊗ₘ g) := by
    rw [← IsMonHom.one_hom g, Category.assoc, IsQSystemEquiv.comp_dagger_mul, Category.assoc]
  simp only [balancedProjector_def, comap_obj_X, comap_obj_actLeft, comap_obj_actRight]
  rw [hg, tensorHom_def']
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_middle_assoc,
    associator_naturality_left_assoc]
  rw [← whisker_exchange]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
    associator_inv_naturality_middle_assoc]
