/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily
public import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal natural transformations on a split simple family

Let `S : ι → C` be a split simple family in a linear monoidal category
(`TauCeti.IsSplitSimpleFamily`), and let `F` and `G` be lax monoidal functors on `C`. A natural
transformation `F ⟶ G` that is an epimorphism at the tensor unit, for example an isomorphism, is
monoidal as soon as it is compatible with the tensorators at the members of the family.

## Main results

* `TauCeti.IsSplitSimpleFamily.isMonoidal_of_tensor`: monoidality can be checked on the members of
  the family.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe v₁ v₂ u₁ u₂

namespace TauCeti.IsSplitSimpleFamily

variable {R : Type*} [CommSemiring R]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear R C] [HasFiniteBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D]
variable {ι : Type*} {S : ι → C} {F G : C ⥤ D}

open Functor.LaxMonoidal in
/-- A natural transformation `α` between lax monoidal functors, with `α` an epimorphism at the
tensor unit, is monoidal if it is compatible with the tensorators at the members of a split simple
family. -/
theorem isMonoidal_of_tensor (hS : IsSplitSimpleFamily R S) [MonoidalCategory C]
    [MonoidalCategory D] [MonoidalPreadditive D] [F.LaxMonoidal] [G.LaxMonoidal] [F.Additive]
    (α : F ⟶ G) [Epi (α.app (𝟙_ C))]
    (h : ∀ i j, μ F (S i) (S j) ≫ α.app (S i ⊗ S j) =
      (α.app (S i) ⊗ₘ α.app (S j)) ≫ μ G (S i) (S j)) :
    NatTrans.IsMonoidal α := by
  refine .of_tensor α fun X Y ↦ ?_
  obtain ⟨K, _, f, p, q, hpq⟩ := hS.exists_sum_comp_eq_id X
  obtain ⟨L, _, g, r, s, hrs⟩ := hS.exists_sum_comp_eq_id Y
  have hid : 𝟙 (F.obj X ⊗ F.obj Y) = ∑ k, ∑ l,
      (F.map (p k) ⊗ₘ F.map (r l)) ≫ (F.map (q k) ⊗ₘ F.map (s l)) := by
    rw [← id_tensorHom_id, ← F.map_id, ← F.map_id, ← hpq, ← hrs, F.map_sum, F.map_sum, sum_tensor]
    simp only [tensor_sum, F.map_comp, tensorHom_comp_tensorHom]
  rw [← Category.id_comp (μ F X Y ≫ _), ← Category.id_comp ((α.app X ⊗ₘ α.app Y) ≫ _), hid]
  simp only [Preadditive.sum_comp, Category.assoc]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ congrArg (_ ≫ ·) ?_
  rw [μ_natural_assoc, α.naturality, reassoc_of% h, tensorHom_comp_tensorHom_assoc, α.naturality,
    α.naturality, ← tensorHom_comp_tensorHom_assoc, μ_natural]

end TauCeti.IsSplitSimpleFamily
