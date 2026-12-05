/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Basic
public import TauCeti.CategoryTheory.Preadditive.ModCat.ULift.Basic

/-!
# Flatness and universe lifting of modules over a preadditive category

The universe lift of a module over a preadditive category is flat exactly when the module is
(`TauCeti.ModCat.flat_uliftFunctor_obj_iff`). The relations in the lift are the lifts of the
relations in the module, and their trivializations correspond through the value equivalence
`TauCeti.ModCat.uliftFunctorObjEquiv`.
-/

public section

universe w v u t

open CategoryTheory Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Raising the value universe of a module preserves and reflects flatness. -/
theorem flat_uliftFunctor_obj_iff (F : ModCat.{w} C) :
    (uliftFunctor.{w, v, u, t}.obj F).Flat ↔ F.Flat := by
  -- Lowering elements of the lift commutes with relation sums.
  have hsum {X : C} {ι : Type} [Fintype ι] {Y : ι → C} (β : ∀ j, X ⟶ Y j)
      (y : ∀ j, (uliftFunctor.{w, v, u, t}.obj F).obj.obj (op (Y j))) :
      (uliftFunctorObjEquiv F (op X)).symm
          (∑ j, (uliftFunctor.{w, v, u, t}.obj F).obj.map (β j).op (y j)) =
        ∑ j, F.obj.map (β j).op ((uliftFunctorObjEquiv F _).symm (y j)) := by
    simp only [map_sum, uliftFunctorObjEquiv_symm_map]
  constructor
  · intro hG
    refine ⟨fun X n Y β y h ↦ ?_⟩
    obtain ⟨m, Z, z, α, hy, hα⟩ := isTrivialRelation_def.mp
      (hG.isTrivialRelation β (fun j ↦ uliftFunctorObjEquiv F _ (y j))
        ((uliftFunctorObjEquiv F _).symm.injective (by simpa [hsum] using h)))
    refine isTrivialRelation_def.mpr
      ⟨m, Z, fun i ↦ (uliftFunctorObjEquiv F _).symm (z i), α, fun j ↦ ?_, hα⟩
    rw [← hsum, ← hy j, AddEquiv.symm_apply_apply]
  · intro hF
    refine ⟨fun X n Y β y h ↦ ?_⟩
    obtain ⟨m, Z, z, α, hy, hα⟩ := isTrivialRelation_def.mp
      (hF.isTrivialRelation β _ ((hsum β y).symm.trans (by rw [h, map_zero])))
    refine isTrivialRelation_def.mpr
      ⟨m, Z, fun i ↦ uliftFunctorObjEquiv F _ (z i), α, fun j ↦ ?_, hα⟩
    refine (uliftFunctorObjEquiv F _).symm.injective ?_
    simpa [hsum] using hy j

end TauCeti.ModCat
