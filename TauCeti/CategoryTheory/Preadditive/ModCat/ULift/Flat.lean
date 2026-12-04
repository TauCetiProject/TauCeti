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
relations in the module, and their trivializations correspond through `ULift.up` and
`ULift.down`.
-/

public section

universe w v u t

open CategoryTheory Opposite

namespace TauCeti.ModCat

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Raising the value universe of a module preserves and reflects flatness. -/
theorem flat_uliftFunctor_obj_iff (F : ModCat.{w} C) :
    (uliftFunctor.{w, v, u, t}.obj F).Flat ↔ F.Flat := by
  -- Replace the lift by its underlying functor, the pointwise universe lift.
  have hobj := uliftFunctor_obj_obj.{w, v, u, t} F
  generalize uliftFunctor.{w, v, u, t}.obj F = L at hobj ⊢
  obtain ⟨G, hadd⟩ := L
  obtain rfl : G = F.obj ⋙ AddCommGrpCat.uliftFunctor.{t, w} := hobj
  -- Lifting commutes with relation sums.
  have hsum {X : C} {ι : Type} [Fintype ι] {Y : ι → C} (β : ∀ j, X ⟶ Y j)
      (y : ∀ j, F.obj.obj (op (Y j))) :
      ∑ j, (F.obj ⋙ AddCommGrpCat.uliftFunctor.{t, w}).map (β j).op (ULift.up (y j)) =
        ULift.up (∑ j, F.obj.map (β j).op (y j)) :=
    (map_sum AddEquiv.ulift.symm _ _).symm
  constructor
  · intro hG
    refine ⟨fun X n Y β y h ↦ ?_⟩
    obtain ⟨m, Z, z, α, hy, hα⟩ := isTrivialRelation_def.mp
      (hG.isTrivialRelation β (fun j ↦ ULift.up (y j)) ((hsum β y).trans (congrArg ULift.up h)))
    refine isTrivialRelation_def.mpr ⟨m, Z, fun i ↦ (z i).down, α, fun j ↦ ?_, hα⟩
    exact congrArg ULift.down ((hy j).trans (hsum (fun i ↦ α i j) fun i ↦ (z i).down))
  · intro hF
    refine ⟨fun X n Y β y h ↦ ?_⟩
    obtain ⟨m, Z, z, α, hy, hα⟩ := isTrivialRelation_def.mp
      (hF.isTrivialRelation β _ (congrArg ULift.down ((hsum β fun j ↦ (y j).down).symm.trans h)))
    refine isTrivialRelation_def.mpr ⟨m, Z, fun i ↦ ULift.up (z i), α, fun j ↦ ?_, hα⟩
    exact (congrArg ULift.up (hy j)).trans (hsum (fun i ↦ α i j) z).symm

end TauCeti.ModCat
