/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monad.SimplicialResolution.Augmented

/-!
# Splitting a comonad resolution into ordinal blocks

The resolution of a comonad at a sum of two lengths is the composite of its
resolutions at those lengths. Faces and degeneracies in either block act on
that block alone: the outer block is evaluated at the inner iterate, and an
operator in the inner block is mapped by the outer iterate.

These formulas are the operator comparisons needed when ordinal sum is
realized by composition of powers of an adjunction. They include the
augmentation, so an empty block is allowed. Equality transports identify the
iterated functors. The total counit collapses the outer block before the inner
one, giving the corresponding augmentation formula.
-/

public section

namespace CategoryTheory.Comonad

open CategoryTheory.Functor

universe v u

variable {C : Type u} [Category.{v} C] (G : Comonad C)

/-- A sum of resolution lengths gives composition of the iterated functors. -/
lemma resolutionStage_add (n m : ℕ) :
    G.resolutionStage (n + m) = G.resolutionStage n ⋙ G.resolutionStage m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ, resolutionStage_succ, ih, resolutionStage_succ]
    rfl

/-- A face in the inner block is mapped by the outer iterate. The displayed
transports identify the source and target resolution stages with their splits. -/
lemma resolutionFace_add_inner (n m : ℕ) (i : Fin (n + 1)) :
    G.resolutionFace (n + m) ⟨m + i.val, by omega⟩ =
      eqToHom (by
        rw [Nat.add_right_comm n m 1]
        exact G.resolutionStage_add (n + 1) m) ≫
      whiskerRight (G.resolutionFace n i) (G.resolutionStage m) ≫
      eqToHom (G.resolutionStage_add n m).symm := by
  ext X
  simp only [NatTrans.comp_app, eqToHom_app]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, whiskerRight_app]
  induction m with
  | zero =>
    have hi : (⟨0 + i.val, by omega⟩ : Fin (n + 0 + 1)) = i := Fin.ext (by simp)
    rw [hi]
    rfl
  | succ m ih =>
    have hi : (⟨m + 1 + i.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m + i.val, by omega⟩ : Fin (n + m + 1)).succ := Fin.ext (by simp; omega)
    rw [hi]
    simp only [Nat.add_succ, resolutionFace_succ_app]
    -- The recursive stage is a composite functor, so its map is G.map of the
    -- preceding stage's map. Congruence retains the two transported endpoints.
    dsimp only [resolutionStage, Functor.comp_map]
    congr! 1
    · simpa only [Nat.succ_add, resolutionStage_succ, Functor.comp_obj] using
        congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add (n + 1) m)
    · simpa only [Nat.succ_add, resolutionStage_succ, Functor.comp_obj] using
        congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n m)

/-- A degeneracy in the inner block is mapped by the outer iterate. -/
lemma resolutionDegeneracy_add_inner (n m : ℕ) (i : Fin (n + 1)) :
    G.resolutionDegeneracy (n + m) ⟨m + i.val, by omega⟩ =
      eqToHom (by
        rw [Nat.add_right_comm n m 1]
        exact G.resolutionStage_add (n + 1) m) ≫
      whiskerRight (G.resolutionDegeneracy n i) (G.resolutionStage m) ≫
      eqToHom ((by
        rw [Nat.add_right_comm n m 2]
        exact G.resolutionStage_add (n + 2) m) :
          G.resolutionStage (n + m + 2) =
            G.resolutionStage (n + 2) ⋙ G.resolutionStage m).symm := by
  ext X
  simp only [NatTrans.comp_app, eqToHom_app]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, whiskerRight_app]
  induction m with
  | zero =>
    have hi : (⟨0 + i.val, by omega⟩ : Fin (n + 0 + 1)) = i := Fin.ext (by simp)
    rw [hi]
    rfl
  | succ m ih =>
    have hi : (⟨m + 1 + i.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m + i.val, by omega⟩ : Fin (n + m + 1)).succ := Fin.ext (by simp; omega)
    rw [hi]
    simp only [Nat.add_succ, resolutionDegeneracy_succ_app]
    -- As for faces, the recursive stage map is G.map of the preceding map.
    dsimp only [resolutionStage, Functor.comp_map]
    congr! 1
    · simpa only [Nat.succ_add, resolutionStage_succ, Functor.comp_obj] using
        congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add (n + 1) m)
    · simpa only [Nat.succ_add, resolutionStage_succ, Functor.comp_obj] using
        congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add (n + 2) m)

/-- A face in the outer block is evaluated at the inner iterate. This includes
the augmentation when the outer block has one layer. -/
lemma resolutionFace_add_outer (n m : ℕ) (i : Fin (m + 1)) :
    G.resolutionFace (n + m) ⟨i.val, by omega⟩ =
      eqToHom (G.resolutionStage_add n (m + 1)) ≫
      whiskerLeft (G.resolutionStage n) (G.resolutionFace m i) ≫
      eqToHom (G.resolutionStage_add n m).symm := by
  ext X
  simp only [NatTrans.comp_app, eqToHom_app]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, whiskerLeft_app]
  induction m with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    simp only [Nat.add_zero, Fin.val_zero, Fin.mk_zero, resolutionFace_zero_app]
    rfl
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      have hi : (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (n + (m + 1) + 1)) = 0 := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionFace_zero_app]
      congr 1
      exact congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n (m + 1))
    | succ i =>
      have hi : (⟨i.succ.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
          (⟨i.val, by omega⟩ : Fin (n + m + 1)).succ := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionFace_succ_app]
      have h := ih i
      congr 1
      · simpa only [Nat.add_succ, resolutionStage_succ, Functor.comp_obj] using
          congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n (m + 1))
      · exact congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n m)

/-- A degeneracy in the outer block is evaluated at the inner iterate. -/
lemma resolutionDegeneracy_add_outer (n m : ℕ) (i : Fin (m + 1)) :
    G.resolutionDegeneracy (n + m) ⟨i.val, by omega⟩ =
      eqToHom (G.resolutionStage_add n (m + 1)) ≫
      whiskerLeft (G.resolutionStage n) (G.resolutionDegeneracy m i) ≫
      eqToHom (G.resolutionStage_add n (m + 2)).symm := by
  ext X
  simp only [NatTrans.comp_app, eqToHom_app]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, whiskerLeft_app]
  induction m with
  | zero =>
    obtain rfl : i = 0 := Fin.eq_zero i
    simp only [Nat.add_zero, Fin.val_zero, Fin.mk_zero, resolutionDegeneracy_zero_app]
    rfl
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      have hi : (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (n + (m + 1) + 1)) = 0 := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionDegeneracy_zero_app]
      congr 1
      exact congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n (m + 1))
    | succ i =>
      have hi : (⟨i.succ.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
          (⟨i.val, by omega⟩ : Fin (n + m + 1)).succ := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionDegeneracy_succ_app]
      have h := ih i
      congr 1
      · simpa only [Nat.add_succ, resolutionStage_succ, Functor.comp_obj] using
          congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n (m + 1))
      · simpa only [Nat.add_succ, resolutionStage_succ, Functor.comp_obj] using
          congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n (m + 2))

/-- Collapsing a resolution on a sum first collapses the outer block, then
the inner block. In particular, this formula also covers empty blocks. -/
lemma resolutionCounit_add (n m : ℕ) :
    G.resolutionCounit (n + m) =
      eqToHom (G.resolutionStage_add n m) ≫
      whiskerLeft (G.resolutionStage n) (G.resolutionCounit m) ≫
      G.resolutionCounit n := by
  ext X
  simp only [NatTrans.comp_app, eqToHom_app, whiskerLeft_app]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff]
  induction m with
  | zero =>
    simp only [Nat.add_zero, resolutionCounit_zero_app]
    -- The whiskered identity has the composite functor as its dependent carrier.
    erw [Category.id_comp]
    rfl
  | succ m ih =>
    simp only [Nat.add_succ, resolutionCounit_succ_app]
    -- Reassociate across the resolution stage and whiskered-identity carriers.
    erw [Category.assoc]
    have h := congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n m)
    dsimp only [Functor.comp_obj] at h
    exact heq_comp (congrArg G.obj h) h rfl (by congr 1) ih

end CategoryTheory.Comonad
