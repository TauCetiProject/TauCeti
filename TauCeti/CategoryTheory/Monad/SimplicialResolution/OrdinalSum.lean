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
    exact Functor.assoc _ _ _

/-- Objectwise splitting of a resolution into its inner and outer blocks. -/
lemma resolutionStage_add_obj (n m : ℕ) (X : C) :
    (G.resolutionStage (n + m)).obj X =
      (G.resolutionStage m).obj ((G.resolutionStage n).obj X) :=
  congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add n m)

/-- Block splitting when an additional length belongs to the inner block. -/
lemma resolutionStage_add_offset (n m k : ℕ) :
    G.resolutionStage (n + m + k) = G.resolutionStage (n + k) ⋙ G.resolutionStage m := by
  rw [Nat.add_right_comm n m k]
  exact G.resolutionStage_add (n + k) m

/-- Objectwise block splitting when an additional length belongs to the inner block. -/
lemma resolutionStage_add_offset_obj (n m k : ℕ) (X : C) :
    (G.resolutionStage (n + m + k)).obj X =
      (G.resolutionStage m).obj ((G.resolutionStage (n + k)).obj X) :=
  congrArg (fun F : C ⥤ C ↦ F.obj X) (G.resolutionStage_add_offset n m k)

/-- A face in the inner block is mapped by the outer iterate. The displayed
transports identify the source and target resolution stages with their splits. -/
lemma resolutionFace_add_inner (n m : ℕ) (i : Fin (n + 1)) :
    G.resolutionFace (n + m) ⟨m + i.val, by omega⟩ =
      eqToHom (G.resolutionStage_add_offset n m 1) ≫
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
    simpa only [Functor.id_map, Functor.id_obj, Functor.comp_obj, Nat.add_zero] using
      (Functor.hcongr_hom G.resolutionStage_zero ((G.resolutionFace n i).app X)).symm
  | succ m ih =>
    have hi : (⟨m + 1 + i.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m + i.val, by omega⟩ : Fin (n + m + 1)).succ := Fin.ext (by simp; omega)
    rw [hi]
    simp only [Nat.add_succ, resolutionFace_succ_app]
    have hm : (G.resolutionStage (m + 1)).map ((G.resolutionFace n i).app X) ≍
        G.map ((G.resolutionStage m).map ((G.resolutionFace n i).app X)) := by
      simpa only [Functor.comp_map] using
        Functor.hcongr_hom (G.resolutionStage_succ m) ((G.resolutionFace n i).app X)
    refine HEq.trans ?_ hm.symm
    -- Default transparency unfolds the endpoints `(resolutionStage (k + 1)).obj`
    -- to `G.obj ((resolutionStage k).obj _)` here and in the analogous inductions below.
    congr! (transparency := .default) (closePre := false) (closePost := false) 1
    · exact G.resolutionStage_add_offset_obj n m 1 X
    · exact G.resolutionStage_add_obj n m X
    · exact ih

/-- A degeneracy in the inner block is mapped by the outer iterate. -/
lemma resolutionDegeneracy_add_inner (n m : ℕ) (i : Fin (n + 1)) :
    G.resolutionDegeneracy (n + m) ⟨m + i.val, by omega⟩ =
      eqToHom (G.resolutionStage_add_offset n m 1) ≫
      whiskerRight (G.resolutionDegeneracy n i) (G.resolutionStage m) ≫
      eqToHom (G.resolutionStage_add_offset n m 2).symm := by
  ext X
  simp only [NatTrans.comp_app, eqToHom_app]
  apply eq_of_heq
  simp only [heq_eqToHom_comp_iff, heq_comp_eqToHom_iff, whiskerRight_app]
  induction m with
  | zero =>
    have hi : (⟨0 + i.val, by omega⟩ : Fin (n + 0 + 1)) = i := Fin.ext (by simp)
    rw [hi]
    simpa only [Functor.id_map, Functor.id_obj, Functor.comp_obj, Nat.add_zero] using
      (Functor.hcongr_hom G.resolutionStage_zero ((G.resolutionDegeneracy n i).app X)).symm
  | succ m ih =>
    have hi : (⟨m + 1 + i.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
        (⟨m + i.val, by omega⟩ : Fin (n + m + 1)).succ := Fin.ext (by simp; omega)
    rw [hi]
    simp only [Nat.add_succ, resolutionDegeneracy_succ_app]
    have hm : (G.resolutionStage (m + 1)).map ((G.resolutionDegeneracy n i).app X) ≍
        G.map ((G.resolutionStage m).map ((G.resolutionDegeneracy n i).app X)) := by
      simpa only [Functor.comp_map] using
        Functor.hcongr_hom (G.resolutionStage_succ m) ((G.resolutionDegeneracy n i).app X)
    refine HEq.trans ?_ hm.symm
    congr! (transparency := .default) (closePre := false) (closePost := false) 1
    · exact G.resolutionStage_add_offset_obj n m 1 X
    · exact G.resolutionStage_add_offset_obj n m 2 X
    · exact ih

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
    exact congr_arg_heq (fun Y ↦ G.ε.app Y) (G.resolutionStage_add_obj n 0 X)
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      have hi : (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (n + (m + 1) + 1)) = 0 := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionFace_zero_app]
      congr 1
      exact G.resolutionStage_add_obj n (m + 1) X
    | succ i =>
      have hi : (⟨i.succ.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
          (⟨i.val, by omega⟩ : Fin (n + m + 1)).succ := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionFace_succ_app]
      congr! (transparency := .default) (closePre := false) (closePost := false) 1
      · exact G.resolutionStage_add_obj n (m + 1) X
      · exact G.resolutionStage_add_obj n m X
      · exact ih i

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
    exact congr_arg_heq (fun Y ↦ G.δ.app Y) (G.resolutionStage_add_obj n 0 X)
  | succ m ih =>
    induction i using Fin.cases with
    | zero =>
      have hi : (⟨(0 : Fin (m + 2)).val, by omega⟩ : Fin (n + (m + 1) + 1)) = 0 := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionDegeneracy_zero_app]
      congr 1
      exact G.resolutionStage_add_obj n (m + 1) X
    | succ i =>
      have hi : (⟨i.succ.val, by omega⟩ : Fin (n + (m + 1) + 1)) =
          (⟨i.val, by omega⟩ : Fin (n + m + 1)).succ := rfl
      rw [hi]
      simp only [Nat.add_succ, resolutionDegeneracy_succ_app]
      congr! (transparency := .default) (closePre := false) (closePost := false) 1
      · exact G.resolutionStage_add_obj n (m + 1) X
      · exact G.resolutionStage_add_obj n (m + 2) X
      · exact ih i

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
    exact (heq_of_eq (Category.id_comp ((G.resolutionCounit n).app X))).symm
  | succ m ih =>
    simp only [Nat.add_succ, resolutionCounit_succ_app]
    have h := G.resolutionStage_add_obj n m X
    exact (heq_comp (congrArg G.obj h) h rfl
      (congr_arg_heq (fun Y ↦ G.ε.app Y) h) ih).trans
      (heq_of_eq (Category.assoc _ _ _)).symm

end CategoryTheory.Comonad
