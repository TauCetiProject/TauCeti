/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import TauCeti.AlgebraicTopology.CyclicCategory.Basic
public import TauCeti.AlgebraicTopology.CyclicCategory.Interval.Basic

/-!
# Interval hulls of paracyclic simplices

For a paracyclic ordinal of period `d`, the comma category for the opposite simplex inclusion
has as objects the nonempty monotone strings of integers of diameter at most `d`. A morphism
reindexes a string by a simplex map, so the interval hull of its target lies in that of
its source.

The functor `toWindow` takes this hull and `fromWindow` lists every integer of an interval in
increasing order. Listing all the integers and taking their hull recovers the interval.
In the other direction each string is obtained from the list by selecting entries with
repetitions. This is the counit of `windowAdjunction`, so the nerves have the same homotopy
type.

This reduces the comma categories in T. Nikolaus and P. Scholze, *On topological cyclic
homology*, Theorem B.3, to posets of short integer intervals.
-/

public section

open CategoryTheory Opposite Simplicial

namespace TauCeti.ParacyclicCategory

variable {T : ParacyclicCategoryᵒᵖ} {X Y : StructuredArrow T fromSimplex.op}

private lemma cell_map (f : X ⟶ Y) (i : Fin (Y.right.unop.len + 1)) :
    X.hom.unop (f.right.unop.toOrderHom i) = Y.hom.unop i := by
  have h : fromSimplex.map f.right.unop ≫ X.hom.unop = Y.hom.unop :=
    congrArg Quiver.Hom.unop (StructuredArrow.w f)
  rw [← fromSimplex_map_apply, ← comp_apply, h]

private def hull (X : StructuredArrow T fromSimplex.op) : Window (T.unop.len + 1) :=
  ⟨OrderDual.toDual
    ⟨⟨X.hom.unop 0, X.hom.unop X.right.unop.len⟩, X.hom.unop.monotone_coe (by omega)⟩, by
    have h := map_add_mul_len X.hom.unop 0 1
    simp only [Functor.op_obj, Opposite.unop_op, fromSimplex_obj_len] at h
    apply sub_le_iff_le_add'.2
    simpa [NonemptyInterval.length] using (X.hom.unop.monotone_coe
      (show (X.right.unop.len : ℤ) ≤ 0 + 1 * ((X.right.unop.len : ℤ) + 1) by omega)).trans_eq h⟩

private lemma hull_le (f : X ⟶ Y) : hull X ≤ hull Y := by
  refine Window.le_iff.mpr ⟨?_, ?_⟩
  · exact (X.hom.unop.monotone_coe (Int.natCast_nonneg _)).trans_eq (cell_map f 0)
  · have h := cell_map f (Fin.last Y.right.unop.len)
    exact h.ge.trans (X.hom.unop.monotone_coe (by
      have := (f.right.unop.toOrderHom (Fin.last Y.right.unop.len)).isLt
      omega))

private abbrev intervalCell (T : ParacyclicCategoryᵒᵖ) (I : Window (T.unop.len + 1)) :
    StructuredArrow T fromSimplex.op :=
  StructuredArrow.mk (Y := op ⦋(I.right - I.left).toNat⦌)
    (ofFin (I.right - I.left).toNat T.unop.len (fun i ↦ I.left + i)
      (fun _ _ h ↦ add_le_add_right (Int.ofNat_le.2 h) _)
      (by simp; have := I.left_le_right; have := I.right_le_left_add; omega)).op

private lemma intervalCell_apply (I : Window (T.unop.len + 1))
    (i : Fin ((I.right - I.left).toNat + 1)) :
    (intervalCell T I).hom.unop i = I.left + i :=
  ofFin_apply _ _ _ _ _ i

private lemma hull_intervalCell (T : ParacyclicCategoryᵒᵖ) (I : Window (T.unop.len + 1)) :
    hull (intervalCell T I) = I := by
  apply Window.ext
  · exact (intervalCell_apply (T := T) I 0).trans (by simp)
  · exact (intervalCell_apply (T := T) I (Fin.last _)).trans (by
      rw [Fin.val_last, Int.toNat_of_nonneg (sub_nonneg.2 I.left_le_right), add_sub_cancel])

private lemma value_mem {I : Window (T.unop.len + 1)} (h : I ≤ hull X)
    (i : Fin (X.right.unop.len + 1)) :
    I.left ≤ X.hom.unop i ∧ X.hom.unop i ≤ I.right := by
  obtain ⟨hl, hr⟩ := Window.le_iff.mp h
  refine ⟨hl.trans (X.hom.unop.monotone_coe (Int.natCast_nonneg _)), ?_⟩
  exact (X.hom.unop.monotone_coe (show (i : ℤ) ≤ X.right.unop.len by omega)).trans hr

private def offsets {I : Window (T.unop.len + 1)} (h : I ≤ hull X) :
    X.right.unop ⟶ ⦋(I.right - I.left).toNat⦌ :=
  SimplexCategory.mkHom
    { toFun i := ⟨(X.hom.unop i - I.left).toNat, by
        have := value_mem h i
        omega⟩
      monotone' i j hij := by
        rw [Fin.mk_le_mk]
        have := X.hom.unop.monotone_coe (Int.ofNat_le.2 (Fin.le_def.1 hij))
        omega }

private lemma offsets_apply {I : Window (T.unop.len + 1)} (h : I ≤ hull X)
    (i : Fin (X.right.unop.len + 1)) :
    I.left + ((offsets h).toOrderHom i : ℤ) = X.hom.unop i := by
  -- Project the Fin value of the order hom in SimplexCategory.mkHom (offsets).
  change I.left + (((X.hom.unop i - I.left).toNat : ℕ) : ℤ) = _
  rw [Int.toNat_of_nonneg (sub_nonneg.2 (value_mem h i).1), add_sub_cancel]

private def intervalMap {I : Window (T.unop.len + 1)} (h : I ≤ hull X) :
    intervalCell T I ⟶ X :=
  StructuredArrow.homMk (offsets h).op (by
    apply Quiver.Hom.unop_inj
    simp only [unop_comp, Functor.op_map, Quiver.Hom.unop_op]
    apply hom_ext_of_le
    intro i hi
    let j : Fin (X.right.unop.len + 1) := ⟨i, Nat.lt_add_one_of_le hi⟩
    have hj : (fromSimplex.map (offsets h) ≫ (intervalCell T I).hom.unop) j = X.hom.unop j := by
      rw [comp_apply, fromSimplex_map_apply, intervalCell_apply, offsets_apply]
    exact hj)

private lemma intervalMap_unique {I : Window (T.unop.len + 1)}
    (f g : intervalCell T I ⟶ X) : f = g := by
  apply StructuredArrow.hom_ext
  apply Quiver.Hom.unop_inj
  apply SimplexCategory.Hom.ext
  ext i
  have h := (cell_map f i).trans (cell_map g i).symm
  rw [intervalCell_apply, intervalCell_apply] at h
  exact_mod_cast add_left_cancel h

/-- Take the interval spanned by the values on one period of a paracyclic simplex. -/
def toWindow (T : ParacyclicCategoryᵒᵖ) :
    StructuredArrow T fromSimplex.op ⥤ Window (T.unop.len + 1) where
  obj := hull
  map f := homOfLE (hull_le f)

@[simp]
lemma toWindow_obj_left (X : StructuredArrow T fromSimplex.op) :
    ((toWindow T).obj X).left = X.hom.unop 0 := (rfl)

@[simp]
lemma toWindow_obj_right (X : StructuredArrow T fromSimplex.op) :
    ((toWindow T).obj X).right = X.hom.unop X.right.unop.len := (rfl)

private def intervalHomEquiv (T : ParacyclicCategoryᵒᵖ) (I : Window (T.unop.len + 1))
    (X : StructuredArrow T fromSimplex.op) :
    (intervalCell T I ⟶ X) ≃ (I ⟶ (toWindow T).obj X) where
  toFun f := homOfLE ((hull_intervalCell T I).symm.le.trans (hull_le f))
  invFun f := intervalMap (leOfHom f)
  left_inv _ := intervalMap_unique _ _
  right_inv _ := Subsingleton.elim _ _

/-- List all the integers of an interval as the vertices of a paracyclic simplex. -/
def fromWindow (T : ParacyclicCategoryᵒᵖ) :
    Window (T.unop.len + 1) ⥤ StructuredArrow T fromSimplex.op :=
  Adjunction.leftAdjointOfEquiv (G := toWindow T) (F_obj := intervalCell T)
    (intervalHomEquiv T) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)

/-- Listing the integers is left adjoint to taking the interval hull. -/
def windowAdjunction (T : ParacyclicCategoryᵒᵖ) : fromWindow T ⊣ toWindow T :=
  Adjunction.adjunctionOfEquivLeft (G := toWindow T) (F_obj := intervalCell T)
    (intervalHomEquiv T) (fun _ _ _ _ _ ↦ Subsingleton.elim _ _)

instance (I : Window (T.unop.len + 1)) (X : StructuredArrow T fromSimplex.op) :
    Subsingleton ((fromWindow T).obj I ⟶ X) :=
  ⟨fun _ _ ↦ intervalMap_unique _ _⟩

@[simp]
lemma fromWindow_obj_right_unop_len (I : Window (T.unop.len + 1)) :
    ((fromWindow T).obj I).right.unop.len = (I.right - I.left).toNat := (rfl)

@[simp]
lemma fromWindow_obj_hom_unop_apply (I : Window (T.unop.len + 1))
    (i : Fin ((I.right - I.left).toNat + 1)) :
    ((fromWindow T).obj I).hom.unop i = I.left + i :=
  intervalCell_apply I i

@[simp]
lemma fromWindow_comp_toWindow (T : ParacyclicCategoryᵒᵖ) :
    fromWindow T ⋙ toWindow T = 𝟭 _ := by
  exact CategoryTheory.Functor.ext (hull_intervalCell T) (fun _ _ _ ↦ Subsingleton.elim _ _)

end TauCeti.ParacyclicCategory
