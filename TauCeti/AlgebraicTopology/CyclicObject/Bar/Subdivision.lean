/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.CyclicObject.Bar.Diagonal
public import TauCeti.AlgebraicTopology.CyclicObject.Subdivision.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers
public import Mathlib.Logic.Equiv.Fin.Rotate
import TauCeti.Logic.Equiv.Fin.Rotate
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Types.Equalizers

/-!
# Fixed points of the subdivided cyclic bar construction

In degree `n` the generator of the deck action on the `r`-fold subdivision of a monoid's cyclic
bar construction reads each entry one block of length `n + 1` ahead, wrapping around at the end.
Consequently the fixed tuples are the repetitions of a single block. This gives the fixed points
of the entire diagram on the opposite of the `r`-cyclic category, by the equalizer property of
`TauCeti.cyclicBar.diagonal`.

This is the set-valued block calculation underlying the subdivision in Nikolaus and Scholze,
*On topological cyclic homology*, §III.2 and Appendix B. The fixed points here are ordinary
fixed points of sets.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace TauCeti.cyclicBar

open ParacyclicCategory

variable (r : ℕ) [NeZero r] {M : Type*} [Monoid M] (a : ParacyclicCategory)

/-- The rotation of a cyclic bar tuple is the bar map of translation by one period. -/
lemma rotation_app_toCover_obj (y : Fin (((subdivision r).obj a).len + 1) → M) :
    (ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y =
      barMap ((subdivision r).map (τZPow a.len (-((a.len : ℤ) + 1)))) y := by
  rw [ConnesCyclicObject.rotation_app, CyclicCover.deck_app]
  -- The quotient functor computes subdivision and the cyclic bar on representatives.
  rfl

/-- On periodically extended tuples the deck generator acts by a single block shift. -/
lemma periodicExtension_rotation (y : Fin (((subdivision r).obj a).len + 1) → M) (i : ℤ) :
    periodicExtension (d := ((subdivision r).obj a).len + 1)
      ((ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y) i =
      periodicExtension y (i + ((a.len + 1 : ℕ) : ℤ)) := by
  rw [rotation_app_toCover_obj, periodicExtension_barMap,
    subdivision_map_apply, subdivision_map_apply, τZPow_apply, τZPow_apply,
    sub_neg_eq_add, sub_neg_eq_add, add_right_comm,
    sub_add_cancel, Int.range_succ_singleton, List.map_singleton, List.prod_singleton,
    Nat.cast_succ]

/-- Reading entry `j` after one rotation amounts to reading entry `j + (n + 1)` cyclically. -/
lemma rotation_apply (y : Fin (((subdivision r).obj a).len + 1) → M)
    (j : Fin (((subdivision r).obj a).len + 1)) :
    (ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y j =
      periodicExtension y ((j : ℕ) + ((a.len + 1 : ℕ) : ℤ)) :=
  (periodicExtension_natCast (M := M)
    ((ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y) j).symm.trans
      (periodicExtension_rotation r a y (j : ℕ))

/-- In block coordinates the rotation increments the block number modulo `r` and
preserves the position inside that block. -/
lemma rotation_apply_block (y : Fin (((subdivision r).obj a).len + 1) → M)
    (b : Fin r) (i : Fin (a.len + 1)) :
    (ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y
        (Fin.cast (subdivision_obj_len_succ r a).symm (finProdFinEquiv (b, i))) =
      y (Fin.cast (subdivision_obj_len_succ r a).symm (finProdFinEquiv (finRotate r b, i))) := by
  have h : Function.Periodic (periodicExtension y) ((r * (a.len + 1) : ℕ) : ℤ) := by
    rw [← subdivision_obj_len_succ]
    exact periodic_periodicExtension y
  refine (rotation_apply r a y
    (Fin.cast (subdivision_obj_len_succ r a).symm (finProdFinEquiv (b, i)))).trans ?_
  rw [← periodicExtension_natCast y]
  simp only [Fin.val_cast, finProdFinEquiv_apply_val, Fin.coe_finRotate_eq_ite]
  rw [← Nat.cast_add, add_assoc, ← mul_add_one]
  split_ifs with hb
  · rw [hb, mul_zero, add_zero, mul_comm (a.len + 1), Nat.cast_add, h]
  · rfl

/-- The fixed tuples are exactly those having the original, shorter period. -/
lemma rotation_eq_self_iff (y : Fin (((subdivision r).obj a).len + 1) → M) :
    (ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y = y ↔
      Function.Periodic (periodicExtension y) ((a.len + 1 : ℕ) : ℤ) := by
  constructor
  · intro h i
    rw [← periodicExtension_rotation r a y i, h]
  · intro h
    exact funext fun j ↦ (rotation_apply r a y j).trans
      ((h (j : ℕ)).trans (periodicExtension_natCast y j))

/-- Repeating a tuple produces a fixed point of the block rotation. -/
lemma rotation_repeatTuple (x : Fin (a.len + 1) → M) :
    (ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a))
      (repeatTuple r a x) = repeatTuple r a x := by
  rw [rotation_eq_self_iff, periodicExtension_repeatTuple]
  exact periodic_periodicExtension x

variable (M) in
/-- The diagonal identifies the original tuples with the fixed tuples of the subdivision.
The inverse reads the first block. -/
@[expose]
def fixedPointsEquiv : (Fin (a.len + 1) → M) ≃
    {y : Fin (((subdivision r).obj a).len + 1) → M //
      (ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y = y} where
  toFun x := ⟨repeatTuple r a x, rotation_repeatTuple r a x⟩
  invFun y j := periodicExtension y.val (j : ℕ)
  left_inv x := funext fun j ↦ by
    -- Evaluate the first block of the repeated tuple.
    change periodicExtension (repeatTuple r a x) (j : ℕ) = x j
    rw [periodicExtension_repeatTuple, periodicExtension_natCast]
  right_inv y := Subtype.ext <| funext fun j ↦ by
    have h := (rotation_eq_self_iff r a y.val).mp y.property
    -- Repeat the first block by extending it periodically.
    change periodicExtension (fun i : Fin (a.len + 1) ↦ periodicExtension y.val (i : ℕ))
      (j : ℕ) = y.val j
    rw [h.periodicExtension_eq, periodicExtension_natCast]

@[simp↓]
lemma fixedPointsEquiv_apply (x : Fin (a.len + 1) → M) :
    (fixedPointsEquiv r M a x).val = repeatTuple r a x := rfl

@[simp↓]
lemma fixedPointsEquiv_symm_apply
    (y : {y : Fin (((subdivision r).obj a).len + 1) → M //
      (ConnesCyclicObject.rotation r (cyclicBar M)).app (op ((toCover r).obj a)) y = y})
    (j : Fin (a.len + 1)) :
    (fixedPointsEquiv r M a).symm y j = periodicExtension y.val (j : ℕ) := rfl

variable (M)

/-- The diagonal is invariant under the generator of the deck group. -/
@[simp, reassoc]
lemma diagonal_rotation :
    diagonal r M ≫ ConnesCyclicObject.rotation r (cyclicBar M) = diagonal r M := by
  refine NatTrans.ext (funext fun b ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  exact rotation_repeatTuple r b.unop.as x

/-- The diagonal exhibits the original cyclic bar, pulled back to the cover, as the equalizer
of block rotation and the identity on the subdivided cyclic bar. -/
noncomputable def isLimitDiagonal :
    IsLimit (Fork.ofι (diagonal r M)
      ((diagonal_rotation r M).trans (Category.comp_id _).symm)) := by
  refine evaluationJointlyReflectsLimits _ fun b ↦ ?_
  refine (isLimitMapConeForkEquiv _ _).symm ?_
  refine Types.typeEqualizerOfUnique _ _ fun y hy ↦ ?_
  let e := fixedPointsEquiv r M b.unop.as
  refine ⟨e.symm ⟨y, hy⟩, ?_, fun x hx ↦ ?_⟩
  · exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  · exact e.eq_symm_apply.mpr (Subtype.ext hx)

end TauCeti.cyclicBar
