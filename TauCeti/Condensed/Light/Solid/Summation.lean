/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import TauCeti.Condensed.Light.Solid.Basic
public import TauCeti.Topology.Category.LightProfinite.Cartesian

import TauCeti.Condensed.Light.Basic

/-!
# Summation of null sequences in light solid modules

A light solid module `M` sums null sequences: for every family `b` of null sequences in `M`,
parametrized by a light profinite set `X` (a section on `ℕ∪{∞} × X` vanishing on `{∞} × X`), the
difference equation `x n - x (n + 1) = b n` has a unique solution `x` among families of null
sequences (`TauCeti.isLightSolid_iff_existsUnique`). This file names that solution, the tail sums
`TauCeti.IsLightSolid.tailSum`, and its first term, the sum `TauCeti.IsLightSolid.sum`, a section
of `M` over `X`.

Tail sums and sums are linear and commute with restriction of the parameter. Two tools compute
them:

* explicit tail sums (`TauCeti.IsLightSolid.tailSum_map_eq`, `TauCeti.IsLightSolid.sum_map_eq`):
  let `δ` and `κ` be reindexings of a null family `y` that send `∞` to `∞`. Suppose that at each
  index either `κ` agrees with `δ`, and `κ` is at infinity at the next index, or `κ` agrees with
  itself at the next index, and `δ` is at infinity at this one. Then restriction along `κ` gives the
  tail sums of the restriction along `δ`;
* interchange of summation (`TauCeti.IsLightSolid.sum_sum_sub_map_natShift`): for a double family
  `Z` of null sequences, summing `Z` at the first value of its second index agrees with summing
  its differences in the second index first over the first index and then over the second.

The null-sequence criterion for solidity is that of Rodríguez Camargo, *Notes on Solid Geometry*,
Definition 3.2.1 ([arXiv:2603.03012v1](https://arxiv.org/abs/2603.03012v1)).
-/

public section

universe u

open CategoryTheory Category Limits MonoidalCategory CartesianMonoidalCategory LightCondensed
  Opposite LightProfinite

namespace TauCeti

namespace IsLightSolid

variable {R : Type u} [CommRing R] {M : LightCondMod R} (hM : IsLightSolid M)
  {X : LightProfinite.{u}}

open Classical in
/-- The tail sums of a family `b` of null sequences in a light solid module, parametrized by a
light profinite set `X`: the unique family `x` of null sequences with `x n - x (n + 1) = b n`.
It is defined to be `0` when `b` is not a family of null sequences. -/
noncomputable def tailSum (b : M.obj.obj (op (liftedSequence ⊗ X))) :
    M.obj.obj (op (liftedSequence ⊗ X)) :=
  if hb : M.obj.map (inftyPoint ▷ X).op b = 0 then
    ((isLightSolid_iff_existsUnique M).mp hM X b hb).exists.choose
  else 0

/-- Tail sums are families of null sequences. -/
lemma map_inftyPoint_tailSum (b : M.obj.obj (op (liftedSequence ⊗ X))) :
    M.obj.map (inftyPoint ▷ X).op (hM.tailSum b) = 0 := by
  rw [tailSum]
  split_ifs with hb
  · exact ((isLightSolid_iff_existsUnique M).mp hM X b hb).exists.choose_spec.1
  · exact map_zero _

/-- The difference of consecutive tail sums of a family of null sequences recovers the family. -/
lemma tailSum_sub_map_natShift {b : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) :
    hM.tailSum b - M.obj.map (natShift ▷ X).op (hM.tailSum b) = b := by
  rw [tailSum, dite_eq_left_of_eq_true (eq_true hb)]
  exact ((isLightSolid_iff_existsUnique M).mp hM X b hb).exists.choose_spec.2

/-- Tail sums are characterized by their differences. -/
lemma tailSum_eq {b x : M.obj.obj (op (liftedSequence ⊗ X))}
    (hx : M.obj.map (inftyPoint ▷ X).op x = 0)
    (h : x - M.obj.map (natShift ▷ X).op x = b) : hM.tailSum b = x := by
  have hb : M.obj.map (inftyPoint ▷ X).op b = 0 := by
    rw [← h, map_sub, map_inftyPoint_map_natShift, hx, sub_zero]
  exact hM.eq_of_sub_map_natShift_eq (hM.map_inftyPoint_tailSum b) hx
    (by rw [hM.tailSum_sub_map_natShift hb, h])

@[simp]
lemma tailSum_zero : hM.tailSum (0 : M.obj.obj (op (liftedSequence ⊗ X))) = 0 :=
  hM.tailSum_eq (map_zero _) (by rw [map_zero, sub_zero])

lemma tailSum_add {b c : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) (hc : M.obj.map (inftyPoint ▷ X).op c = 0) :
    hM.tailSum (b + c) = hM.tailSum b + hM.tailSum c := by
  refine hM.tailSum_eq (by rw [map_add, map_inftyPoint_tailSum, map_inftyPoint_tailSum,
    add_zero]) ?_
  rw [map_add, add_sub_add_comm, hM.tailSum_sub_map_natShift hb,
    hM.tailSum_sub_map_natShift hc]

lemma tailSum_sub {b c : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) (hc : M.obj.map (inftyPoint ▷ X).op c = 0) :
    hM.tailSum (b - c) = hM.tailSum b - hM.tailSum c := by
  refine hM.tailSum_eq (by rw [map_sub, map_inftyPoint_tailSum, map_inftyPoint_tailSum,
    sub_zero]) ?_
  rw [map_sub, sub_sub_sub_comm, hM.tailSum_sub_map_natShift hb,
    hM.tailSum_sub_map_natShift hc]

lemma tailSum_neg {b : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) : hM.tailSum (-b) = -hM.tailSum b := by
  refine hM.tailSum_eq (by rw [map_neg, map_inftyPoint_tailSum, neg_zero]) ?_
  rw [map_neg, neg_sub_neg, ← neg_sub, hM.tailSum_sub_map_natShift hb]

lemma tailSum_smul (r : R) {b : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) : hM.tailSum (r • b) = r • hM.tailSum b := by
  refine hM.tailSum_eq (by rw [map_smul, map_inftyPoint_tailSum, smul_zero]) ?_
  rw [map_smul, ← smul_sub, hM.tailSum_sub_map_natShift hb]

/-- Tail sums commute with restriction of the parameter. -/
lemma tailSum_map_whiskerLeft {X' : LightProfinite.{u}} (g : X' ⟶ X)
    {b : M.obj.obj (op (liftedSequence ⊗ X))} (hb : M.obj.map (inftyPoint ▷ X).op b = 0) :
    hM.tailSum (M.obj.map (liftedSequence ◁ g).op b) =
      M.obj.map (liftedSequence ◁ g).op (hM.tailSum b) := by
  have hinf : (inftyPoint ▷ X') ≫ (liftedSequence ◁ g) = (_ ◁ g) ≫ (inftyPoint ▷ X) :=
    (whisker_exchange _ _).symm
  have hshift : (natShift ▷ X') ≫ (liftedSequence ◁ g) = (liftedSequence ◁ g) ≫ (natShift ▷ X) :=
    (whisker_exchange _ _).symm
  refine hM.tailSum_eq ?_ ?_
  · rw [LightCondMod.map_map, hinf, ← LightCondMod.map_map, map_inftyPoint_tailSum, map_zero]
  · rw [LightCondMod.map_map, hshift, ← LightCondMod.map_map, ← map_sub,
      hM.tailSum_sub_map_natShift hb]

/-- The sum of a family `b` of null sequences in a light solid module, parametrized by a light
profinite set `X`: the first of its tail sums. -/
noncomputable def sum (b : M.obj.obj (op (liftedSequence ⊗ X))) : M.obj.obj (op X) :=
  M.obj.map (sequenceHead X).op (hM.tailSum b)

lemma sum_def (b : M.obj.obj (op (liftedSequence ⊗ X))) :
    hM.sum b = M.obj.map (sequenceHead X).op (hM.tailSum b) := (rfl)

/-- The sum of a family of null sequences is the first term of any family of null sequences
whose differences are the given family. -/
lemma sum_eq {b x : M.obj.obj (op (liftedSequence ⊗ X))}
    (hx : M.obj.map (inftyPoint ▷ X).op x = 0)
    (h : x - M.obj.map (natShift ▷ X).op x = b) :
    hM.sum b = M.obj.map (sequenceHead X).op x := by
  rw [sum_def, hM.tailSum_eq hx h]

@[simp]
lemma sum_zero : hM.sum (0 : M.obj.obj (op (liftedSequence ⊗ X))) = 0 := by
  rw [sum_def, tailSum_zero, map_zero]

lemma sum_add {b c : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) (hc : M.obj.map (inftyPoint ▷ X).op c = 0) :
    hM.sum (b + c) = hM.sum b + hM.sum c := by
  rw [sum_def, hM.tailSum_add hb hc, map_add, sum_def, sum_def]

lemma sum_sub {b c : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) (hc : M.obj.map (inftyPoint ▷ X).op c = 0) :
    hM.sum (b - c) = hM.sum b - hM.sum c := by
  rw [sum_def, hM.tailSum_sub hb hc, map_sub, sum_def, sum_def]

lemma sum_neg {b : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) : hM.sum (-b) = -hM.sum b := by
  rw [sum_def, hM.tailSum_neg hb, map_neg, sum_def]

lemma sum_smul (r : R) {b : M.obj.obj (op (liftedSequence ⊗ X))}
    (hb : M.obj.map (inftyPoint ▷ X).op b = 0) : hM.sum (r • b) = r • hM.sum b := by
  rw [sum_def, hM.tailSum_smul r hb, map_smul, sum_def]

/-- Sums commute with restriction of the parameter. -/
lemma map_sum {X' : LightProfinite.{u}} (g : X' ⟶ X)
    {b : M.obj.obj (op (liftedSequence ⊗ X))} (hb : M.obj.map (inftyPoint ▷ X).op b = 0) :
    M.obj.map g.op (hM.sum b) = hM.sum (M.obj.map (liftedSequence ◁ g).op b) := by
  rw [sum_def, sum_def, hM.tailSum_map_whiskerLeft g hb, LightCondMod.map_map,
    LightCondMod.map_map, sequenceHead_comp_whiskerLeft]

/-- The sum of a family of families of null sequences is again a family of null sequences. -/
lemma map_inftyPoint_sum {b : M.obj.obj (op (liftedSequence ⊗ (liftedSequence ⊗ X)))}
    (hb : M.obj.map (inftyPoint ▷ (liftedSequence ⊗ X)).op b = 0)
    (hb' : M.obj.map (liftedSequence ◁ (inftyPoint ▷ X)).op b = 0) :
    M.obj.map (inftyPoint ▷ X).op (hM.sum b) = 0 := by
  rw [hM.map_sum _ hb, hb', sum_zero]

/-- Explicit tail sums: let `y` be a family of null sequences, and let `δ` and `κ` be reindexings
that are at infinity over `∞`. If `κ` agrees at each index with either `δ` or with `κ` at the next
index, the other one being at infinity, then restriction along `κ` gives the tail sums of the
restriction along `δ`. -/
lemma tailSum_map_eq {Y : LightProfinite.{u}} {y : M.obj.obj (op (liftedSequence ⊗ Y))}
    (hy : M.obj.map (inftyPoint ▷ Y).op y = 0) (δ κ : liftedSequence ⊗ X ⟶ liftedSequence ⊗ Y)
    (hδ : ∀ x, fst liftedSequence Y (δ (prodMk sequenceInfty x)) = sequenceInfty)
    (hκ : ∀ x, fst liftedSequence Y (κ (prodMk sequenceInfty x)) = sequenceInfty)
    (hstep : ∀ n x,
      (fst liftedSequence Y (δ (prodMk (sequencePoint n) x)) = sequenceInfty ∧
        κ (prodMk (sequencePoint n) x) = κ (prodMk (sequencePoint (n + 1)) x)) ∨
      (fst liftedSequence Y (κ (prodMk (sequencePoint (n + 1)) x)) = sequenceInfty ∧
        κ (prodMk (sequencePoint n) x) = δ (prodMk (sequencePoint n) x))) :
    hM.tailSum (M.obj.map δ.op y) = M.obj.map κ.op y := by
  refine hM.tailSum_eq ?_ ?_
  · rw [LightCondMod.map_map]
    refine map_eq_zero_of_fst_eq_sequenceInfty hy _ fun p ↦ ?_
    induction p using prodMk_induction with | h a x
    rw [ConcreteCategory.comp_apply, whiskerRight_prodMk, inftyPoint_apply]
    exact hκ x
  · rw [LightCondMod.map_map, map_eq_map_add_map hy δ (natShift ▷ X ≫ κ) κ fun p ↦ ?_,
      add_sub_cancel_right]
    induction p using prodMk_induction with | h i x
    induction i using liftedSequence_cases with
    | hinfty => exact Or.inl ⟨hδ x, by simp⟩
    | hpoint n => simpa using hstep n x

/-- Explicit sums: under the hypotheses of `tailSum_map_eq`, the sum of the restriction along
`δ` is the restriction along the first term of `κ`. -/
lemma sum_map_eq {Y : LightProfinite.{u}} {y : M.obj.obj (op (liftedSequence ⊗ Y))}
    (hy : M.obj.map (inftyPoint ▷ Y).op y = 0) (δ κ : liftedSequence ⊗ X ⟶ liftedSequence ⊗ Y)
    (hδ : ∀ x, fst liftedSequence Y (δ (prodMk sequenceInfty x)) = sequenceInfty)
    (hκ : ∀ x, fst liftedSequence Y (κ (prodMk sequenceInfty x)) = sequenceInfty)
    (hstep : ∀ n x,
      (fst liftedSequence Y (δ (prodMk (sequencePoint n) x)) = sequenceInfty ∧
        κ (prodMk (sequencePoint n) x) = κ (prodMk (sequencePoint (n + 1)) x)) ∨
      (fst liftedSequence Y (κ (prodMk (sequencePoint (n + 1)) x)) = sequenceInfty ∧
        κ (prodMk (sequencePoint n) x) = δ (prodMk (sequencePoint n) x))) :
    hM.sum (M.obj.map δ.op y) = M.obj.map (sequenceHead X ≫ κ).op y := by
  rw [sum_def, hM.tailSum_map_eq hy δ κ hδ hκ hstep, LightCondMod.map_map]

/-- Interchange of summation for a double family `Z` of null sequences whose second index runs
over tail sums: summing `Z` over its first index at the first value of its second index is
the same as first summing the differences of `Z` in its second index over the first index,
and then summing over the second index. -/
theorem sum_sum_sub_map_natShift
    {Z : M.obj.obj (op (liftedSequence ⊗ (liftedSequence ⊗ X)))}
    (hZ₁ : M.obj.map (inftyPoint ▷ (liftedSequence ⊗ X)).op Z = 0)
    (hZ₂ : M.obj.map (liftedSequence ◁ (inftyPoint ▷ X)).op Z = 0) :
    hM.sum (hM.sum (Z - M.obj.map (liftedSequence ◁ (natShift ▷ X)).op Z)) =
      hM.sum (M.obj.map (liftedSequence ◁ sequenceHead X).op Z) := by
  let W := hM.tailSum Z
  have hZσ : M.obj.map (inftyPoint ▷ (liftedSequence ⊗ X)).op
      (M.obj.map (liftedSequence ◁ (natShift ▷ X)).op Z) = 0 := by
    rw [LightCondMod.map_map, ← whisker_exchange, ← LightCondMod.map_map, hZ₁, map_zero]
  -- The first terms of the tail sums of `Z` in its first index are the tail sums of the inner
  -- sums in the second index.
  have hw : hM.tailSum (hM.sum (Z - M.obj.map (liftedSequence ◁ (natShift ▷ X)).op Z)) =
      M.obj.map (sequenceHead _).op W := by
    refine hM.tailSum_eq ?_ ?_
    · rw [LightCondMod.map_map, ← sequenceHead_comp_whiskerLeft, ← LightCondMod.map_map,
        ← hM.tailSum_map_whiskerLeft _ hZ₁,
        hZ₂, tailSum_zero, map_zero]
    · rw [LightCondMod.map_map, ← sequenceHead_comp_whiskerLeft, ← LightCondMod.map_map,
        ← hM.tailSum_map_whiskerLeft _ hZ₁, ← map_sub, ← hM.tailSum_sub hZ₁ hZσ, sum_def]
  have key : sequenceHead X ≫ sequenceHead (liftedSequence ⊗ X) =
      sequenceHead X ≫ (liftedSequence ◁ sequenceHead X) :=
    ConcreteCategory.hom_ext _ _ fun x ↦ by simp
  rw [sum_def, hw, sum_def, hM.tailSum_map_whiskerLeft _ hZ₁, LightCondMod.map_map,
    LightCondMod.map_map, key]

end IsLightSolid

end TauCeti
