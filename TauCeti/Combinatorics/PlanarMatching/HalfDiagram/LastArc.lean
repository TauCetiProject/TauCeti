/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.LastDefect

/-!
# Gluing half-diagrams with a last arc

Joining the rightmost defect of a half-diagram `B` to a new last point is dragging a corner. Glue
`B` to a top half-diagram with a last defect: the two defects are joined by the last through strand,
and dragging its top endpoint down to the bottom boundary turns it into the new arc.

## Main results

* `TauCeti.TLDiagram.mk_glue_lastArcEquiv_symm`: gluing commutes with joining the rightmost defect
  to a new last point and dragging the top-right corner down.
* `TauCeti.HalfDiagram.lastArcEquiv_symm_glue_id`: the same for a half-diagram glued to the
  identity.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §4.
-/

public section

namespace TauCeti

namespace TLDiagram

variable {n m k : ℕ}

/-- Dragging the top-right corner down keeps the partner of every label. -/
private theorem coe_dragRight_symm_matching_val_apply (x : TLDiagram n (m + 1)) (i : ℕ)
    (hi : i < n + 1 + m) :
    (((dragRight n m).symm x).matching.val.val ⟨i, hi⟩ : ℕ) =
      x.matching.val.val ⟨i, by omega⟩ := by
  rw [matching_dragRight_symm, PlanarMatching.coe_cast_val_apply_mk]

private theorem coe_bottomHalf_apply (D : TLDiagram n m) (i : Fin n) :
    (D.bottomHalf.val i : ℕ) =
      if (D.matching.val.val (i.castAdd m) : ℕ) < n then (D.matching.val.val (i.castAdd m) : ℕ)
      else i := by
  rw [bottomHalf_apply]
  split_ifs <;> rfl

private theorem coe_bottomHalf_dragRight_symm_apply (x : TLDiagram n (m + 1)) (i : Fin (n + 1)) :
    (((dragRight n m).symm x).bottomHalf.val i : ℕ) =
      if (x.matching.val.val ⟨i, by omega⟩ : ℕ) < n + 1 then
        (x.matching.val.val ⟨i, by omega⟩ : ℕ) else i := by
  have h : (((dragRight n m).symm x).matching.val.val (i.castAdd m) : ℕ) =
      x.matching.val.val ⟨i, by omega⟩ := coe_dragRight_symm_matching_val_apply x i (by omega)
  rw [coe_bottomHalf_apply, h]

/-- The last top point, whose cyclic label is `n`, is joined to the rightmost defect of the bottom
half when it is a defect of the top half. -/
private theorem coe_glue_lastDefectEquiv_symm_val_apply (B : HalfDiagram n (k + 1))
    (T : HalfDiagram m k) :
    ((B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val).val.val ⟨n, by omega⟩ : ℕ) =
      HalfDiagram.rightmostDefect B := by
  have h := HalfDiagram.lastDefectEquiv_symm_apply_last T
  let e := B.defectOrderIso ((HalfDiagram.lastDefectEquiv m k).symm T).val
  have hr : (e.symm ⟨Fin.last m, h⟩).val = HalfDiagram.rightmostDefect B :=
    HalfDiagram.eq_rightmostDefect B (e.symm ⟨Fin.last m, h⟩).property fun i hi ↦
      Subtype.coe_le_coe.2 <| (e.le_symm_apply (x := ⟨i, hi⟩)).2 <|
        Subtype.coe_le_coe.1 (Fin.le_last _)
  have key := HalfDiagram.glue_apply_top B ((HalfDiagram.lastDefectEquiv m k).symm T).val
    (Fin.last m)
  rw [dite_eq_left h] at key
  have hn : (⟨n, by omega⟩ : Fin (n + (m + 1))) = ⟨n + (m + 1) - 1 - Fin.last m, by omega⟩ :=
    Fin.ext (by simp)
  rw [hn, key, Fin.val_castAdd]
  exact congrArg Fin.val hr

/-- Only the rightmost defect of the bottom half is joined to the last top point. -/
private theorem eq_rightmostDefect_of_glue_val_apply_eq (B : HalfDiagram n (k + 1))
    (T : HalfDiagram m k) {a : Fin (n + (m + 1))}
    (ha : ((B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val).val.val a : ℕ) = n) :
    (a : ℕ) = HalfDiagram.rightmostDefect B := by
  rw [← coe_glue_lastDefectEquiv_symm_val_apply B T]
  refine congrArg Fin.val (Eq.trans ?_ (congrArg _ (Fin.ext ha)))
  exact ((B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val).val.apply_apply a).symm

/-- Dragging the last through strand down joins the rightmost defect of the bottom half to the new
last point. -/
private theorem bottomHalf_dragRight_symm_glue (B : HalfDiagram n (k + 1)) (T : HalfDiagram m k)
    (c : ℕ) :
    ((dragRight n m).symm
      ⟨B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩).bottomHalf.val =
        ((HalfDiagram.lastArcEquiv n k).symm B).val.val := by
  let G := B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val
  have hn : (G.val.val ⟨n, by omega⟩ : ℕ) = HalfDiagram.rightmostDefect B :=
    coe_glue_lastDefectEquiv_symm_val_apply B T
  have hr := (HalfDiagram.rightmostDefect B).isLt
  refine Equiv.ext fun i ↦ Fin.ext ((coe_bottomHalf_dragRight_symm_apply ⟨G, c⟩ i).trans ?_)
  dsimp only
  induction i using Fin.lastCases with
  | last =>
    have h : (G.val.val ⟨(Fin.last n : Fin (n + 1)), by omega⟩ : ℕ) =
        HalfDiagram.rightmostDefect B := hn
    rw [h, HalfDiagram.lastArcEquiv_symm_apply_last, Fin.val_castSucc]
    exact ite_eq_left (by omega)
  | cast i =>
    have hB := coe_bottomHalf_apply ⟨G, c⟩ i
    rw [HalfDiagram.bottomHalf_glue_val] at hB
    dsimp only at hB
    have h : (G.val.val ⟨(i.castSucc : Fin (n + 1)), by omega⟩ : ℕ) =
        G.val.val (i.castAdd (m + 1)) := rfl
    rw [h, HalfDiagram.lastArcEquiv_symm_apply_castSucc]
    by_cases hi : i = HalfDiagram.rightmostDefect B
    · -- The rightmost defect is joined to the last top point: the matching is an involution.
      have hp : (G.val.val (i.castAdd (m + 1)) : ℕ) = n := by
        have h' := congrArg Fin.val (G.val.apply_apply ⟨n, by omega⟩)
        rwa [show G.val.val ⟨n, by omega⟩ = i.castAdd (m + 1) from
          Fin.ext (hn.trans (congrArg Fin.val hi).symm)] at h'
      rw [hp, ite_eq_left hi, ite_eq_left (Nat.lt_add_one n), Fin.val_last]
    · have hp : (G.val.val (i.castAdd (m + 1)) : ℕ) ≠ n := fun h' ↦
        hi (Fin.ext (eq_rightmostDefect_of_glue_val_apply_eq B T h'))
      simp only [ite_eq_right hi, Fin.val_castSucc]
      rw [hB]
      split_ifs <;> omega

/-- Dragging the last through strand down removes the last defect of the top half. -/
private theorem topHalf_dragRight_symm_glue (B : HalfDiagram n (k + 1)) (T : HalfDiagram m k)
    (c : ℕ) :
    ((dragRight n m).symm
      ⟨B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩).topHalf.val = T.val := by
  have hr := (HalfDiagram.rightmostDefect B).isLt
  refine Equiv.ext fun j ↦ Fin.ext ?_
  have hj := congrArg Fin.val (topHalf_apply ((dragRight n m).symm
    ⟨B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩) j)
  have hT := congrArg Fin.val (topHalf_apply
    ⟨B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩ j.castSucc)
  have hc := coe_dragRight_symm_matching_val_apply
    ⟨B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩ (n + 1 + m - 1 - j) (by omega)
  have he : (⟨n + 1 + m - 1 - j, by omega⟩ : Fin (n + (m + 1))) =
      ⟨n + (m + 1) - 1 - j.castSucc, by omega⟩ := Fin.ext (by simp only [Fin.val_castSucc]; omega)
  have hne := eq_rightmostDefect_of_glue_val_apply_eq B T
    (a := ⟨n + (m + 1) - 1 - j.castSucc, by omega⟩)
  rw [he] at hc
  rw [apply_dite Fin.val, dite_eq_ite, hc] at hj
  rw [HalfDiagram.topHalf_glue_val, HalfDiagram.lastDefectEquiv_symm_apply_castSucc,
    apply_dite Fin.val, dite_eq_ite, Fin.val_castSucc] at hT
  rw [hj, hT]
  simp only [Fin.val_castSucc] at hne ⊢
  have := j.isLt
  split_ifs <;> omega

/-- **Gluing commutes with joining the rightmost defect to a new last point.** Joining the rightmost
defect of the bottom half-diagram `B` to a new last point and gluing the result to the top
half-diagram `T` gives the diagram glued from `B` and from `T` with a new last defect, with its
top-right corner dragged down. The number `c` of closed circles is unchanged. -/
theorem mk_glue_lastArcEquiv_symm (B : HalfDiagram n (k + 1)) (T : HalfDiagram m k) (c : ℕ) :
    (⟨((HalfDiagram.lastArcEquiv n k).symm B).val.glue T, c⟩ : TLDiagram (n + 1) m) =
      (dragRight n m).symm ⟨B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩ :=
  ext_halves
    ((HalfDiagram.bottomHalf_glue_val _ _).trans (bottomHalf_dragRight_symm_glue B T c).symm)
    ((HalfDiagram.topHalf_glue_val _ _).trans (topHalf_dragRight_symm_glue B T c).symm)
    (circles_dragRight_symm
      (⟨B.glue ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩ : TLDiagram n (m + 1))).symm

/-- A half-diagram whose rightmost defect is joined to a new last point, glued to the identity, is
the old one glued to the identity with its top-right corner dragged down. -/
theorem _root_.TauCeti.HalfDiagram.lastArcEquiv_symm_glue_id (t : HalfDiagram n (k + 1)) :
    ((HalfDiagram.lastArcEquiv n k).symm t).val.glue (HalfDiagram.id k) =
      ((dragRight n k).symm ⟨t.glue (HalfDiagram.id (k + 1)), 0⟩).matching := by
  rw [← HalfDiagram.lastDefectEquiv_symm_id, ← mk_glue_lastArcEquiv_symm]

end TLDiagram

end TauCeti
