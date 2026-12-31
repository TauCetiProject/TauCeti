/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Glue
public import TauCeti.Combinatorics.PlanarMatching.InsertArc

/-!
# Gluing half-diagrams with a last defect

Adjoining a defect at the last point of two half-diagrams and gluing the results adds a straight
strand on the right of the diagram obtained by gluing the original half-diagrams.

## Main results

* `TauCeti.TLDiagram.mk_glue_lastDefectEquiv_symm`: gluing commutes with adjoining a last defect
  and adding a straight strand.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §4.
-/

public section

namespace TauCeti

namespace TLDiagram

variable {n m k : ℕ}

private theorem matching_mk (P : PlanarMatching (n + m)) (c : ℕ) :
    (⟨P, c⟩ : TLDiagram n m).matching = P := rfl

-- Gluing with a last defect, at an old bottom point.
private theorem glue_lastDefect_bottom (B : HalfDiagram n k) (T : HalfDiagram m k) (c : ℕ)
    (x : Fin ((n + 1) + (m + 1))) (hxn : (x : ℕ) < n) :
    (((HalfDiagram.lastDefectEquiv n k).symm B).val.glue
        ((HalfDiagram.lastDefectEquiv m k).symm T).val).val.val x =
      ((⟨B.glue T, c⟩ : TLDiagram n m).tensor (id 1)).matching.val.val x := by
  let B' := ((HalfDiagram.lastDefectEquiv n k).symm B).val
  let T' := ((HalfDiagram.lastDefectEquiv m k).symm T).val
  let F : TLDiagram n m := ⟨B.glue T, c⟩
  apply Fin.ext
  let i : Fin n := ⟨x, hxn⟩
  have hx' : x = i.castSucc.castAdd (m + 1) := Fin.ext rfl
  have hl := B'.glue_apply_bottom T' i.castSucc
  have hr := B.glue_apply_bottom T i
  have ht := coe_tensor_id_one_matching_val_apply F (i.castAdd m) x (by
    simp [i, hxn])
  rw [show F.matching = B.glue T from matching_mk _ _] at ht
  rw [ht, hx', hl]
  rw [hr]
  have hfix := HalfDiagram.lastDefectEquiv_symm_val_apply_castSucc_eq_iff B i
  by_cases hi : B.val i = i
  · rw [dite_eq_left (hfix.mpr hi), dite_eq_left hi]
    dsimp only
    rw [HalfDiagram.defectOrderIso_lastDefectEquiv_symm B T ⟨i, hi⟩]
    have := (B.defectOrderIso T ⟨i, hi⟩).val.isLt
    simp only [Fin.val_castSucc]
    split_ifs <;> omega
  · rw [dite_eq_right (fun h => hi (hfix.mp h)), dite_eq_right hi]
    dsimp [B']
    rw [HalfDiagram.lastDefectEquiv_symm_apply_castSucc]
    have := (B.val i).isLt
    simp only [Fin.val_castSucc]
    rw [ite_eq_left (B.val i).isLt]

-- Gluing with a last defect, at the new bottom point.
private theorem glue_lastDefect_bottom_last (B : HalfDiagram n k) (T : HalfDiagram m k) (c : ℕ)
    (x : Fin ((n + 1) + (m + 1))) (hxn : (x : ℕ) = n) :
    (((HalfDiagram.lastDefectEquiv n k).symm B).val.glue
        ((HalfDiagram.lastDefectEquiv m k).symm T).val).val.val x =
      ((⟨B.glue T, c⟩ : TLDiagram n m).tensor (id 1)).matching.val.val x := by
  let B' := ((HalfDiagram.lastDefectEquiv n k).symm B).val
  let T' := ((HalfDiagram.lastDefectEquiv m k).symm T).val
  let F : TLDiagram n m := ⟨B.glue T, c⟩
  apply Fin.ext
  have hx' : x = (Fin.last n).castAdd (m + 1) := by
    apply Fin.ext
    simp only [Fin.val_castAdd, Fin.val_last]
    omega
  have hl := B'.glue_apply_bottom T' (Fin.last n)
  have hlast : B'.val (Fin.last n) = Fin.last n :=
    HalfDiagram.lastDefectEquiv_symm_apply_last B
  rw [hx', hl, dite_eq_left hlast]
  have hr := coe_tensor_id_one_matching_val_apply_last F
  have he : (Fin.last n).castAdd (m + 1) =
      (⟨n, by omega⟩ : Fin ((n + 1) + (m + 1))) := Fin.ext rfl
  rw [he, hr]
  dsimp only
  rw [HalfDiagram.defectOrderIso_last B T]
  simp only [Fin.val_last]
  omega

-- Gluing with a last defect, at the new top point.
private theorem glue_lastDefect_top_last (B : HalfDiagram n k) (T : HalfDiagram m k) (c : ℕ)
    (x : Fin ((n + 1) + (m + 1))) (hxn : (x : ℕ) = n + 1) :
    (((HalfDiagram.lastDefectEquiv n k).symm B).val.glue
        ((HalfDiagram.lastDefectEquiv m k).symm T).val).val.val x =
      ((⟨B.glue T, c⟩ : TLDiagram n m).tensor (id 1)).matching.val.val x := by
  let B' := ((HalfDiagram.lastDefectEquiv n k).symm B).val
  let T' := ((HalfDiagram.lastDefectEquiv m k).symm T).val
  let F : TLDiagram n m := ⟨B.glue T, c⟩
  apply Fin.ext
  have hl := B'.glue_apply_top T' (Fin.last m)
  have hlast : T'.val (Fin.last m) = Fin.last m :=
    HalfDiagram.lastDefectEquiv_symm_apply_last T
  have he : x = (⟨(n + 1) + (m + 1) - 1 - Fin.last m, by omega⟩ :
      Fin ((n + 1) + (m + 1))) := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  rw [he, hl, dite_eq_left hlast, HalfDiagram.defectOrderIso_symm]
  rw [HalfDiagram.defectOrderIso_last T B]
  have hr := coe_tensor_id_one_matching_val_apply_last_top F
  have he' : (⟨(n + 1) + (m + 1) - 1 - Fin.last m, by omega⟩ :
      Fin ((n + 1) + (m + 1))) = ⟨n + 1, by omega⟩ := by
    apply Fin.ext
    simp only [Fin.val_last]
    omega
  rw [he', hr]
  rfl

-- Gluing with a last defect, at an old top point.
private theorem glue_lastDefect_top (B : HalfDiagram n k) (T : HalfDiagram m k) (c : ℕ)
    (x : Fin ((n + 1) + (m + 1))) (hxn : n + 2 ≤ (x : ℕ)) :
    (((HalfDiagram.lastDefectEquiv n k).symm B).val.glue
        ((HalfDiagram.lastDefectEquiv m k).symm T).val).val.val x =
      ((⟨B.glue T, c⟩ : TLDiagram n m).tensor (id 1)).matching.val.val x := by
  let B' := ((HalfDiagram.lastDefectEquiv n k).symm B).val
  let T' := ((HalfDiagram.lastDefectEquiv m k).symm T).val
  let F : TLDiagram n m := ⟨B.glue T, c⟩
  let j : Fin m := ⟨(n + 1) + (m + 1) - 1 - x, by
      have := x.isLt
      omega⟩
  let y : Fin (n + m) := ⟨n + m - 1 - j, by omega⟩
  have hj := j.isLt
  have := x.isLt
  have hy : n ≤ (y : ℕ) := by dsimp [y]; omega
  have hxy : (x : ℕ) = if (y : ℕ) < n then (y : ℕ) else (y : ℕ) + 2 := by
    rw [ite_eq_right (by omega)]
    dsimp [y, j]
    omega
  apply Fin.ext
  have hl := B'.glue_apply_top T' j.castSucc
  have hr := B.glue_apply_top T j
  have he : x = (⟨(n + 1) + (m + 1) - 1 - j.castSucc, by omega⟩ :
      Fin ((n + 1) + (m + 1))) := by
    apply Fin.ext
    simp only [Fin.val_castSucc]
    dsimp [j]
    omega
  have ht := coe_tensor_id_one_matching_val_apply F y x hxy
  rw [show F.matching = B.glue T from matching_mk _ _] at ht
  rw [ht, he, hl]
  have hry : (B.glue T).val.val y =
      if h : T.val j = j then (T.defectOrderIso B ⟨j, h⟩).val.castAdd m
      else ⟨n + m - 1 - T.val j, by have := (T.val j).isLt; omega⟩ := by
    dsimp only [y]
    rw [hr, HalfDiagram.defectOrderIso_symm]
  rw [hry, HalfDiagram.defectOrderIso_symm]
  have hfix := HalfDiagram.lastDefectEquiv_symm_val_apply_castSucc_eq_iff T j
  by_cases h : T.val j = j
  · rw [dite_eq_left (hfix.mpr h), dite_eq_left h]
    rw [HalfDiagram.defectOrderIso_lastDefectEquiv_symm T B ⟨j, h⟩]
    have := (T.defectOrderIso B ⟨j, h⟩).val.isLt
    simp only [Fin.val_castAdd, Fin.val_castSucc]
    rw [ite_eq_left (T.defectOrderIso B ⟨j, h⟩).val.isLt]
  · rw [dite_eq_right (fun hh => h (hfix.mp hh)), dite_eq_right h]
    dsimp only
    have hT : T'.val j.castSucc = (T.val j).castSucc :=
      HalfDiagram.lastDefectEquiv_symm_apply_castSucc T j
    rw [hT]
    have := (T.val j).isLt
    simp only [Fin.val_castSucc]
    split_ifs <;> omega

/-- **Gluing commutes with adjoining a last defect.** Adjoining a defect after the last point of
the bottom half-diagram `B` and of the top half-diagram `T`, both with `k` defects, and gluing
the results gives the diagram glued from `B` and `T` with one straight strand added on its right.
The number `c` of closed circles is unchanged. -/
theorem mk_glue_lastDefectEquiv_symm (B : HalfDiagram n k) (T : HalfDiagram m k) (c : ℕ) :
    (⟨((HalfDiagram.lastDefectEquiv n k).symm B).val.glue
        ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩ : TLDiagram (n + 1) (m + 1)) =
      (⟨B.glue T, c⟩ : TLDiagram n m).tensor (id 1) := by
  ext : 1
  · apply PlanarMatching.ext
    intro x
    -- The four cases are the old and new points of the bottom and top boundaries.
    by_cases h₁ : (x : ℕ) < n
    · exact glue_lastDefect_bottom B T c x h₁
    · by_cases h₂ : (x : ℕ) = n
      · exact glue_lastDefect_bottom_last B T c x h₂
      · by_cases h₃ : (x : ℕ) = n + 1
        · exact glue_lastDefect_top_last B T c x h₃
        · exact glue_lastDefect_top B T c x (by omega)
  · simp only [circles_tensor, circles_id, add_zero]

end TLDiagram

end TauCeti
