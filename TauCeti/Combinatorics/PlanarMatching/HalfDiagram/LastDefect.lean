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

* `TauCeti.TLDiagram.bottomHalf_tensor_id_one_apply_last`,
  `TauCeti.TLDiagram.bottomHalf_tensor_id_one_apply_castSucc`,
  `TauCeti.TLDiagram.topHalf_tensor_id_one_apply_last`,
  `TauCeti.TLDiagram.topHalf_tensor_id_one_apply_castSucc`: adding a straight strand on the right
  adds a last defect to both halves and keeps them on the old points.
* `TauCeti.TLDiagram.through_tensor_id_one`: adding a straight strand on the right adds one
  through strand.
* `TauCeti.TLDiagram.mk_glue_lastDefectEquiv_symm`: gluing commutes with adjoining a last defect
  and adding a straight strand.
* `TauCeti.HalfDiagram.lastDefectEquiv_symm_glue_id`: the same for a half-diagram glued to the
  identity.

## References

* D. Ridout and Y. Saint-Aubin, *Standard modules, induction and the structure of the
  Temperley–Lieb algebra*, Adv. Theor. Math. Phys. 18 (2014), 957–1041, §4.
-/

public section

namespace TauCeti

namespace TLDiagram

variable {n m k : ℕ}

section

open PlanarMatching

/-- The partners in a diagram `f : n → m` with a straight strand added on its right.
A boundary point `i` before `n` keeps its label, and a point from `n` on moves up by two. -/
private theorem coe_tensor_id_one_matching_val_apply (f : TLDiagram n m) (i : Fin (n + m))
    (x : Fin ((n + 1) + (m + 1)))
    (hx : (x : ℕ) = if (i : ℕ) < n then (i : ℕ) else (i : ℕ) + 2) :
    ((f.tensor (id 1)).matching.val.val x : ℕ) =
      if (f.matching.val.val i : ℕ) < n then (f.matching.val.val i : ℕ)
      else (f.matching.val.val i : ℕ) + 2 := by
  let a : Fin (n + m + 1) := ⟨n, by omega⟩
  have he : x = Fin.cast (show n + m + 2 = (n + 1) + (m + 1) by omega) (a.skipPair i) := by
    apply Fin.ext
    rw [Fin.val_cast, Fin.val_skipPair]
    exact hx
  rw [matching_tensor_id_one, he, cast_apply_val_apply, Fin.val_cast,
    insertArc_val_skipPair, Fin.val_skipPair]

/-- A straight strand added on the right of `f : n → m` joins the new bottom-right point
`n` to the new top-right point, whose cyclic label is `n + 1`. -/
private theorem coe_tensor_id_one_matching_val_apply_last_bottom (f : TLDiagram n m) :
    ((f.tensor (id 1)).matching.val.val ⟨n, by omega⟩ : ℕ) = n + 1 := by
  let a : Fin (n + m + 1) := ⟨n, by omega⟩
  have he : (⟨n, by omega⟩ : Fin ((n + 1) + (m + 1))) =
      Fin.cast (show n + m + 2 = (n + 1) + (m + 1) by omega) a.castSucc := Fin.ext rfl
  rw [matching_tensor_id_one, he, cast_apply_val_apply, Fin.val_cast,
    insertArc_val_castSucc, Fin.val_succ]

/-- The added rightmost straight strand, read from its top endpoint, returns to its bottom
endpoint. -/
private theorem coe_tensor_id_one_matching_val_apply_last_top (f : TLDiagram n m) :
    ((f.tensor (id 1)).matching.val.val ⟨n + 1, by omega⟩ : ℕ) = n := by
  let a : Fin (n + m + 1) := ⟨n, by omega⟩
  have he : (⟨n + 1, by omega⟩ : Fin ((n + 1) + (m + 1))) =
      Fin.cast (show n + m + 2 = (n + 1) + (m + 1) by omega) a.succ := Fin.ext rfl
  rw [matching_tensor_id_one, he, cast_apply_val_apply, Fin.val_cast,
    insertArc_val_succ, Fin.val_castSucc]

end

/-- Adding a straight strand on the right makes the new last bottom point a defect. -/
@[simp]
theorem bottomHalf_tensor_id_one_apply_last (f : TLDiagram n m) :
    (f.tensor (id 1)).bottomHalf.val (Fin.last n) = Fin.last n := by
  have hlast : (Fin.last n).castAdd (m + 1) = (⟨n, by omega⟩ : Fin ((n + 1) + (m + 1))) :=
    Fin.ext rfl
  exact (bottomHalf_apply_eq_self_iff _ _).mpr
    (by rw [hlast, coe_tensor_id_one_matching_val_apply_last_bottom])

/-- Adding a straight strand on the right keeps the bottom half on the old bottom points. -/
@[simp]
theorem bottomHalf_tensor_id_one_apply_castSucc (f : TLDiagram n m) (j : Fin n) :
    (f.tensor (id 1)).bottomHalf.val j.castSucc = (f.bottomHalf.val j).castSucc := by
  have hj := j.isLt
  have h := coe_tensor_id_one_matching_val_apply f (j.castAdd m) (j.castSucc.castAdd (m + 1))
    (by simp [hj])
  apply Fin.ext
  rw [bottomHalf_apply, bottomHalf_apply]
  split_ifs at h ⊢ <;> simp only [Fin.val_castSucc] at h ⊢ <;> omega

/-- Adding a straight strand on the right makes the new last top point a defect. -/
@[simp]
theorem topHalf_tensor_id_one_apply_last (f : TLDiagram n m) :
    (f.tensor (id 1)).topHalf.val (Fin.last m) = Fin.last m := by
  have key : ∀ x : Fin ((n + 1) + (m + 1)), (x : ℕ) = n + 1 →
      ((f.tensor (id 1)).matching.val.val x : ℕ) = n := by
    rintro x hx
    rw [show x = ⟨n + 1, by omega⟩ from Fin.ext hx]
    exact coe_tensor_id_one_matching_val_apply_last_top f
  refine (topHalf_apply_eq_self_iff _ _).mpr ?_
  rw [key] <;> simp

/-- Adding a straight strand on the right keeps the top half on the old top points. -/
@[simp]
theorem topHalf_tensor_id_one_apply_castSucc (f : TLDiagram n m) (j : Fin m) :
    (f.tensor (id 1)).topHalf.val j.castSucc = (f.topHalf.val j).castSucc := by
  have hj := j.isLt
  have h := coe_tensor_id_one_matching_val_apply f ⟨n + m - 1 - j, by omega⟩
    ⟨n + 1 + (m + 1) - 1 - (j : ℕ), by omega⟩ (by simp only; split_ifs <;> omega)
  apply Fin.ext
  rw [topHalf_apply, topHalf_apply]
  simp only [Fin.val_castSucc]
  split_ifs at h ⊢ <;> simp only [Fin.val_castSucc] <;> omega

/-- **Gluing commutes with adjoining a last defect.** Adjoining a defect after the last point of
the bottom half-diagram `B` and of the top half-diagram `T`, both with `k` defects, and gluing
the results gives the diagram glued from `B` and `T` with one straight strand added on its right.
The number `c` of closed circles is unchanged. -/
theorem mk_glue_lastDefectEquiv_symm (B : HalfDiagram n k) (T : HalfDiagram m k) (c : ℕ) :
    (⟨((HalfDiagram.lastDefectEquiv n k).symm B).val.glue
        ((HalfDiagram.lastDefectEquiv m k).symm T).val, c⟩ : TLDiagram (n + 1) (m + 1)) =
      (⟨B.glue T, c⟩ : TLDiagram n m).tensor (id 1) := by
  refine ext_halves (Equiv.ext fun i => ?_) (Equiv.ext fun j => ?_)
    (by simp only [circles_tensor, circles_id, add_zero])
  · refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [HalfDiagram.bottomHalf_glue_val, HalfDiagram.lastDefectEquiv_symm_apply_last,
        bottomHalf_tensor_id_one_apply_last]
    · rw [HalfDiagram.bottomHalf_glue_val, HalfDiagram.lastDefectEquiv_symm_apply_castSucc,
        bottomHalf_tensor_id_one_apply_castSucc, HalfDiagram.bottomHalf_glue_val]
  · refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [HalfDiagram.topHalf_glue_val, HalfDiagram.lastDefectEquiv_symm_apply_last,
        topHalf_tensor_id_one_apply_last]
    · rw [HalfDiagram.topHalf_glue_val, HalfDiagram.lastDefectEquiv_symm_apply_castSucc,
        topHalf_tensor_id_one_apply_castSucc, HalfDiagram.topHalf_glue_val]

/-- Adjoining a last defect to the identity half-diagram gives the identity half-diagram on one more
point. -/
@[simp]
theorem _root_.TauCeti.HalfDiagram.lastDefectEquiv_symm_id (k : ℕ) :
    ((HalfDiagram.lastDefectEquiv k k).symm (HalfDiagram.id k)).val = HalfDiagram.id (k + 1) :=
  Subsingleton.elim _ _

/-- A half-diagram with a new last defect, glued to the identity, is the old one glued to the
identity with a straight strand added on the right. -/
theorem _root_.TauCeti.HalfDiagram.lastDefectEquiv_symm_glue_id (t : HalfDiagram n k) :
    ((HalfDiagram.lastDefectEquiv n k).symm t).val.glue (HalfDiagram.id (k + 1)) =
      (TLDiagram.tensor ⟨t.glue (HalfDiagram.id k), 0⟩ (id 1)).matching := by
  rw [← mk_glue_lastDefectEquiv_symm, HalfDiagram.lastDefectEquiv_symm_id]

/-- Adding a straight strand on the right adds one through strand. -/
@[simp]
theorem through_tensor_id_one (f : TLDiagram n m) :
    (f.tensor (id 1)).through = f.through + 1 :=
  (through_eq_of_bottomHalf_val_eq
    (E := (⟨((HalfDiagram.lastDefectEquiv n f.through).symm f.bottomHalf).val.glue
      ((HalfDiagram.lastDefectEquiv m f.through).symm f.topHalf).val, 0⟩ :
        TLDiagram (n + 1) (m + 1)))
    (by
      rw [HalfDiagram.bottomHalf_glue_val]
      exact Equiv.ext fun i => Fin.lastCases (by simp) (fun j => by simp) i)).trans
    (HalfDiagram.through_glue _ _)

end TLDiagram

end TauCeti
