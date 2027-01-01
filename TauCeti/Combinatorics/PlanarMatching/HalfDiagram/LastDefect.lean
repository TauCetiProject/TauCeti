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

end TLDiagram

end TauCeti
