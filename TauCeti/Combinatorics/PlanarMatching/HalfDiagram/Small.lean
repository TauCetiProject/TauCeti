/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.PlanarMatching.HalfDiagram.Glue
public import TauCeti.Combinatorics.PlanarMatching.Compose
import all TauCeti.Combinatorics.Enumerative.PerfectMatching
import all TauCeti.Combinatorics.PlanarMatching.Basic
import all TauCeti.Combinatorics.PlanarMatching.HalfDiagram
import all TauCeti.Combinatorics.PlanarMatching.TLDiagram
import all TauCeti.Combinatorics.PlanarMatching.Through
import all TauCeti.Combinatorics.PlanarMatching.Glue
import all TauCeti.Combinatorics.PlanarMatching.Compose

/-!
# One-defect half-diagrams on three points

The two possible arcs give a parametrization by `Fin 2`. Their closure counts determine
the entries of the three-strand Gram matrix. As in
`TauCeti.Combinatorics.PlanarMatching.Generator`, we compute the circle counts in the kernel.
-/

public section

namespace TauCeti

/-- A diagram with one bottom point has exactly one through strand. -/
@[simp]
theorem TLDiagram.through_one_left {m : ℕ} (D : TLDiagram 1 m) : D.through = 1 := by
  have := D.through_le_bottom
  obtain ⟨k, hk⟩ := D.even_bottom_sub_through
  omega

namespace HalfDiagram

/-- The half-diagram on three points with its only arc joining `i` to `i + 1`. -/
def arc (i : Fin 2) : HalfDiagram 3 1 :=
  ⟨Equiv.swap i.castSucc i.succ, by fin_cases i <;> decide +kernel⟩

/-- The permutation of the one-arc diagram exchanges the two ends of its arc. -/
@[simp]
theorem arc_val (i : Fin 2) : (arc i).val = Equiv.swap i.castSucc i.succ := (rfl)

-- Write the two boundary permutations explicitly so that the kernel can count
-- circles without evaluating the order isomorphisms between the defect sets.
/-- The matching of four boundary points obtained by joining the defect of `arc i`
to a fourth point. -/
def arcMatching (i : Fin 2) : PlanarMatching 4 :=
  if i = 0 then
    ⟨⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide +kernel⟩, by decide +kernel⟩
  else PlanarMatching.nested 2

/-- The boundary permutation pairs consecutive points for the left arc and reverses
the four points for the right arc. -/
@[simp]
theorem arcMatching_val (i : Fin 2) :
    (arcMatching i).val.val =
      if i = 0 then Equiv.swap 0 1 * Equiv.swap 2 3 else Fin.revPerm := by
  fin_cases i <;> decide +kernel

/-- Gluing the identity above a one-arc diagram gives its boundary matching. -/
@[simp]
theorem arc_glue_id (i : Fin 2) :
    (arc i).glue (HalfDiagram.id 1) = arcMatching i := by
  apply TLDiagram.matching_eq_of_halves
    (D := ⟨(arc i).glue (HalfDiagram.id 1), 0⟩) (E := ⟨arcMatching i, 0⟩)
  · rw [HalfDiagram.bottomHalf_glue_val]
    fin_cases i <;> decide +kernel
  · rw [HalfDiagram.topHalf_glue_val]
    fin_cases i <;> decide +kernel

/-- Gluing the identity below a one-arc diagram gives the same boundary matching. -/
@[simp]
theorem id_glue_arc (i : Fin 2) :
    (HalfDiagram.id 1).glue (arc i) = arcMatching i := by
  have h := TLDiagram.verticalReflect_mk_glue (arc i) (HalfDiagram.id 1) 0
  rw [arc_glue_id] at h
  refine (congrArg TLDiagram.matching h).symm.trans ?_
  fin_cases i <;> decide +kernel

/-- Closing two one-arc diagrams forms one circle for equal arcs and none for distinct arcs. -/
theorem circles_comp_arc (i j : Fin 2) :
    ((⟨(HalfDiagram.id 1).glue (arc j), 0⟩ : TLDiagram 1 3).comp
      ⟨(arc i).glue (HalfDiagram.id 1), 0⟩).circles =
      (if i = j then 1 else 0) := by
  rw [arc_glue_id, id_glue_arc]
  fin_cases i <;> fin_cases j <;> decide +kernel

/-- The position of the arc parametrizes all one-defect half-diagrams on three points. -/
theorem bijective_arc : Function.Bijective arc := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> decide +kernel
  · simp [halfCount_succ_succ, halfCount_succ_zero]

end HalfDiagram

end TauCeti
