/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.CombinatorialMap.SuccessorClosure.Closure
public import TauCeti.Examples.Combinatorics.CombinatorialMap.SuccessorClosure.Successor

/-!
# Example of the closure of labelled corners

The cherry with labels `![0, 1, 0, 1]` is a root of label `0` with two leaf children of label `1`.
In its closure, the active arc from each leaf ends at the next corner of the root. Around the root
vertex the rotation is the `4`-cycle
`(0, true) → (1, false) → (2, true) → (3, false) → (0, true)`.
-/

open Equiv Function Set

public section

namespace TauCeti.Examples.SuccessorClosure

open CombinatorialMap ContourMap SmallMaps

/-- The darts of the closure of the cherry: a corner and an arc end. -/
abbrev CherryDart := {d : Fin (2 * 2) // d ∈ (univ : Set (Fin (2 * 2)))} × Bool

/-- The closure of the cherry with all corners active. -/
noncomputable def cherryClosure : CombinatorialMap CherryDart :=
  closureMap cherry cherryLabel univ
    (bijective_closureRotation_tree (T := cherry) (ℓ := cherryLabel))

private theorem mem_cherryVertex0 {x : Fin (2 * 2)} :
    x ∈ cherry.closureVertexSet cherryLabel univ 0 ↔ x = 0 ∨ x = 3 := by
  rw [mem_closureVertexSet_iff, closureSucc_cherry]
  fin_cases x <;> decide

private theorem mem_cherryVertex2 {x : Fin (2 * 2)} :
    x ∈ cherry.closureVertexSet cherryLabel univ 2 ↔ x = 1 ∨ x = 2 := by
  rw [mem_closureVertexSet_iff, closureSucc_cherry]
  fin_cases x <;> decide

private theorem cherry_T (n : ℕ) (x : Fin (2 * 2)) :
    (cherry.facePerm.symm^[n]) x = ((finRotate (2 * 2)).symm^[n]) x := by
  rw [isContourMap_cherry.facePerm_eq]

private theorem cherry_T1_0 : (cherry.facePerm.symm^[1]) 0 = 3 := by rw [cherry_T]; decide

private theorem cherry_T1_1 : (cherry.facePerm.symm^[1]) 1 = 0 := by rw [cherry_T]; decide

private theorem cherry_T1_2 : (cherry.facePerm.symm^[1]) 2 = 1 := by rw [cherry_T]; decide

private theorem cherry_T1_3 : (cherry.facePerm.symm^[1]) 3 = 2 := by rw [cherry_T]; decide

private theorem cherry_T2_1 : (cherry.facePerm.symm^[2]) 1 = 3 := by rw [cherry_T]; decide

private theorem cherry_T2_3 : (cherry.facePerm.symm^[2]) 3 = 1 := by rw [cherry_T]; decide

private theorem cherry_T3_1 : (cherry.facePerm.symm^[3]) 1 = 2 := by rw [cherry_T]; decide

private theorem cherry_T3_3 : (cherry.facePerm.symm^[3]) 3 = 0 := by rw [cherry_T]; decide

private theorem cherryClosure_σ_0T :
    cherryClosure.σ (⟨⟨0, mem_univ _⟩, true⟩) = (⟨⟨1, mem_univ _⟩, false⟩) := by
  have hσ0 : cherry.σ 0 = 2 := by rw [cherry_σ]; decide
  have htime : positiveReturnTime cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ 2) 2 = 1 :=
    (positiveReturnTime_eq_coe_iff one_pos).mpr
      ⟨by rw [cherry_T1_2, mem_cherryVertex2]; exact Or.inl rfl, fun i _ hi ↦ by omega⟩
  have hne' : inducedMap cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ (cherry.σ 0)) (cherry.σ 0) ≠ cherry.σ 0 := by
    rw [hσ0, inducedMap_eq_iterate_of_positiveReturnTime_eq htime, cherry_T1_2]
    decide
  rw [cherryClosure, closureMap_σ_apply,
    closureRotation_true_of_mem (T := cherry) (ℓ := cherryLabel)
      (A := (univ : Set (Fin (2 * 2)))) (d := ⟨0, mem_univ _⟩) (mem_univ _)]
  rw [closureTarget_of_ne (T := cherry) (ℓ := cherryLabel) (A := (univ : Set (Fin (2 * 2))))
    (j := cherry.σ 0) (hj := mem_univ _)
    (x := ⟨cherry.σ 0, self_mem_closureVertexSet cherry cherryLabel univ (cherry.σ 0)⟩) hne']
  simp only [hσ0]
  refine Prod.ext (Subtype.ext ?_) rfl
  dsimp only
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq htime, cherry_T1_2]

private theorem cherryClosure_σ_2T :
    cherryClosure.σ (⟨⟨2, mem_univ _⟩, true⟩) = (⟨⟨3, mem_univ _⟩, false⟩) := by
  have hσ2 : cherry.σ 2 = 0 := by rw [cherry_σ]; decide
  have htime : positiveReturnTime cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ 0) 0 = 1 :=
    (positiveReturnTime_eq_coe_iff one_pos).mpr
      ⟨by rw [cherry_T1_0, mem_cherryVertex0]; exact Or.inr rfl, fun i _ hi ↦ by omega⟩
  have hne' : inducedMap cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ (cherry.σ 2)) (cherry.σ 2) ≠ cherry.σ 2 := by
    rw [hσ2, inducedMap_eq_iterate_of_positiveReturnTime_eq htime, cherry_T1_0]
    decide
  rw [cherryClosure, closureMap_σ_apply,
    closureRotation_true_of_mem (T := cherry) (ℓ := cherryLabel)
      (A := (univ : Set (Fin (2 * 2)))) (d := ⟨2, mem_univ _⟩) (mem_univ _)]
  rw [closureTarget_of_ne (T := cherry) (ℓ := cherryLabel) (A := (univ : Set (Fin (2 * 2))))
    (j := cherry.σ 2) (hj := mem_univ _)
    (x := ⟨cherry.σ 2, self_mem_closureVertexSet cherry cherryLabel univ (cherry.σ 2)⟩) hne']
  simp only [hσ2]
  refine Prod.ext (Subtype.ext ?_) rfl
  dsimp only
  rw [inducedMap_eq_iterate_of_positiveReturnTime_eq htime, cherry_T1_0]

private theorem cherryClosure_σ_1F :
    cherryClosure.σ (⟨⟨1, mem_univ _⟩, false⟩) = (⟨⟨2, mem_univ _⟩, true⟩) := by
  have hsucc : cherry.closureSucc cherryLabel univ 1 = some 2 := by
    have := closureSucc_cherry 1; simpa using this
  have htime : positiveReturnTime cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ 2) 1 = 3 :=
    (positiveReturnTime_eq_coe_iff (by norm_num)).mpr
      ⟨by rw [cherry_T3_1, mem_cherryVertex2]; exact Or.inr rfl, by
        intro i _ hi3; interval_cases i
        · rw [cherry_T1_1, mem_cherryVertex2]; decide
        · rw [cherry_T2_1, mem_cherryVertex2]; decide⟩
  have heq : inducedMap cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ 2) 1 = 2 := by
    rw [inducedMap_eq_iterate_of_positiveReturnTime_eq htime, cherry_T3_1]
  rw [cherryClosure, closureMap_σ_apply,
    closureRotation_false_of_closureSucc_eq_some (T := cherry) (ℓ := cherryLabel)
      (A := (univ : Set (Fin (2 * 2)))) (i := ⟨1, mem_univ _⟩) (j := 2) hsucc]
  rw [closureTarget_of_eq (T := cherry) (ℓ := cherryLabel) (A := (univ : Set (Fin (2 * 2))))
    (j := 2) (hj := mem_of_closureSucc_eq_some hsucc)
    (x := ⟨1, mem_closureVertexSet_of_closureSucc cherry cherryLabel univ (mem_univ _) hsucc⟩)
    (by simpa using heq)]

private theorem cherryClosure_σ_3F :
    cherryClosure.σ (⟨⟨3, mem_univ _⟩, false⟩) = (⟨⟨0, mem_univ _⟩, true⟩) := by
  have hsucc : cherry.closureSucc cherryLabel univ 3 = some 0 := by
    have := closureSucc_cherry 3; simpa using this
  have htime : positiveReturnTime cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ 0) 3 = 3 :=
    (positiveReturnTime_eq_coe_iff (by norm_num)).mpr
      ⟨by rw [cherry_T3_3, mem_cherryVertex0]; exact Or.inl rfl, by
        intro i _ hi3; interval_cases i
        · rw [cherry_T1_3, mem_cherryVertex0]; decide
        · rw [cherry_T2_3, mem_cherryVertex0]; decide⟩
  have heq : inducedMap cherry.facePerm.symm
      (cherry.closureVertexSet cherryLabel univ 0) 3 = 0 := by
    rw [inducedMap_eq_iterate_of_positiveReturnTime_eq htime, cherry_T3_3]
  rw [cherryClosure, closureMap_σ_apply,
    closureRotation_false_of_closureSucc_eq_some (T := cherry) (ℓ := cherryLabel)
      (A := (univ : Set (Fin (2 * 2)))) (i := ⟨3, mem_univ _⟩) (j := 0) hsucc]
  rw [closureTarget_of_eq (T := cherry) (ℓ := cherryLabel) (A := (univ : Set (Fin (2 * 2))))
    (j := 0) (hj := mem_of_closureSucc_eq_some hsucc)
    (x := ⟨3, mem_closureVertexSet_of_closureSucc cherry cherryLabel univ (mem_univ _) hsucc⟩)
    (by simpa using heq)]

/-- **The rotation at the root of the closure of the cherry** is the `4`-cycle
`(0, true) → (1, false) → (2, true) → (3, false) → (0, true)`. -/
theorem cherryClosure_root_rotation :
    cherryClosure.σ (⟨⟨0, mem_univ _⟩, true⟩) = (⟨⟨1, mem_univ _⟩, false⟩) ∧
      cherryClosure.σ (⟨⟨1, mem_univ _⟩, false⟩) = (⟨⟨2, mem_univ _⟩, true⟩) ∧
      cherryClosure.σ (⟨⟨2, mem_univ _⟩, true⟩) = (⟨⟨3, mem_univ _⟩, false⟩) ∧
      cherryClosure.σ (⟨⟨3, mem_univ _⟩, false⟩) = (⟨⟨0, mem_univ _⟩, true⟩) :=
  ⟨cherryClosure_σ_0T, cherryClosure_σ_1F, cherryClosure_σ_2T, cherryClosure_σ_3F⟩

end TauCeti.Examples.SuccessorClosure

end
