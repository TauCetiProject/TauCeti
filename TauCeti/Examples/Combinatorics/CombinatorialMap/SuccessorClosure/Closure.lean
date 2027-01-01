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

/-- The closure of the cherry is the closed map of `cherry` with the labels `cherryLabel` and all
corners active. -/
theorem cherryClosure_def :
    cherryClosure = closureMap cherry cherryLabel univ
      (bijective_closureRotation_tree cherry cherryLabel) :=
  (rfl)

private theorem cherry_closureCornerSet_zero :
    cherry.closureCornerSet cherryLabel univ 0 = {2, 1}ᶜ := by
  ext x
  rw [mem_closureCornerSet_iff, closureSucc_cherry]
  fin_cases x <;> simp

private theorem cherry_closureCornerSet_two :
    cherry.closureCornerSet cherryLabel univ 2 = {0, 3}ᶜ := by
  ext x
  rw [mem_closureCornerSet_iff, closureSucc_cherry]
  fin_cases x <;> simp

private theorem cherry_facePerm_symm_apply (x : Fin (2 * 2)) :
    cherry.facePerm.symm x = (finRotate (2 * 2)).symm x := by
  rw [isContourMap_cherry.facePerm_eq]

private theorem cherry_inducedMap_cornerSet2_1 :
    inducedMap cherry.facePerm.symm (cherry.closureCornerSet cherryLabel univ 2) 1 = 2 := by
  rw [cherry_closureCornerSet_two, cherry.facePerm.symm.injective.inducedMap_compl_pair_of_apply_eq
    (by decide) (by rw [cherry_facePerm_symm_apply]; decide)]
  simp only [cherry_facePerm_symm_apply]
  decide

private theorem cherry_inducedMap_cornerSet0_3 :
    inducedMap cherry.facePerm.symm (cherry.closureCornerSet cherryLabel univ 0) 3 = 0 := by
  rw [cherry_closureCornerSet_zero, cherry.facePerm.symm.injective.inducedMap_compl_pair_of_apply_eq
    (by decide) (by rw [cherry_facePerm_symm_apply]; decide)]
  simp only [cherry_facePerm_symm_apply]
  decide

private theorem cherryClosure_σ_true {d j y : Fin (2 * 2)} (hσ : cherry.σ d = j)
    (hret : inducedMap cherry.facePerm.symm
      (cherry.closureCornerSet cherryLabel univ j) j = y)
    (hne : y ≠ j) :
    cherryClosure.σ (⟨⟨d, mem_univ _⟩, true⟩) = (⟨⟨y, mem_univ _⟩, false⟩) := by
  rw [cherryClosure_def, closureMap_σ_apply,
    closureRotation_true_of_mem (T := cherry) (ℓ := cherryLabel)
      (A := (univ : Set (Fin (2 * 2)))) (d := ⟨d, mem_univ _⟩) (mem_univ _)]
  rw [closureTarget_of_ne (T := cherry) (ℓ := cherryLabel) (A := (univ : Set (Fin (2 * 2))))
    (j := cherry.σ d) (hj := mem_univ _)
    (x := ⟨cherry.σ d, self_mem_closureCornerSet cherry cherryLabel univ (cherry.σ d)⟩)
    (by rw [hσ, hret]; exact hne)]
  simp only [hσ]
  refine Prod.ext (Subtype.ext ?_) rfl
  dsimp only
  rw [hret]

private theorem cherryClosure_σ_false {d j : Fin (2 * 2)}
    (hsucc : cherry.closureSucc cherryLabel univ d = some j) :
    cherryClosure.σ (⟨⟨d, mem_univ _⟩, false⟩) =
      (⟨⟨j, mem_univ _⟩, true⟩) := by
  have hret : inducedMap cherry.facePerm.symm
      (cherry.closureCornerSet cherryLabel univ j) d = j := by
    have hs := hsucc
    rw [closureSucc_cherry] at hs
    fin_cases d
    · simp at hs
    · have hj : j = 2 := by simpa using hs.symm
      subst hj
      exact cherry_inducedMap_cornerSet2_1
    · simp at hs
    · have hj : j = 0 := by simpa using hs.symm
      subst hj
      exact cherry_inducedMap_cornerSet0_3
  rw [cherryClosure_def, closureMap_σ_apply,
    closureRotation_false_of_closureSucc_eq_some (T := cherry) (ℓ := cherryLabel)
      (A := (univ : Set (Fin (2 * 2)))) (i := ⟨d, mem_univ _⟩) (j := j) hsucc]
  rw [closureTarget_of_eq (T := cherry) (ℓ := cherryLabel) (A := (univ : Set (Fin (2 * 2))))
    (j := j) (hj := mem_of_closureSucc_eq_some hsucc)
    (x := ⟨d, mem_closureCornerSet_of_closureSucc cherry cherryLabel univ (mem_univ _) hsucc⟩)
    (by simpa using hret)]

private theorem cherryClosure_σ_0T :
    cherryClosure.σ (⟨⟨0, mem_univ _⟩, true⟩) = (⟨⟨1, mem_univ _⟩, false⟩) := by
  have hσ0 : cherry.σ 0 = 2 := by rw [cherry_σ]; decide
  have hφ : cherry.facePerm.symm 2 = 1 := by
    rw [cherry_facePerm_symm_apply]; decide
  have hret : inducedMap cherry.facePerm.symm
      (cherry.closureCornerSet cherryLabel univ 2) 2 = 1 :=
    (inducedMap_of_apply_mem (by rw [hφ, cherry_closureCornerSet_two]; simp)).trans hφ
  exact cherryClosure_σ_true (d := 0) (j := 2) (y := 1) hσ0 hret (by decide)

private theorem cherryClosure_σ_2T :
    cherryClosure.σ (⟨⟨2, mem_univ _⟩, true⟩) = (⟨⟨3, mem_univ _⟩, false⟩) := by
  have hσ2 : cherry.σ 2 = 0 := by rw [cherry_σ]; decide
  have hφ : cherry.facePerm.symm 0 = 3 := by
    rw [cherry_facePerm_symm_apply]; decide
  have hret : inducedMap cherry.facePerm.symm
      (cherry.closureCornerSet cherryLabel univ 0) 0 = 3 :=
    (inducedMap_of_apply_mem (by rw [hφ, cherry_closureCornerSet_zero]; simp)).trans hφ
  exact cherryClosure_σ_true (d := 2) (j := 0) (y := 3) hσ2 hret (by decide)

private theorem cherryClosure_σ_1F :
    cherryClosure.σ (⟨⟨1, mem_univ _⟩, false⟩) = (⟨⟨2, mem_univ _⟩, true⟩) := by
  have hsucc : cherry.closureSucc cherryLabel univ 1 = some 2 := by
    have := closureSucc_cherry 1; simpa using this
  exact cherryClosure_σ_false (d := 1) (j := 2) hsucc

private theorem cherryClosure_σ_3F :
    cherryClosure.σ (⟨⟨3, mem_univ _⟩, false⟩) = (⟨⟨0, mem_univ _⟩, true⟩) := by
  have hsucc : cherry.closureSucc cherryLabel univ 3 = some 0 := by
    have := closureSucc_cherry 3; simpa using this
  exact cherryClosure_σ_false (d := 3) (j := 0) hsucc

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
