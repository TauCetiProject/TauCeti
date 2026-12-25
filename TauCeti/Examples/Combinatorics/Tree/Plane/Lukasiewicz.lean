/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Tree.Plane.Lukasiewicz

/-!
# Examples: indices and distinct words in the cycle lemma

The cycle lemma counts the indices `i` for which the rotation `w.rotate i` codes a forest of `r`
trees. These examples compare it with the number of distinct words among these rotations.

* For `r = 1` the two counts agree: all rotations of `w` are distinct.
* For the power `[1, 0, 1, 0] = [1, 0]²` and `r = 2` there are two indices and one word.
* For the primitive word `[1, 0, 0]` and `r = 2` there are two indices and two words.
-/

public section

namespace TauCeti.Examples.Lukasiewicz

open List

/-- If the letters of `w` sum to one less than its length, its rotations by the indices
`i < w.length` are pairwise distinct words. -/
example {w : List ℕ} (hw : w.sum + 1 = w.length) : w.cyclicPermutations.Nodup := by
  simp [isPrimitive_of_sum_add_one_eq_length hw]

/-- The `t.size` rotations of the word of a plane tree `t` are distinct words. -/
example {α : Type*} (t : PlaneTree α) : {v | t.degrees ~r v}.ncard = t.size := by
  rw [ncard_setOf_isRotated t.degrees_ne_nil, t.isPrimitive_degrees.primitiveRoot_eq,
    t.length_degrees]

/-- The rotations of `[1, 0, 1, 0]` by `0` and by `2` code a forest of two trees, but they are the
same word. -/
example : ((Finset.range 4).filter fun i ↦ ([1, 0, 1, 0].rotate i).IsForestCode 2).card = 2 ∧
    {v | [1, 0, 1, 0] ~r v ∧ v.IsForestCode 2}.ncard = 1 := by
  refine ⟨card_filter_isForestCode_rotate (by simp), ?_⟩
  have hroot : [1, 0, 1, 0].primitiveRoot = [1, 0] := (primitiveRoot_eq_iff (by simp)).2
    ⟨isPrimitive_of_coprime_sum_length (by simp), 2, by simp⟩
  have h := ncard_setOf_isRotated_and_isForestCode_mul (w := [1, 0, 1, 0]) (r := 2) (by simp)
  rw [hroot] at h
  simpa using h

/-- For the primitive word `[1, 0, 0]`, the rotations that code a forest of two trees, `[1, 0, 0]`
and `[0, 1, 0]`, are distinct words. -/
example : {v | [1, 0, 0] ~r v ∧ v.IsForestCode 2}.ncard = 2 := by
  have hprim : [1, 0, 0].IsPrimitive := isPrimitive_of_coprime_sum_length (by simp)
  have h := ncard_setOf_isRotated_and_isForestCode_mul (w := [1, 0, 0]) (r := 2) (by simp)
  rw [hprim.primitiveRoot_eq] at h
  simpa using h

end TauCeti.Examples.Lukasiewicz
