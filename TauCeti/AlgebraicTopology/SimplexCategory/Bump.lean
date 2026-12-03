/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic

/-!
# The operators raising a vertex

For `j : Fin k`, the operator `SimplexCategory.bump j : ⦋k⦌ ⟶ ⦋k⦌` sends the vertex `j` to `j + 1`
and fixes all the other vertices. It is the composite of the degeneracy identifying `j` and `j + 1`
with the face omitting `j`. Thus a `k`-simplex of a simplicial set is fixed by `bump j` if and only
if it is the degeneracy of a `(k - 1)`-simplex identifying the vertices `j` and `j + 1`.

## Main definitions

* `SimplexCategory.bump j`: the operator sending `j` to `j + 1`.

## Main results

* `SimplexCategory.exists_section_apply_eq`: a surjective operator has a section through every
  element.
* `SimplexCategory.exists_bump_comp_eq`: an operator `⦋k⦌ ⟶ ⦋m⦌` with `m < k` absorbs some `bump j`.
* `SimplexCategory.bump_comp_bump_self`, `SimplexCategory.bump_comp_bump_comp_bump`: the operators
  `bump j` are idempotent, and they satisfy `bump l ≫ bump j ≫ bump l = bump j ≫ bump l` for
  `j < l`.
-/

public section

open CategoryTheory Simplicial

namespace SimplexCategory

variable {a k m : ℕ}

/-- A surjective map has a section through every element. -/
lemma exists_section_apply_eq (u : ⦋a⦌ ⟶ ⦋k⦌) (hu : Function.Surjective u) (x : Fin (a + 1)) :
    ∃ s : ⦋k⦌ ⟶ ⦋a⦌, s ≫ u = 𝟙 _ ∧ s (u x) = x := by
  classical
  let f : Fin (k + 1) → Fin (a + 1) := Function.update (Function.surjInv hu) (u x) x
  have hf (y) : u (f y) = y := by
    by_cases h : y = u x
    · subst h; simp [f]
    · simp [f, h, Function.surjInv_eq hu]
  have hm : Monotone f := fun y z hyz ↦ by
    by_contra h
    have h' := u.toOrderHom.monotone (not_le.1 h).le
    have : z ≤ y := (hf z).symm.trans_le (h'.trans_eq (hf y))
    exact h (by rw [le_antisymm hyz this])
  refine ⟨mkHom ⟨f, hm⟩, ?_, ?_⟩
  · ext y : 3
    exact hf y
  · exact Function.update_self _ _ _

/-- The operator `⦋k⦌ ⟶ ⦋k⦌` sending the vertex `j` to `j + 1` and fixing the other vertices. -/
def bump (j : Fin k) : ⦋k⦌ ⟶ ⦋k⦌ :=
  mkHom ⟨fun x ↦ if x = j.castSucc then j.succ else x, fun x y h ↦ by
    simp only [Fin.ext_iff, Fin.le_def] at h ⊢
    split_ifs <;> simp_all <;> omega⟩

lemma bump_apply (j : Fin k) (x : Fin (k + 1)) :
    bump j x = if x = j.castSucc then j.succ else x := (rfl)

/-- The vertex `j` is not a value of `bump j`. -/
lemma not_surjective_bump (j : Fin k) : ¬ Function.Surjective (bump j) := fun h ↦ by
  obtain ⟨x, hx⟩ := h j.castSucc
  rw [bump_apply] at hx
  split_ifs at hx with h
  · exact (Fin.castSucc_lt_succ (i := j)).ne' hx
  · exact h hx

/-- An operator `⦋k⦌ ⟶ ⦋m⦌` with `m < k` identifies two consecutive vertices `j` and `j + 1`, so
that it is unchanged by `bump j`. -/
lemma exists_bump_comp_eq (h : m < k) (v : ⦋k⦌ ⟶ ⦋m⦌) : ∃ j, bump j ≫ v = v := by
  by_contra! hv
  have hm : StrictMono v := Fin.strictMono_iff_lt_succ.2 fun j ↦
    lt_of_le_of_ne (v.toOrderHom.monotone Fin.castSucc_lt_succ.le) fun hj ↦ hv j (by
      ext x : 3
      -- unfold the composition in `SimplexCategory` to the composition of functions
      change v (bump j x) = v x
      rw [bump_apply]
      split_ifs with hx
      · rw [hx, hj]
      · rfl)
  have := Fintype.card_le_of_injective _ hm.injective
  simp at this
  omega

/-- The operator `bump j` is idempotent. -/
@[simp]
lemma bump_comp_bump_self (j : Fin k) : bump j ≫ bump j = bump j := by
  ext x : 3
  -- unfold the composition in `SimplexCategory` to the composition of functions
  change bump j (bump j x) = bump j x
  simp only [bump_apply]
  split_ifs <;> simp_all [Fin.ext_iff]

/-- The relation between the operators raising two different vertices. -/
lemma bump_comp_bump_comp_bump {j l : Fin k} (h : j < l) :
    bump l ≫ bump j ≫ bump l = bump j ≫ bump l := by
  ext x : 3
  -- unfold the composition in `SimplexCategory` to the composition of functions
  change bump l (bump j (bump l x)) = bump l (bump j x)
  simp only [bump_apply]
  split_ifs <;> simp_all [Fin.ext_iff]; omega

/-- The last vertex is fixed by `bump j`. -/
lemma const_last_comp_bump (j : Fin k) :
    const ⦋0⦌ ⦋k⦌ (Fin.last k) ≫ bump j = const ⦋0⦌ ⦋k⦌ (Fin.last k) := by
  ext x : 3
  exact (bump_apply _ _).trans (ite_eq_right (Fin.castSucc_lt_last j).ne')

end SimplexCategory
