/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Perm.FiberSubgroup

/-!
# Levi Weyl groups of labelled variables

The Levi Weyl group preserves the label and the block of each variable. It acts transitively on
ordered pairs of indices of the same label whose first index is in the first block and whose
second index is in the second block.
-/

public section

open Equiv

namespace TauCeti

variable {Φ : Type*} {N p : ℕ}

variable (Φ N p) in
/-- The permutations of `(τ, i)` that preserve each label `τ` and each block `i < p` and `p ≤ i`.
For `p ≤ N`, this is the Weyl group of the Levi subgroup `∏_τ (GL_p × GL_(N - p))` of `∏_τ GL_N`.
For `N < p`, the first block has size `N` and the second is empty. -/
def leviWeylGroup : Subgroup (Perm (Φ × Fin N)) :=
  fiberSubgroup (fun v : Φ × Fin N ↦ (v.1, decide ((v.2 : ℕ) < p)))

/-- The Levi Weyl group preserves the fibres of the label and block map. -/
theorem leviWeylGroup_eq_fiberSubgroup :
    leviWeylGroup Φ N p = fiberSubgroup (fun v : Φ × Fin N ↦ (v.1, decide ((v.2 : ℕ) < p))) :=
  (rfl)

/-- Unfolding membership in the Levi Weyl group. -/
@[simp]
theorem mem_leviWeylGroup {w : Perm (Φ × Fin N)} :
    w ∈ leviWeylGroup Φ N p ↔ ∀ v, (w v).1 = v.1 ∧ (((w v).2 : ℕ) < p ↔ (v.2 : ℕ) < p) := by
  simp only [leviWeylGroup_eq_fiberSubgroup, mem_fiberSubgroup, Prod.mk.injEq, decide_eq_decide]

/-- A transposition lies in the Levi Weyl group exactly when its two variables have the same
label and lie in the same block. -/
@[simp high]
theorem swap_mem_leviWeylGroup_iff [DecidableEq Φ] {v v' : Φ × Fin N} :
    swap v v' ∈ leviWeylGroup Φ N p ↔
      v.1 = v'.1 ∧ ((v.2 : ℕ) < p ↔ (v'.2 : ℕ) < p) := by
  constructor
  · intro h
    simpa only [swap_apply_right] using mem_leviWeylGroup.mp h v'
  · rintro ⟨hlabel, hblock⟩
    rw [leviWeylGroup_eq_fiberSubgroup]
    exact swap_mem_fiberSubgroup (Prod.ext hlabel (decide_eq_decide.mpr hblock))

/-- The Levi Weyl group can carry any ordered pair across the two blocks to any other such pair
of the same label. -/
theorem exists_mem_leviWeylGroup_apply_eq (τ : Φ) {a b i j : Fin N}
    (ha : (a : ℕ) < p) (hb : p ≤ (b : ℕ)) (hi : (i : ℕ) < p) (hj : p ≤ (j : ℕ)) :
    ∃ w ∈ leviWeylGroup Φ N p, w (τ, a) = (τ, i) ∧ w (τ, b) = (τ, j) := by
  let f (v : Φ × Fin N) := (v.1, decide ((v.2 : ℕ) < p))
  have hfaithful (x y : Fin N) (hxy : x ≠ y) :
      Function.Injective (fun k : Bool ↦ if k then (τ, x) else (τ, y)) := by
    exact Bool.injective_iff.mpr (by simpa using hxy.symm)
  obtain ⟨w, hw, hmap⟩ := exists_perm_apply_eq_of_eq_iff f
    (a := fun k : Bool ↦ if k then (τ, a) else (τ, b))
    (b := fun k : Bool ↦ if k then (τ, i) else (τ, j))
    (fun k l ↦ ((hfaithful a b (by omega)).eq_iff).trans (hfaithful i j (by omega)).eq_iff.symm)
    (fun k ↦ by cases k <;> simp [f, ha, hi, not_lt_of_ge hb, not_lt_of_ge hj])
  have hwa : w (τ, a) = (τ, i) := by simpa using hmap true
  have hwb : w (τ, b) = (τ, j) := by simpa using hmap false
  refine ⟨w, ?_, hwa, hwb⟩
  rw [leviWeylGroup_eq_fiberSubgroup]
  exact mem_fiberSubgroup.mpr hw

end TauCeti
