/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.Basic

/-!
# Endpoint families of refinements

For a refinement indexed by `Equiv.Perm (Fin (n + 1))`, `endFamily` and `startFamily` place
the last parameter at the last and first positions, respectively.
The theorem `exists_blockPermutation_mul_mem_endpointFamilies` uses `Equiv.swap` to move
that parameter to the endpoint in its block, as in Ding (2025), proof of Theorem 3.21, pp. 48–49.
-/

public section

open scoped Pointwise

namespace TauCeti

/-- The refinement permutations fixing the last position `Fin.last n`. -/
def endFamily (n : ℕ) : Set (Equiv.Perm (Fin (n + 1))) :=
  {w | w (Fin.last n) = Fin.last n}

/-- The refinement permutations sending the last position `Fin.last n` to the first. -/
def startFamily (n : ℕ) : Set (Equiv.Perm (Fin (n + 1))) :=
  {w | w (Fin.last n) = 0}

/-- Membership in `endFamily` means that the last position is fixed. -/
@[simp] theorem mem_endFamily_iff {n : ℕ} {w : Equiv.Perm (Fin (n + 1))} :
    w ∈ endFamily n ↔ w (Fin.last n) = Fin.last n :=
  Iff.rfl

/-- Membership in `startFamily` means that the last position is sent to the first. -/
@[simp] theorem mem_startFamily_iff {n : ℕ} {w : Equiv.Perm (Fin (n + 1))} :
    w ∈ startFamily n ↔ w (Fin.last n) = 0 :=
  Iff.rfl

/-- The families `endFamily` and `startFamily` are disjoint in rank at least two. -/
theorem disjoint_endFamily_startFamily {n : ℕ} (hn : 0 < n) :
    Disjoint (endFamily n) (startFamily n) := by
  refine Set.disjoint_left.mpr ?_
  intro w hend hstart
  have heq : Fin.last n = 0 :=
    (mem_endFamily_iff.mp hend).symm.trans (mem_startFamily_iff.mp hstart)
  have hnzero : n = 0 := by
    simpa only [Fin.val_last, Fin.val_zero] using congrArg Fin.val heq
  exact (Nat.ne_of_gt hn) hnzero

/-- The block-preserving swap moves the last image to the endpoint in its block,
as in Ding (2025), proof of Theorem 3.21, p. 49. -/
theorem blockPermutation_mul_mem_endpointFamilies {n : ℕ}
    (j : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    let i := w (Fin.last n)
    let e := if i.val < j then 0 else Fin.last n
    Equiv.swap i e ∈
        MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j} ∧
      (Equiv.swap i e * w) ∈ if i.val < j then startFamily n else endFamily n := by
  dsimp
  let i := w (Fin.last n)
  by_cases hi : i.val < j
  · have hj : 0 < j := Nat.zero_lt_of_lt hi
    have hblock : i.val < j ↔ (0 : Fin (n + 1)).val < j := by
      simp only [Fin.val_zero, hi, hj]
    have hswap : Equiv.swap i 0 ∈
        MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j} :=
      Equiv.swap_mem_stabilizer.mpr hblock
    have hlast : (Equiv.swap i 0 * w) (Fin.last n) = 0 := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    simpa [i, hi] using And.intro hswap hlast
  · have hn : ¬ n < j := fun h ↦ hi (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) h)
    have hblock : i.val < j ↔ (Fin.last n).val < j := by
      simp only [Fin.val_last, hi, hn]
    have hswap : Equiv.swap i (Fin.last n) ∈
        MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j} :=
      Equiv.swap_mem_stabilizer.mpr hblock
    have hlast : (Equiv.swap i (Fin.last n) * w) (Fin.last n) = Fin.last n := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    simpa [i, hi] using And.intro hswap hlast
end TauCeti
