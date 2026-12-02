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
The theorem `exists_mem_stabilizer_mul_mem_endFamily_union_startFamily` uses `Equiv.swap`
to move that parameter to the endpoint in its block, as in Ding (2025), proof of Theorem 3.21,
pp. 48–49.

## References

* Yiwen Ding, *p-adic Hodge parameters in the crystabelline representations of GL_n*,
  Publ. Math. IHÉS 142 (2025), 1–74, [DOI: 10.1007/s10240-025-00156-2](
  https://doi.org/10.1007/s10240-025-00156-2).
-/

public section

open scoped Pointwise

namespace TauCeti

/-- The point stabilizer of `Fin.last n` in the group of refinement permutations. -/
def endFamily (n : ℕ) : Subgroup (Equiv.Perm (Fin (n + 1))) :=
  MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) (Fin.last n)

/-- The refinement permutations sending the last position `Fin.last n` to the first. -/
def startFamily (n : ℕ) : Set (Equiv.Perm (Fin (n + 1))) :=
  {w | w (Fin.last n) = 0}

/-- Membership in `endFamily` means that the last position is fixed. -/
@[simp] theorem mem_endFamily_iff {n : ℕ} {w : Equiv.Perm (Fin (n + 1))} :
    w ∈ endFamily n ↔ w (Fin.last n) = Fin.last n :=
  MulAction.mem_stabilizer_iff

/-- Membership in `startFamily` means that the last position is sent to the first. -/
@[simp] theorem mem_startFamily_iff {n : ℕ} {w : Equiv.Perm (Fin (n + 1))} :
    w ∈ startFamily n ↔ w (Fin.last n) = 0 :=
  Iff.rfl

/-- The families `endFamily` and `startFamily` are disjoint in rank at least two. -/
theorem disjoint_endFamily_startFamily {n : ℕ} (hn : 0 < n) :
    Disjoint (↑(endFamily n) : Set (Equiv.Perm (Fin (n + 1)))) (startFamily n) := by
  refine Set.disjoint_left.mpr ?_
  intro w hend hstart
  have heq : Fin.last n = 0 :=
    (mem_endFamily_iff.mp hend).symm.trans (mem_startFamily_iff.mp hstart)
  have hnzero : n = 0 := by
    simpa only [Fin.val_last, Fin.val_zero] using congrArg Fin.val heq
  exact (Nat.ne_of_gt hn) hnzero

end TauCeti

namespace Equiv.Perm

open TauCeti

/-- Swapping the last image of `w` with `e` in the same block preserves the block
below the cut `j` and sends the last index to `e` after left multiplication. -/
theorem swap_mem_stabilizer_and_mul_apply_last {n j : ℕ}
    (w : Equiv.Perm (Fin (n + 1))) (e : Fin (n + 1))
    (h : (w (Fin.last n)).val < j ↔ e.val < j) :
    Equiv.swap (w (Fin.last n)) e ∈
        MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j} ∧
      (Equiv.swap (w (Fin.last n)) e * w) (Fin.last n) = e := by
  refine ⟨Equiv.swap_mem_stabilizer.mpr h, ?_⟩
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- If the last image lies below the cut `j`, swapping it with `0` preserves the
lower block and puts the refinement in `startFamily`. -/
theorem swap_mem_stabilizer_and_mul_mem_startFamily {n j : ℕ}
    (w : Equiv.Perm (Fin (n + 1))) (h : (w (Fin.last n)).val < j) :
    Equiv.swap (w (Fin.last n)) 0 ∈
        MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j} ∧
      Equiv.swap (w (Fin.last n)) 0 * w ∈ startFamily n := by
  have hblock : (w (Fin.last n)).val < j ↔ (0 : Fin (n + 1)).val < j := by
    simp only [Fin.val_zero]
    omega
  obtain ⟨hswap, heq⟩ := w.swap_mem_stabilizer_and_mul_apply_last 0 hblock
  exact ⟨hswap, mem_startFamily_iff.mpr heq⟩

/-- If the last image lies at or above the cut `j`, swapping it with `Fin.last n`
preserves the lower block and puts the refinement in `endFamily`. -/
theorem swap_mem_stabilizer_and_mul_mem_endFamily {n j : ℕ}
    (w : Equiv.Perm (Fin (n + 1))) (h : ¬ (w (Fin.last n)).val < j) :
    Equiv.swap (w (Fin.last n)) (Fin.last n) ∈
        MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j} ∧
      Equiv.swap (w (Fin.last n)) (Fin.last n) * w ∈ endFamily n := by
  have hblock : (w (Fin.last n)).val < j ↔ (Fin.last n).val < j := by
    have := (w (Fin.last n)).isLt
    simp only [Fin.val_last]
    omega
  obtain ⟨hswap, heq⟩ := w.swap_mem_stabilizer_and_mul_apply_last (Fin.last n) hblock
  exact ⟨hswap, mem_endFamily_iff.mpr heq⟩

end Equiv.Perm

namespace TauCeti

/-- A permutation preserving the block below `j` can move the last image of `w` to the
endpoint in its block, as in Ding (2025), proof of Theorem 3.21, p. 49. -/
theorem exists_mem_stabilizer_mul_mem_endFamily_union_startFamily {n : ℕ}
    (j : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    ∃ σ ∈ MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j},
      σ * w ∈ (endFamily n : Set (Equiv.Perm (Fin (n + 1)))) ∪ startFamily n := by
  by_cases h : (w (Fin.last n)).val < j
  · obtain ⟨hswap, hstart⟩ := w.swap_mem_stabilizer_and_mul_mem_startFamily h
    exact ⟨_, hswap, Or.inr hstart⟩
  · obtain ⟨hswap, hend⟩ := w.swap_mem_stabilizer_and_mul_mem_endFamily h
    exact ⟨_, hswap, Or.inl hend⟩
end TauCeti
