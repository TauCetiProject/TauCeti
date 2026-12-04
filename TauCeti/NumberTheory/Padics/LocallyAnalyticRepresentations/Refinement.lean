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
The theorem `smul_endFamily_eq_startFamily` identifies the start family as a left coset
of the end family.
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

/-- Left translation by any permutation sending `Fin.last n` to `0` takes
`endFamily` to `startFamily`. -/
@[simp] theorem smul_endFamily_eq_startFamily {n : ℕ} {c : Equiv.Perm (Fin (n + 1))}
    (hc : c (Fin.last n) = 0) :
    c • (↑(endFamily n) : Set (Equiv.Perm (Fin (n + 1)))) = startFamily n := by
  refine Set.ext fun w ↦ ?_
  -- Test membership in the translate by evaluating the inverse translate at `Fin.last n`.
  rw [Set.mem_smul_set_iff_inv_smul_mem, SetLike.mem_coe, mem_endFamily_iff,
    mem_startFamily_iff, smul_eq_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
  rw [c.symm_apply_eq, hc]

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

/-- A permutation preserving the block below `j` can move the last image of `w` to the
endpoint in its block, as in Ding (2025), proof of Theorem 3.21, p. 49. -/
theorem exists_mem_stabilizer_mul_mem_endFamily_union_startFamily {n : ℕ}
    (j : ℕ) (w : Equiv.Perm (Fin (n + 1))) :
    ∃ σ ∈ MulAction.stabilizer (Equiv.Perm (Fin (n + 1))) {x : Fin (n + 1) | x.val < j},
      σ * w ∈ (endFamily n : Set (Equiv.Perm (Fin (n + 1)))) ∪ startFamily n := by
  by_cases h : (w (Fin.last n)).val < j
  · let σ := Equiv.swap (w (Fin.last n)) 0
    have hblock : (w (Fin.last n)).val < j ↔ (0 : Fin (n + 1)).val < j := by
      simp only [Fin.val_zero]
      omega
    have heq : (σ * w) (Fin.last n) = 0 := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact ⟨σ, Equiv.swap_mem_stabilizer.mpr hblock, Or.inr (mem_startFamily_iff.mpr heq)⟩
  · let σ := Equiv.swap (w (Fin.last n)) (Fin.last n)
    have hblock : (w (Fin.last n)).val < j ↔ (Fin.last n).val < j := by
      have := (w (Fin.last n)).isLt
      simp only [Fin.val_last]
      omega
    have heq : (σ * w) (Fin.last n) = Fin.last n := by
      simp only [σ, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact ⟨σ, Equiv.swap_mem_stabilizer.mpr hblock, Or.inl (mem_endFamily_iff.mpr heq)⟩

end TauCeti
