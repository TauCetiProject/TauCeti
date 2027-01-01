/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Int.Order.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
import Mathlib.Order.Prod.Lex.Basic

/-!
# The descent vector of a permutation

The descent vector of a permutation `w` of `0, …, n` is the nonincreasing integer vector that starts
with `0` and drops by `1` from `k` to `k + 1` exactly at the descents of `w`, the `k` with
`w (k + 1) < w k`. So it is not constant on the inversions of `w`. Every other nonincreasing integer
vector with this property remains nonincreasing after subtraction of the descent vector.

In terms of root systems, the differences of consecutive entries of the descent vector of `w⁻¹` are
the values of the simple roots of `GL_(n+1)` on the sum of the fundamental coweights of the left
descents of `w`.

## Main definitions

* `Equiv.Perm.descentVector`: the descent vector.

## Main results

* `Equiv.Perm.antitone_descentVector` and `Equiv.Perm.descentVector_ne`: the descent vector of `w`
  is nonincreasing, and not constant on the inversions of `w`.
* `Equiv.Perm.descentVector_sub_le`: the descent vector drops by at most `1` in each step.
* `Equiv.Perm.antitone_sub_descentVector` and `Equiv.Perm.sub_descentVector_ne`: subtraction of the
  descent vector from a nonincreasing vector.
-/

public section

namespace Equiv.Perm

variable {n : ℕ} (w : Perm (Fin (n + 1)))

/-- **The descent vector of `w`**: the nonincreasing vector that starts with `0` and drops by `1`
from `k` to `k + 1` exactly when `w (k + 1) < w k`. -/
def descentVector : Fin (n + 1) → ℤ :=
  Fin.partialSum fun k : Fin n ↦ if w k.succ < w k.castSucc then -1 else 0

/-- The descent vector starts with `0`. -/
@[simp]
theorem descentVector_zero : w.descentVector 0 = 0 :=
  Fin.partialSum_zero _

/-- The descent vector of `w` drops by `1` at the descents of `w`. -/
theorem descentVector_succ (k : Fin n) : w.descentVector k.succ =
    w.descentVector k.castSucc + if w k.succ < w k.castSucc then -1 else 0 :=
  Fin.partialSum_succ _ _

private theorem strictMono_descentVector : StrictMono fun j ↦ toLex (-w.descentVector j, w j) := by
  refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
  have hne := w.injective.ne k.castSucc_lt_succ.ne
  rw [Prod.Lex.toLex_lt_toLex, descentVector_succ]
  split_ifs with h
  · exact .inl (by simp)
  · exact .inr ⟨by simp, (not_lt.1 h).lt_of_ne hne⟩

/-- The descent vector is nonincreasing. -/
theorem antitone_descentVector : Antitone w.descentVector :=
  antitone_iff_forall_lt.2 fun i j hij ↦ by
    have := Prod.Lex.toLex_lt_toLex.1 (w.strictMono_descentVector hij)
    omega

/-- The descent vector drops by at most `1` in each step, so by at most `j - i` from `i` to `j`. -/
theorem descentVector_sub_le {i j : Fin (n + 1)} (hij : i ≤ j) :
    w.descentVector i - w.descentVector j ≤ j - i := by
  have h : Monotone fun k : Fin (n + 1) ↦ w.descentVector k + k := by
    refine Fin.monotone_iff_le_succ.2 fun k ↦ ?_
    simp only [descentVector_succ, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    split_ifs <;> omega
  have := h hij
  dsimp only at this
  omega

/-- For the descent vector `r` of `w`, the sum of the first `m` entries of `i ↦ r i - r (n - i)` is
at most `m (n + 1 - m)`, the sum of the first `m` entries of `(n, n - 2, …, -n)`. -/
theorem prefixSum_descentVector_sub_rev_le {m : ℕ} (hm : m ≤ n + 1) :
    TauCeti.prefixSum m (fun i ↦ w.descentVector i - w.descentVector i.rev) ≤
      m * (n + 1 - m) := by
  rw [TauCeti.prefixSum_eq_sum_castLE hm, Finset.sum_sub_distrib,
    ← Equiv.sum_comp Fin.revPerm fun j : Fin m ↦ w.descentVector (j.castLE hm).rev,
    ← Finset.sum_sub_distrib]
  refine (Finset.sum_le_card_nsmul _ _ (n + 1 - m : ℤ) fun j _ ↦ ?_).trans_eq (by simp)
  -- the difference of the two indices is `n + 1 - m`
  refine (w.descentVector_sub_le (Fin.le_def.2 ?_)).trans_eq ?_ <;>
    simp only [Fin.revPerm_apply, Fin.val_rev, Fin.val_castLE] <;> omega

/-- The descent vector of the identity is zero. -/
@[simp]
theorem descentVector_one : (1 : Perm (Fin (n + 1))).descentVector = 0 := by
  ext i
  induction i using Fin.induction with
  | zero => simp
  | succ k ih => simp [descentVector_succ, ih, k.castSucc_lt_succ.not_gt]

variable {w}

/-- The descent vector of `w` is not constant on the inversions of `w`. -/
theorem descentVector_ne {i j : Fin (n + 1)} (hij : i < j) (h : w j < w i) :
    w.descentVector i ≠ w.descentVector j := fun h' ↦ by
  have := Prod.Lex.toLex_lt_toLex.1 (w.strictMono_descentVector hij)
  dsimp only at this
  omega

/-- If `λ` is nonincreasing and not constant on the inversions of `w`, then the difference of `λ`
and the descent vector of `w` is nonincreasing. -/
theorem antitone_sub_descentVector {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam)
    (hw : ∀ i j, i < j → w j < w i → lam i ≠ lam j) : Antitone (lam - w.descentVector) :=
  Fin.antitone_iff_succ_le.2 fun k ↦ by
    have hle := hlam k.castSucc_lt_succ.le
    have hw := hw _ _ k.castSucc_lt_succ
    rw [Pi.sub_apply, Pi.sub_apply, descentVector_succ]
    split_ifs with h
    · have := hw h
      omega
    · omega

section Sub

variable {x : Perm (Fin (n + 1))} {lam : Fin (n + 1) → ℤ} (hlam : Antitone lam)
  (hw : ∀ i j, i < j → w j < w i → lam i ≠ lam j)
  (hx : ∀ i j, i < j → x i < x j → (if w j < w i then 2 else 1) ≤ lam i - lam j)

include hlam hw hx

private theorem strictMono_descentVector_sub :
    StrictMono fun j ↦ toLex (w.descentVector j - lam j, OrderDual.toDual (x j)) := by
  refine Fin.strictMono_iff_lt_succ.2 fun k ↦ ?_
  have hk := k.castSucc_lt_succ
  have hne := x.injective.ne hk.ne
  have hle := hlam hk.le
  have hw := hw _ _ hk
  have hx := hx _ _ hk
  simp only [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual, descentVector_succ]
  split_ifs at hx ⊢ with h
  · have := hw h
    omega
  · omega

/-- Let `λ` be nonincreasing and not constant on the inversions of `w`. If for all `i < j` with
`x i < x j` the difference `λ i - λ j` is at least `1`, and at least `2` if `(i, j)` is an inversion
of `w`, then the difference of `λ` and the descent vector of `w` is not constant on the pairs whose
order `x` preserves. -/
theorem sub_descentVector_ne {i j : Fin (n + 1)} (hij : i < j) (h : x i < x j) :
    (lam - w.descentVector) i ≠ (lam - w.descentVector) j := fun h' ↦ by
  have := Prod.Lex.toLex_lt_toLex.1 (strictMono_descentVector_sub hlam hw hx hij)
  simp only [OrderDual.toDual_lt_toDual, Pi.sub_apply] at this h'
  omega

end Sub

end Equiv.Perm
