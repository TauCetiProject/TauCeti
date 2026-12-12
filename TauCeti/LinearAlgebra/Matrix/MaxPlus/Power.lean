/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Cyclicity
import Mathlib.Algebra.Group.Fin.Basic

/-!
# Critical graphs of max-plus powers

An arc from `i` to `j` is critical for `mpPow A k` if and only if the critical graph of `A`
contains a walk of length `k` from `i` to `j` (`Matrix.isCriticalArc_mpPow_iff`). Positive powers
preserve the critical nodes. By `Matrix.criticalCyclicity_mpPow_dvd_iff`, the critical cyclicity
of `mpPow A k` divides `p` if and only if that of `A` divides `k * p`. In particular raising
`A` to its critical cyclicity gives critical cyclicity one.

For an irreducible pattern of finite entries, its period divides the critical cyclicity.
Thus the power giving critical cyclicity one also preserves each cyclic class of the pattern.

For a matrix with maximum cycle mean zero, a positive-length walk of critical arcs can be completed
to a closed walk of weight zero. Conversely, each segment of such a closed walk consists of
critical arcs. For `k > 0`, repeating the closed walk `k` times makes its length divisible by `k`
while keeping the initial segment, so it can be read in blocks of length `k`.

## References

* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  Lemma 4.2, p. 7806, Proposition 7.1 and Lemmas 7.2–7.3, pp. 7808–7809.
-/

public section

open Finset Filter

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {A : Matrix n n (WithBot R)} {i j : n} {k : ℕ}

section Normalized

/-- When the maximum cycle mean is zero, an arc is critical exactly when it admits a
return walk making the total weight nonnegative. The return may have length zero. -/
theorem isCriticalArc_iff_exists_mpPow (h0 : IsGreatest A.cycleMeans 0) :
    A.IsCriticalArc i j ↔ ∃ l, 0 ≤ A i j + A.mpPow l j i := by
  constructor
  · intro h
    obtain ⟨l, c, hc, t, rfl, rfl⟩ := isCriticalArc_iff.mp h
    -- Rotate so the chosen arc is the closing arc.
    let w : Fin (l + 1) → n := fun s ↦ c (s + (t + 1))
    have hw : w 0 = c (t + 1) := by simp [w]
    have hl : w (Fin.last l) = c t := by
      simp [w, add_comm t, ← add_assoc, Fin.last_add_one]
    have hwt : A.cycleWeight w = 0 :=
      (A.cycleWeight_comp_add_right c _).trans
        ((isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mp hc)
    rw [cycleWeight_eq_walkWeight, walkWeight_snoc, hw, hl, add_comm] at hwt
    refine ⟨l, hwt.ge.trans (add_le_add le_rfl ?_)⟩
    rw [mpPow_apply]
    exact Finset.le_sup (by simp [hw, hl])
  · rintro ⟨l, h⟩
    rw [mpPow_apply, WithBot.add_finset_sup,
      Finset.le_sup_iff (by simp : (⊥ : WithBot R) < 0)] at h
    obtain ⟨w, hw, hw'⟩ := h
    obtain ⟨-, rfl, rfl⟩ := mem_filter.mp hw
    refine isCriticalArc_iff.mpr ⟨l, w, ?_, Fin.last l, rfl, by rw [Fin.last_add_one]⟩
    rw [isCriticalCycle_iff_cycleWeight_eq_zero h0]
    refine le_antisymm ((A.cycleWeight_le_mpPow_apply_self w).trans
      (mpPow_succ_apply_self_nonpos h0.2 _ _)) ?_
    rwa [cycleWeight_eq_walkWeight, walkWeight_snoc, add_comm]

/-- When the maximum cycle mean is zero, a walk of length `k` from `i` to `j` in the critical
graph exists exactly when the maximum weight for that length and some return weight sum to
a nonnegative number. Both lengths may be zero. -/
theorem pow_criticalPattern_apply_pos_iff_exists_mpPow (h0 : IsGreatest A.cycleMeans 0) :
    0 < (A.criticalPattern ^ k) i j ↔ ∃ l, 0 ≤ A.mpPow k i j + A.mpPow l j i := by
  have hnn := A.criticalPattern_apply_nonneg
  induction k generalizing j with
  | zero =>
    by_cases hij : i = j
    · subst j
      exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ by simp⟩
    · simp [hij, one_apply_ne hij]
  | succ k ih =>
    rw [pow_succ]
    constructor
    · intro h
      rw [Matrix.mul_apply] at h
      obtain ⟨u, -, hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero h.ne'
      obtain ⟨l, hl⟩ := ih.mp ((pow_apply_nonneg hnn k i u).lt_of_ne' (left_ne_zero_of_mul hu))
      obtain ⟨m, hm⟩ := (isCriticalArc_iff_exists_mpPow h0).mp
        (criticalPattern_apply_pos_iff.mp ((hnn u j).lt_of_ne' (right_ne_zero_of_mul hu)))
      -- Close the last arc first, then follow the return from the prefix.
      refine ⟨m + l, ?_⟩
      have hsum := add_nonneg hl hm
      rw [add_add_add_comm, add_comm (A.mpPow l u i)] at hsum
      rw [mpPow_succ, mpPow_add, mpMul_apply, mpMul_apply]
      exact hsum.trans (add_le_add (le_sup_of_le (mem_univ u) le_rfl)
        (le_sup_of_le (mem_univ u) le_rfl))
    · rintro ⟨l, hl⟩
      rw [mpPow_succ, mpMul_apply, WithBot.finset_sup_add,
        Finset.le_sup_iff (by simp : (⊥ : WithBot R) < 0)] at hl
      obtain ⟨u, -, hu⟩ := hl
      refine mul_apply_pos_of_pos (pow_apply_nonneg hnn k) hnn (j := u)
        (ih.mpr ⟨l + 1, ?_⟩) (criticalPattern_apply_pos_iff.mpr
          ((isCriticalArc_iff_exists_mpPow h0).mpr ⟨l + k, ?_⟩))
      · rw [add_assoc] at hu
        rw [mpPow_succ', mpMul_apply]
        exact hu.trans (add_le_add le_rfl (le_sup_of_le (mem_univ j) le_rfl))
      · rw [add_comm, ← add_assoc] at hu
        rw [mpPow_add, mpMul_apply, add_comm]
        exact hu.trans (add_le_add (le_sup_of_le (mem_univ i) le_rfl) le_rfl)

private theorem isCriticalArc_mpPow_iff_of_isGreatest_zero (h0 : IsGreatest A.cycleMeans 0)
    (hk : k ≠ 0) :
    (A.mpPow k).IsCriticalArc i j ↔ 0 < (A.criticalPattern ^ k) i j := by
  have hk0 : IsGreatest (A.mpPow k).cycleMeans 0 := by
    simpa using (A.isGreatest_cycleMeans_mpPow_iff hk 0).mpr h0
  rw [isCriticalArc_iff_exists_mpPow hk0, pow_criticalPattern_apply_pos_iff_exists_mpPow h0]
  simp_rw [← mpPow_mul]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨k * m, hm⟩
  · rintro ⟨l, hl⟩
    -- After the first k steps, return to i and repeat the entire walk k - 1 times.
    have hloop : 0 ≤ A.mpPow (k + l) i i := by
      rw [mpPow_add, mpMul_apply]
      exact le_sup_of_le (mem_univ j) hl
    have hrep := (nsmul_nonneg hloop (k - 1)).trans
      ((A.mpPow (k + l)).nsmul_apply_self_le_mpPow_apply_self (k - 1) i)
    rw [← mpPow_mul] at hrep
    have hlen : k * (k + l - 1) = l + (k + l) * (k - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_add, Nat.succ_sub_one, Nat.succ_mul]
      ring
    refine ⟨k + l - 1, ?_⟩
    rw [hlen, mpPow_add, mpMul_apply]
    have h := add_nonneg hl hrep
    rw [add_assoc] at h
    exact h.trans (add_le_add le_rfl (le_sup_of_le (mem_univ i) le_rfl))

end Normalized

/-- The critical arcs of a max-plus power are precisely the pairs joined by a
walk of the prescribed length in the critical graph of the original matrix.
See `Matrix.pow_criticalPattern_apply_pos_iff` for the walk description. -/
theorem isCriticalArc_mpPow_iff :
    (A.mpPow k).IsCriticalArc i j ↔ 0 < (A.criticalPattern ^ k) i j := by
  rcases eq_or_ne k 0 with rfl | hk
  · -- At length zero both graphs consist of the diagonal loops.
    have h0 : IsGreatest (A.mpPow 0).cycleMeans 0 := by
      refine ⟨mem_cycleMeans_of_apply_self_eq (i := i) (by simp),
        (A.mpPow 0).mem_upperBounds_cycleMeans_of_mpPow_apply_self_le fun l u ↦ ?_⟩
      rw [← mpPow_mul]
      simp
    rw [isCriticalArc_iff_exists_mpPow h0]
    simp_rw [← mpPow_mul]
    by_cases hij : i = j <;> simp [hij]
  by_cases h : A.cycleMeans.Nonempty
  · obtain ⟨μ, hμ, -⟩ := A.exists_isGreatest_cycleMeans h
    simpa only [mpPow_map_add, ← WithBot.coe_nsmul, isCriticalArc_map_add_iff,
      criticalPattern_map_add] using
      (isCriticalArc_mpPow_iff_of_isGreatest_zero (i := i) (j := j)
        (isGreatest_cycleMeans_map_add_neg hμ) hk)
  -- Without a finite closed walk, neither matrix has a critical arc.
  constructor
  · intro ha
    obtain ⟨_, _, hc, -⟩ := isCriticalArc_iff.mp ha
    obtain ⟨ν, hν, -⟩ := hc.exists_isGreatest_cycleMeans
    exact (h ((A.cycleMeans_mpPow_nonempty_iff hk).mp ⟨ν, hν.1⟩)).elim
  · intro hp
    obtain ⟨w, -, -, hw⟩ := pow_criticalPattern_apply_pos_iff.mp hp
    obtain ⟨_, _, hc, -⟩ := isCriticalArc_iff.mp (hw ⟨0, Nat.pos_of_ne_zero hk⟩)
    obtain ⟨μ, hμ, -⟩ := hc.exists_isGreatest_cycleMeans
    exact (h ⟨μ, hμ.1⟩).elim

/-- Positive max-plus powers preserve the critical nodes, including for reducible matrices. -/
@[simp]
theorem isCriticalNode_mpPow_iff (hk : k ≠ 0) :
    (A.mpPow k).IsCriticalNode i ↔ A.IsCriticalNode i := by
  rw [isCriticalNode_iff]
  simp_rw [isCriticalArc_mpPow_iff]
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨w, rfl, -, hw⟩ := pow_criticalPattern_apply_pos_iff.mp hj
    exact isCriticalNode_iff.mpr ⟨_, by simpa using hw ⟨0, Nat.pos_of_ne_zero hk⟩⟩
  · intro hi
    -- A critical arc always leads to another critical node.
    clear hk
    induction k generalizing i with
    | zero => exact ⟨i, by simp⟩
    | succ k ih =>
      obtain ⟨u, hu⟩ := isCriticalNode_iff.mp hi
      obtain ⟨j, hj⟩ := ih (isCriticalNode_iff_exists_isCriticalArc.mpr ⟨i, hu⟩)
      refine ⟨j, ?_⟩
      rw [pow_succ']
      have hnn := A.criticalPattern_apply_nonneg
      exact mul_apply_pos_of_pos hnn (pow_apply_nonneg hnn k)
        (criticalPattern_apply_pos_iff.mpr hu) hj

/-- There is a walk of length `m` from `i` to `j` in the critical graph of `mpPow A k` exactly
when there is one of length `k * m` with the same endpoints in the critical graph of `A`. -/
theorem pow_criticalPattern_mpPow_apply_pos_iff {m : ℕ} :
    0 < ((A.mpPow k).criticalPattern ^ m) i j ↔ 0 < (A.criticalPattern ^ (k * m)) i j := by
  rw [← isCriticalArc_mpPow_iff, ← isCriticalArc_mpPow_iff, mpPow_mul]

/-- The period at a node in the critical graph of `mpPow A k` divides `p` exactly when the
original critical period there divides `k * p`. This includes period zero off the critical graph. -/
theorem period_criticalPattern_mpPow_dvd_iff {p : ℕ} :
    (A.mpPow k).criticalPattern.period i ∣ p ↔ A.criticalPattern.period i ∣ k * p := by
  let d := A.criticalPattern.period i
  let e := (A.mpPow k).criticalPattern.period i
  constructor
  · intro hp
    -- Two consecutive large multiples of e lift to returns of lengths differing by k * e.
    obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_pos_pow_period_mul_apply_self
      ((A.mpPow k).criticalPattern_apply_nonneg) i)
    have hd (m : ℕ) (hm : N ≤ m) : d ∣ k * (e * m) :=
      period_dvd_of_pow_apply_pos (pow_criticalPattern_mpPow_apply_pos_iff.mp (hN m hm))
    have h := hd (N + 1) N.le_succ
    rw [Nat.mul_succ, Nat.mul_add] at h
    exact ((Nat.dvd_add_right (hd N le_rfl)).mp h).trans (Nat.mul_dvd_mul_left k hp)
  · rintro ⟨q, hq⟩
    -- For positive k, d * N and d * N + p lift to sufficiently large multiples of d.
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_pos_pow_period_mul_apply_self (A.criticalPattern_apply_nonneg) i)
    have he (m t : ℕ) (ht : N ≤ t) (h : k * m = d * t) : e ∣ m := by
      apply period_dvd_of_pow_apply_pos
      rw [pow_criticalPattern_mpPow_apply_pos_iff, h]
      exact hN t ht
    rcases k.eq_zero_or_pos with rfl | hk
    · apply period_dvd_of_pow_apply_pos
      rw [pow_criticalPattern_mpPow_apply_pos_iff]
      simp
    have hN' := Nat.le_mul_of_pos_left N hk
    apply (Nat.dvd_add_right (he (d * N) (k * N) hN' (mul_left_comm ..))).mp
    apply he _ (k * N + q) (by omega)
    rw [Nat.mul_add, hq, Nat.mul_add, mul_left_comm k d]

/-- The critical cyclicity of `mpPow A k` divides `p` if and only if the critical cyclicity
of `A` divides `k * p`. -/
theorem criticalCyclicity_mpPow_dvd_iff {p : ℕ} :
    (A.mpPow k).criticalCyclicity ∣ p ↔ A.criticalCyclicity ∣ k * p := by
  simp only [criticalCyclicity_dvd_iff, period_criticalPattern_mpPow_dvd_iff]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [isCriticalNode_mpPow_iff hk]

/-- Raising a max-plus matrix to its critical cyclicity gives a matrix of critical
cyclicity one. This is the power used in the reduction to aperiodic critical graphs. -/
@[simp]
theorem criticalCyclicity_mpPow_criticalCyclicity (A : Matrix n n (WithBot R)) :
    (A.mpPow A.criticalCyclicity).criticalCyclicity = 1 := by
  apply Nat.dvd_one.mp
  rw [criticalCyclicity_mpPow_dvd_iff, mul_one]

/-- For an irreducible pattern of finite entries, its period divides the critical cyclicity.
Thus the exponent in `Matrix.criticalCyclicity_mpPow_criticalCyclicity` is a multiple of
the common period of the pattern. -/
theorem period_mpPattern_dvd_criticalCyclicity (hA : A.mpPattern.IsIrreducible) (i : n) :
    A.mpPattern.period i ∣ A.criticalCyclicity := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨μ, hμ, -⟩ := A.exists_isGreatest_cycleMeans (cycleMeans_nonempty_of_isIrreducible hA)
  -- Choose a critical node using a closed walk of maximum mean.
  have h0 := isGreatest_cycleMeans_map_add_neg hμ
  obtain ⟨l, c, hc⟩ := (mem_cycleMeans_iff _ _).mp h0.1
  have hi : A.IsCriticalNode (c 0) := by
    rw [← isCriticalNode_map_add_iff (-μ), isCriticalNode_iff_exists_isCriticalCycle]
    exact ⟨l, c, (isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mpr (by simpa using hc), 0, rfl⟩
  rw [period_eq_period_of_isIrreducible hA i (c 0)]
  refine dvd_trans ?_ (period_criticalPattern_dvd_criticalCyclicity hi)
  -- Every critical return of length k gives a finite diagonal entry in the k-th power.
  refine dvd_period_iff_forall_mem_returnLengths.mpr fun k hk ↦ ?_
  exact period_dvd_of_pow_apply_pos ((A.mpPow_ne_bot_iff_pow_mpPattern_pos k _ _).mp
    (isCriticalArc_mpPow_iff.mpr (mem_returnLengths.mp hk).2).apply_ne_bot)

end Matrix
