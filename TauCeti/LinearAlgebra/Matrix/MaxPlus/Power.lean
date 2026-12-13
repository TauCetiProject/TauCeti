/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Cyclicity

/-!
# Critical graphs of max-plus powers

An arc from `i` to `j` is critical for `mpPow A k` if and only if there is a length-`k` walk
of critical arcs of `A` from `i` to `j` (`Matrix.isCriticalArc_mpPow_iff`). Walks use the full
index set, with a length-zero walk at every index, including noncritical ones. Positive powers
preserve the critical nodes. By `Matrix.criticalCyclicity_mpPow_dvd_iff`, the critical cyclicity
of `mpPow A k` divides `p` if and only if that of `A` divides `k * p`. In particular raising
`A` to its critical cyclicity gives critical cyclicity one.

For an irreducible finite-entry pattern, `Matrix.period_mpPattern_dvd_criticalCyclicity` in
`TauCeti.LinearAlgebra.Matrix.MaxPlus.Cyclicity` shows that its period divides this exponent.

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

namespace Matrix

variable {n R : Type*} [Fintype n] [DecidableEq n] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] {A : Matrix n n (WithBot R)} {i j : n} {k : ℕ}

private theorem isCriticalArc_mpPow_iff_of_isGreatest_zero (h0 : IsGreatest A.cycleMeans 0)
    (hk : k ≠ 0) :
    (A.mpPow k).IsCriticalArc i j ↔ 0 < (A.criticalPattern ^ k) i j := by
  have hk0 : IsGreatest (A.mpPow k).cycleMeans 0 := by
    simpa using (A.isGreatest_cycleMeans_mpPow_iff hk 0).mpr h0
  have harc := pow_criticalPattern_apply_pos_iff_exists_mpPow_add_mpPow_nonneg hk0
    (k := 1) (i := i) (j := j)
  rw [pow_one, criticalPattern_apply_pos_iff, mpPow_one] at harc
  rw [harc, pow_criticalPattern_apply_pos_iff_exists_mpPow_add_mpPow_nonneg h0]
  simp_rw [← mpPow_mul]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨k * m, hm⟩
  · rintro ⟨l, hl⟩
    -- After the first k steps, return to i and repeat the entire walk k - 1 times.
    have hloop := hl.trans (A.mpPow_apply_add_mpPow_apply_le k l i j i)
    have hrep := (nsmul_nonneg hloop (k - 1)).trans
      ((A.mpPow (k + l)).nsmul_apply_self_le_mpPow_apply_self (k - 1) i)
    rw [← mpPow_mul] at hrep
    have hlen : k * (k + l - 1) = l + (k + l) * (k - 1) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Nat.succ_add, Nat.succ_sub_one, Nat.succ_mul]
      ring
    refine ⟨k + l - 1, ?_⟩
    rw [hlen]
    have h := add_nonneg hl hrep
    rw [add_assoc] at h
    exact h.trans (add_le_add le_rfl (A.mpPow_apply_add_mpPow_apply_le _ _ j i i))

/-- The critical arcs of a max-plus power are precisely the pairs joined by a walk of
critical arcs of the prescribed length on the full index set. Every index admits a
length-zero walk to itself. See `Matrix.pow_criticalPattern_apply_pos_iff`. -/
@[simp]
theorem isCriticalArc_mpPow_iff :
    (A.mpPow k).IsCriticalArc i j ↔ 0 < (A.criticalPattern ^ k) i j := by
  rcases eq_or_ne k 0 with rfl | hk
  · by_cases hij : i = j <;> simp [hij]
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

/-- A walk of `m` critical arcs of `mpPow A k` exists from `i` to `j` exactly when a walk
of `k * m` critical arcs of `A` does. Both use the full index set, with a length-zero walk
at every index. -/
@[simp]
theorem pow_criticalPattern_mpPow_apply_pos_iff {m : ℕ} :
    0 < ((A.mpPow k).criticalPattern ^ m) i j ↔ 0 < (A.criticalPattern ^ (k * m)) i j := by
  rw [← isCriticalArc_mpPow_iff, ← isCriticalArc_mpPow_iff, mpPow_mul]

/-- The period at a node in the critical graph of `mpPow A k` divides `p` exactly when the
original critical period there divides `k * p`. This includes period zero off the critical graph. -/
@[simp]
theorem period_criticalPattern_mpPow_dvd_iff {p : ℕ} :
    (A.mpPow k).criticalPattern.period i ∣ p ↔ A.criticalPattern.period i ∣ k * p :=
  period_dvd_iff_of_pow_apply_pos_iff A.criticalPattern_apply_nonneg
    fun _ ↦ pow_criticalPattern_mpPow_apply_pos_iff

/-- The critical cyclicity of `mpPow A k` divides `p` if and only if the critical cyclicity
of `A` divides `k * p`. -/
@[simp]
theorem criticalCyclicity_mpPow_dvd_iff {p : ℕ} :
    (A.mpPow k).criticalCyclicity ∣ p ↔ A.criticalCyclicity ∣ k * p := by
  simp only [criticalCyclicity_dvd_iff, period_criticalPattern_mpPow_dvd_iff]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · simp only [isCriticalNode_mpPow_iff hk]

/-- Raising a max-plus matrix to its critical cyclicity gives a matrix of critical
cyclicity one. This is the power used in the reduction to aperiodic critical graphs. -/
@[simp]
theorem criticalCyclicity_mpPow_criticalCyclicity_eq_one (A : Matrix n n (WithBot R)) :
    (A.mpPow A.criticalCyclicity).criticalCyclicity = 1 := by
  apply Nat.dvd_one.mp
  rw [criticalCyclicity_mpPow_dvd_iff, mul_one]

end Matrix
