/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GCDMonoid.Finset
public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Critical

/-!
# Critical cyclicity of a max-plus matrix

The critical graph has a real `0/1` adjacency matrix, `Matrix.criticalPattern`. Its positive
return lengths at an index are the lengths of the closed walks of critical arcs based at that
index. The period is positive precisely at the critical nodes and is constant on each strongly
connected component. The least common multiple of the periods at the critical nodes is
`Matrix.criticalCyclicity`. Thus taking the least common multiple over nodes computes the same
invariant as taking it over the strongly connected components of the critical graph.

For a matrix of maximum cycle mean zero, the return lengths in the critical pattern are exactly
the positive exponents at which the corresponding max-plus diagonal entry is zero.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Definition 3.94.
* J. van der Woude and G. J. Olsder, *On a proof of the general version of the spectral theorem
  in max-plus algebra*, Proceedings of the 44th IEEE Conference on Decision and Control and the
  European Control Conference, 2005, §IV.B.
-/

public section

namespace Matrix

variable {n R : Type*}

section Pattern

variable [AddCommMonoid R] [LE R] {A : Matrix n n (WithBot R)}

open Classical in
/-- The real adjacency matrix of the critical graph: the entry at a critical arc is `1`,
and every other entry is `0`. -/
noncomputable def criticalPattern (A : Matrix n n (WithBot R)) : Matrix n n ℝ :=
  of fun i j ↦ if A.IsCriticalArc i j then 1 else 0

open Classical in
/-- The entry of the critical pattern at an ordered pair of indices. -/
theorem criticalPattern_apply (A : Matrix n n (WithBot R)) (i j : n) :
    A.criticalPattern i j = if A.IsCriticalArc i j then 1 else 0 :=
  (rfl)

/-- All entries of the critical pattern are nonnegative. -/
theorem criticalPattern_apply_nonneg (A : Matrix n n (WithBot R)) (i j : n) :
    0 ≤ A.criticalPattern i j := by
  classical
  rw [criticalPattern_apply]
  split_ifs <;> simp

/-- A positive entry of the critical pattern is exactly a critical arc. -/
@[simp]
theorem criticalPattern_apply_pos_iff {i j : n} :
    0 < A.criticalPattern i j ↔ A.IsCriticalArc i j := by
  classical
  rw [criticalPattern_apply]
  split_ifs <;> simp_all

variable [Fintype n] [DecidableEq n]

/-- A power of the critical pattern is positive at `(i, j)` exactly when there is a walk
from `i` to `j` of that length using critical arcs. -/
theorem pow_criticalPattern_apply_pos_iff_exists_walk (A : Matrix n n (WithBot R))
    (k : ℕ) (i j : n) :
    0 < (A.criticalPattern ^ k) i j ↔ ∃ w : Fin (k + 1) → n, w 0 = i ∧ w (Fin.last k) = j ∧
      ∀ t : Fin k, A.IsCriticalArc (w t.castSucc) (w t.succ) := by
  classical
  -- Give the critical arcs weight zero so that the existing max-plus walk formula applies
  -- using only the support of the auxiliary matrix.
  let B : Matrix n n (WithBot ℕ) := of fun u v ↦ if A.IsCriticalArc u v then 0 else ⊥
  have hB (u v : n) : B u v ≠ ⊥ ↔ A.IsCriticalArc u v := by
    by_cases h : A.IsCriticalArc u v <;> simp [B, h]
  have hpattern : B.mpPattern = A.criticalPattern := by
    ext u v
    by_cases h : A.IsCriticalArc u v <;> simp [criticalPattern_apply, B, h]
  rw [← hpattern, ← mpPow_ne_bot_iff_pow_mpPattern_pos, mpPow_ne_bot_iff_exists_walk]
  simp only [hB]

/-- The positive return lengths in the critical pattern are exactly the lengths of the
cyclic words starting at `i` whose arcs are all critical. -/
theorem succ_mem_returnLengths_criticalPattern_iff (A : Matrix n n (WithBot R))
    (k : ℕ) (i : n) :
    k + 1 ∈ A.criticalPattern.returnLengths i ↔
      ∃ c : Fin (k + 1) → n, c 0 = i ∧ ∀ t, A.IsCriticalArc (c t) (c (t + 1)) := by
  simp only [mem_returnLengths, Nat.succ_pos, true_and,
    pow_criticalPattern_apply_pos_iff_exists_walk]
  constructor
  · rintro ⟨w, hfirst, hlast, hw⟩
    refine ⟨Fin.init w, by simpa [Fin.init_def] using hfirst, fun t ↦ ?_⟩
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · simpa only [Fin.init_def, Fin.last_add_one, Fin.castSucc_zero, Fin.succ_last, hfirst, hlast]
        using hw (Fin.last k)
    · simpa only [Fin.init_def, Fin.coeSucc_eq_succ, Fin.succ_castSucc] using hw s.castSucc
  · rintro ⟨c, hc, harc⟩
    refine ⟨Fin.snoc c (c 0), by simp [hc], by simp [hc], fun t ↦ ?_⟩
    refine Fin.lastCases ?_ (fun s ↦ ?_) t
    · simpa only [Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Fin.last_add_one]
        using harc (Fin.last k)
    · simpa only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.coeSucc_eq_succ] using harc s.castSucc

/-- An index has positive period in the critical pattern precisely when it is critical. -/
@[simp]
theorem period_criticalPattern_pos_iff {i : n} :
    0 < A.criticalPattern.period i ↔ A.IsCriticalNode i := by
  rw [period_pos_iff]
  constructor
  · rintro ⟨_ | k, hk⟩
    · exact (Nat.lt_irrefl 0 (mem_returnLengths.mp hk).1).elim
    · obtain ⟨c, hc, harc⟩ := (A.succ_mem_returnLengths_criticalPattern_iff k i).mp hk
      exact isCriticalNode_iff.mpr ⟨c (0 + 1), hc ▸ harc 0⟩
  · intro hi
    obtain ⟨k, c, hc, t, rfl⟩ := isCriticalNode_iff_exists_isCriticalCycle.mp hi
    refine ⟨k + 1, (A.succ_mem_returnLengths_criticalPattern_iff k _).mpr
      ⟨fun s ↦ c (s + t), by simp, fun s ↦ ?_⟩⟩
    have harc : A.IsCriticalArc (c (s + t)) (c (s + t + 1)) :=
      isCriticalArc_iff.mpr ⟨k, c, hc, s + t, rfl, rfl⟩
    simpa only [add_right_comm s t 1] using harc

/-- A critical arc `i → j` admits a return walk from `j` to `i` made of critical arcs.
This walk may have length zero if the arc is a loop. -/
theorem IsCriticalArc.exists_pow_criticalPattern_apply_pos_reverse {i j : n}
    (h : A.IsCriticalArc i j) : ∃ k : ℕ, 0 < (A.criticalPattern ^ k) j i := by
  obtain ⟨k, c, hc, t, rfl, rfl⟩ := isCriticalArc_iff.mp h
  refine ⟨k, (A.pow_criticalPattern_apply_pos_iff_exists_walk _ _ _).mpr
    ⟨fun s ↦ c (s + (t + 1)), by simp, ?_, fun s ↦ ?_⟩⟩
  · simp only [add_left_comm (Fin.last k) t 1, Fin.last_add_one, add_zero]
  · refine isCriticalArc_iff.mpr ⟨k, c, hc, s.castSucc + (t + 1), rfl, ?_⟩
    simpa only [Fin.coeSucc_eq_succ] using congrArg c (add_right_comm s.castSucc (t + 1) 1)

/-- The periods in the critical pattern agree along a walk of critical arcs. In particular
the period is constant on each strongly connected component of the critical graph. -/
theorem period_criticalPattern_eq_of_reflTransGen {i j : n}
    (h : Relation.ReflTransGen A.IsCriticalArc i j) :
    A.criticalPattern.period i = A.criticalPattern.period j := by
  induction h with
  | refl => rfl
  | tail _ harc ih =>
    obtain ⟨k, hk⟩ := harc.exists_pow_criticalPattern_apply_pos_reverse
    exact ih.trans (period_eq_period_of_pow_pos (a := 1) A.criticalPattern_apply_nonneg
      (by simpa only [pow_one, criticalPattern_apply_pos_iff] using harc) hk)

end Pattern

section Cyclicity

variable [AddCommMonoid R] [LE R] [Fintype n] [DecidableEq n]
variable {A : Matrix n n (WithBot R)}

open Classical in
/-- The critical cyclicity is the least common multiple of the periods of the critical nodes
in the critical pattern. The least common multiple over the empty set is `1`. -/
noncomputable def criticalCyclicity (A : Matrix n n (WithBot R)) : ℕ :=
  (Finset.univ.filter A.IsCriticalNode).lcm A.criticalPattern.period

open Classical in
/-- The defining formula for the critical cyclicity as a least common multiple. -/
theorem criticalCyclicity_def (A : Matrix n n (WithBot R)) :
    A.criticalCyclicity = (Finset.univ.filter A.IsCriticalNode).lcm A.criticalPattern.period :=
  (rfl)

/-- The critical cyclicity divides a number exactly when each critical node's period does. -/
theorem criticalCyclicity_dvd_iff {p : ℕ} :
    A.criticalCyclicity ∣ p ↔ ∀ i, A.IsCriticalNode i → A.criticalPattern.period i ∣ p := by
  classical
  simp [criticalCyclicity_def, Finset.lcm_dvd_iff]

/-- The period at a critical node divides the critical cyclicity. -/
theorem period_criticalPattern_dvd_criticalCyclicity {i : n} (hi : A.IsCriticalNode i) :
    A.criticalPattern.period i ∣ A.criticalCyclicity :=
  criticalCyclicity_dvd_iff.mp dvd_rfl i hi

/-- The critical cyclicity is positive, even when there are no critical nodes. -/
theorem criticalCyclicity_pos (A : Matrix n n (WithBot R)) : 0 < A.criticalCyclicity := by
  classical
  rw [Nat.pos_iff_ne_zero, criticalCyclicity_def, Finset.lcm_ne_zero_iff]
  intro i hi
  exact (period_criticalPattern_pos_iff.mpr (Finset.mem_filter.mp hi).2).ne'

/-- A matrix without critical nodes has critical cyclicity one. -/
theorem criticalCyclicity_eq_one_of_forall_not_isCriticalNode (h : ∀ i, ¬ A.IsCriticalNode i) :
    A.criticalCyclicity = 1 := by
  exact Nat.dvd_one.mp (criticalCyclicity_dvd_iff.mpr fun i hi ↦ (h i hi).elim)

/-- The critical cyclicity is one exactly when each critical node has period one. -/
theorem criticalCyclicity_eq_one_iff :
    A.criticalCyclicity = 1 ↔ ∀ i, A.IsCriticalNode i → A.criticalPattern.period i = 1 := by
  simpa only [Nat.dvd_one] using (criticalCyclicity_dvd_iff (A := A) (p := 1))

end Cyclicity

section Translate

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
variable {A : Matrix n n (WithBot R)}

/-- Adding a finite constant to the entries preserves the critical pattern. -/
@[simp]
theorem criticalPattern_map_add (a : R) :
    (A.map (· + (a : WithBot R))).criticalPattern = A.criticalPattern := by
  classical
  ext i j
  simp [criticalPattern_apply]

/-- Adding a finite constant to the entries preserves the critical cyclicity. -/
@[simp]
theorem criticalCyclicity_map_add [Fintype n] [DecidableEq n] (a : R) :
    (A.map (· + (a : WithBot R))).criticalCyclicity = A.criticalCyclicity := by
  classical
  simp [criticalCyclicity_def]

end Translate

section Normalized

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype n] [DecidableEq n]
variable {A : Matrix n n (WithBot R)}

/-- For maximum cycle mean zero, a positive exponent is a critical return length at `i`
if and only if that max-plus power has diagonal entry zero at `i`. -/
theorem succ_mem_returnLengths_criticalPattern_iff_mpPow_apply_self_eq_zero
    (h0 : IsGreatest A.cycleMeans 0) (k : ℕ) (i : n) :
    k + 1 ∈ A.criticalPattern.returnLengths i ↔ A.mpPow (k + 1) i i = 0 := by
  rw [A.succ_mem_returnLengths_criticalPattern_iff]
  constructor
  · rintro ⟨c, rfl, hc⟩
    refine le_antisymm (mpPow_succ_apply_self_nonpos h0.2 k _) ?_
    simpa only [cycleWeight_eq_zero_of_isCriticalArc h0 c hc] using
      A.cycleWeight_le_mpPow_apply_self c
  · intro hi
    obtain ⟨c, hc, hw⟩ := A.exists_cycleWeight_eq_mpPow_apply_self k i
    have hcrit := (isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mpr (hw.trans hi)
    exact ⟨c, hc, fun t ↦ isCriticalArc_iff.mpr ⟨k, c, hcrit, t, rfl, rfl⟩⟩

open Filter in
/-- At maximum cycle mean zero, all sufficiently large multiples of a critical node's period
give max-plus powers with diagonal entry zero there. At an index of period zero, the power
in the conclusion is the max-plus identity. -/
theorem eventually_mpPow_period_mul_apply_self_eq_zero
    (h0 : IsGreatest A.cycleMeans 0) (i : n) :
    ∀ᶠ m in atTop, A.mpPow (A.criticalPattern.period i * m) i i = 0 := by
  rcases (A.criticalPattern.period i).eq_zero_or_pos with hz | hperiod
  · simp [hz]
  filter_upwards [eventually_pos_pow_period_mul_apply_self A.criticalPattern_apply_nonneg i,
    eventually_gt_atTop 0] with m hreturn hm
  have hpos := Nat.mul_pos hperiod hm
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  rw [hk] at hreturn ⊢
  exact (succ_mem_returnLengths_criticalPattern_iff_mpPow_apply_self_eq_zero h0 k i).mp
    (mem_returnLengths.mpr ⟨Nat.succ_pos _, hreturn⟩)

end Normalized

end Matrix
