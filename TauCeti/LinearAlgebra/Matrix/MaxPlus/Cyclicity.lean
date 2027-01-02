/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Irreducible.Period
public import TauCeti.LinearAlgebra.Matrix.MaxPlus.Critical
import Mathlib.Algebra.Group.Fin.Basic
import TauCeti.LinearAlgebra.Matrix.Communication

/-!
# The critical cyclicity of a max-plus matrix

The critical pattern `Matrix.criticalPattern A` of a square max-plus matrix `A` is the real `0/1`
matrix of its critical arcs. Its powers record the walks of the critical graph, so the period of a
critical node `i` in the critical pattern is the gcd of the lengths of the closed walks of critical
arcs through `i`. That period is positive, and it is the same for two nodes joined by a walk of
critical arcs: every critical arc lies on a critical closed walk, so such nodes are joined both
ways. The critical cyclicity `Matrix.criticalCyclicity A` is the lcm of these periods over the
critical nodes, which is `1` when there is no critical node.

The critical cyclicity divides every eventual period of the powers: if
`mpPow A (k + p) = p • μ + mpPow A k` entrywise for all large `k`, then `criticalCyclicity A ∣ p`.
No irreducibility is needed, since only the diagonal entries at the critical nodes are used.
After normalizing the maximum cycle mean to `0`, the powers at a critical node `i` vanish on the
diagonal along all large multiples of the period `ρ` of `i`, which forces `μ = 0`; then a closed
walk at `i` of length `ρ * m + p` and weight `0` exists, it is critical, its arcs are critical, and
so `ρ ∣ ρ * m + p`.

## Main definitions

* `Matrix.criticalPattern A`: the real matrix with `1` at the critical arcs of `A` and `0`
  elsewhere.
* `Matrix.criticalCyclicity A`: the lcm over the critical nodes `i` of
  `(criticalPattern A).period i`.

## Main statements

* `Matrix.succ_mem_returnLengths_criticalPattern_iff`: the return lengths of a node in the
  critical pattern are the lengths of the closed walks of critical arcs through it.
* `Matrix.period_criticalPattern_pos`: a critical node has positive period in the critical
  pattern.
* `Matrix.period_criticalPattern_eq_zero_iff`: a node has period `0` in the critical pattern
  exactly when it is not critical.
* `Matrix.period_criticalPattern_eq_of_reflTransGen`: two nodes joined by a walk of critical arcs
  have the same period in the critical pattern.
* `Matrix.criticalCyclicity_pos`: the critical cyclicity is positive.
* `Matrix.criticalCyclicity_mpOne` gives critical cyclicity one for the max-plus identity.
* `Matrix.period_mpPattern_dvd_criticalCyclicity` shows that the period of an irreducible
  finite-entry pattern divides the critical cyclicity.
* `Matrix.eventually_mpPow_period_mul_apply_self_eq_zero`: if the maximum cycle mean is `0`, the
  diagonal entry of `mpPow A (ρ * m)` at a critical node of period `ρ` is `0` for all large `m`.
* `Matrix.criticalCyclicity_dvd`: every eventual period of the max-plus powers is a multiple of
  the critical cyclicity.

## References

* F. Baccelli, G. Cohen, G. J. Olsder and J.-P. Quadrat, *Synchronization and Linearity: An
  Algebra for Discrete Event Systems*, Wiley, 1992, Definition 3.94, p. 143, and the proof of
  Theorem 3.112, p. 151.
* J. van der Woude and G. J. Olsder, On a proof of the general version of the spectral theorem in
  max-plus algebra, *Proceedings of the 44th IEEE Conference on Decision and Control*, 2005,
  §IV.B, p. 7805, Lemma 4.2, p. 7806, and Proposition 7.1, p. 7808.
-/

public section

open Filter Finset Relation

namespace Matrix

variable {n R : Type*}

section Pattern

variable [AddCommMonoid R] [LE R]

open Classical in
/-- The critical pattern of a max-plus matrix: the real `0/1` matrix with `1` at the critical arcs
and `0` elsewhere. Its powers record the walks of the critical graph
(`Matrix.pow_criticalPattern_apply_pos_iff`). -/
noncomputable def criticalPattern (A : Matrix n n (WithBot R)) : Matrix n n ℝ :=
  of fun i j ↦ if A.IsCriticalArc i j then 1 else 0

variable {A : Matrix n n (WithBot R)}

open Classical in
/-- Unfolds `Matrix.criticalPattern`. -/
theorem criticalPattern_apply (i j : n) :
    criticalPattern A i j = if A.IsCriticalArc i j then 1 else 0 :=
  (rfl)

/-- The critical pattern is entrywise nonnegative. -/
theorem criticalPattern_apply_nonneg (A : Matrix n n (WithBot R)) (i j : n) :
    0 ≤ criticalPattern A i j := by
  classical
  rw [criticalPattern_apply]
  split_ifs <;> norm_num

/-- An entry of the critical pattern is positive exactly at a critical arc. -/
theorem criticalPattern_apply_pos_iff {i j : n} :
    0 < criticalPattern A i j ↔ A.IsCriticalArc i j := by
  classical
  rw [criticalPattern_apply]
  split_ifs with h <;> simp [h]

variable [Fintype n] [DecidableEq n]

/-- The entry `(i, j)` of the `k`-th power of the critical pattern is positive if and only if some
walk of length `k` from `i` to `j` consists of critical arcs. -/
theorem pow_criticalPattern_apply_pos_iff {k : ℕ} {i j : n} :
    0 < (criticalPattern A ^ k) i j ↔ ∃ w : Fin (k + 1) → n, w 0 = i ∧ w (Fin.last k) = j ∧
      ∀ t : Fin k, A.IsCriticalArc (w t.castSucc) (w t.succ) := by
  simp only [pow_apply_pos_iff_exists_walk (criticalPattern_apply_nonneg A),
    criticalPattern_apply_pos_iff]

/-- A walk of critical arcs of positive length starts at a critical node. -/
theorem isCriticalNode_of_pow_criticalPattern_apply_pos {k : ℕ} {i j : n} (hk : k ≠ 0)
    (h : 0 < (A.criticalPattern ^ k) i j) : A.IsCriticalNode i := by
  obtain ⟨w, rfl, -, hw⟩ := pow_criticalPattern_apply_pos_iff.mp h
  exact isCriticalNode_iff.mpr ⟨_, by simpa using hw ⟨0, Nat.pos_of_ne_zero hk⟩⟩

/-- The return lengths of a node `i` in the critical pattern are the lengths of the closed walks
of critical arcs through `i`; so `(criticalPattern A).period i` is the gcd of those lengths. -/
theorem succ_mem_returnLengths_criticalPattern_iff {k : ℕ} {i : n} :
    k + 1 ∈ (criticalPattern A).returnLengths i ↔
      ∃ c : Fin (k + 1) → n, c 0 = i ∧ ∀ t, A.IsCriticalArc (c t) (c (t + 1)) := by
  simp only [succ_mem_returnLengths_iff (criticalPattern_apply_nonneg A),
    criticalPattern_apply_pos_iff]

/-- A critical node has positive period in the critical pattern: a critical closed walk through it
consists of critical arcs. -/
theorem period_criticalPattern_pos {i : n} (hi : A.IsCriticalNode i) :
    0 < (criticalPattern A).period i := by
  obtain ⟨k, c, hc, t, rfl⟩ := isCriticalNode_iff_exists_isCriticalCycle.mp hi
  exact period_pos_iff.mpr ⟨k + 1, succ_mem_returnLengths_criticalPattern_iff.mpr
    ⟨fun s ↦ c (s + t), by simp,
      fun s ↦ isCriticalArc_iff.mpr ⟨k, c, hc, s + t, rfl, by rw [add_right_comm]⟩⟩⟩

/-- A node has period `0` in the critical pattern exactly when it is not critical: a closed walk
of critical arcs through a node makes it critical. -/
@[simp]
theorem period_criticalPattern_eq_zero_iff {i : n} :
    (criticalPattern A).period i = 0 ↔ ¬A.IsCriticalNode i := by
  refine ⟨fun h hi ↦ (period_criticalPattern_pos hi).ne' h, fun hi ↦ ?_⟩
  refine period_eq_zero_iff.mpr (Set.eq_empty_of_forall_notMem fun k hk ↦ ?_)
  obtain ⟨hk0, hpos⟩ := mem_returnLengths.mp hk
  exact hi (isCriticalNode_of_pow_criticalPattern_apply_pos hk0.ne' hpos)

/-- Two nodes joined by a walk of critical arcs have the same period in the critical pattern:
the period is constant on the strongly connected components of the critical graph. -/
theorem period_criticalPattern_eq_of_reflTransGen {i j : n}
    (h : ReflTransGen A.IsCriticalArc i j) :
    (criticalPattern A).period i = (criticalPattern A).period j := by
  have hpos {i j : n} (h : ReflTransGen A.IsCriticalArc i j) :
      ∃ k, 0 < (criticalPattern A ^ k) i j :=
    (leadsTo_iff_exists_pow_apply_pos (criticalPattern_apply_nonneg A)).mp
      (leadsTo_iff_reflTransGen_pos.mpr
        (ReflTransGen.mono (fun _ _ ↦ criticalPattern_apply_pos_iff.mpr) _ _ h))
  obtain ⟨a, ha⟩ := hpos h
  obtain ⟨b, hb⟩ := hpos (reflTransGen_isCriticalArc_comm.mp h)
  exact period_eq_period_of_pow_pos (criticalPattern_apply_nonneg A) ha hb

open Classical in
/-- The critical cyclicity of a max-plus matrix: the lcm over the critical nodes `i` of the period
of `i` in the critical pattern. It is `1` when there is no critical node. -/
noncomputable def criticalCyclicity (A : Matrix n n (WithBot R)) : ℕ :=
  (univ.filter A.IsCriticalNode).lcm fun i ↦ (criticalPattern A).period i

open Classical in
/-- Unfolds `Matrix.criticalCyclicity`. -/
theorem criticalCyclicity_def :
    criticalCyclicity A =
      (univ.filter A.IsCriticalNode).lcm fun i ↦ (criticalPattern A).period i :=
  (rfl)

/-- The critical cyclicity divides `p` exactly when the period in the critical pattern of every
critical node does. -/
theorem criticalCyclicity_dvd_iff {p : ℕ} :
    criticalCyclicity A ∣ p ↔ ∀ i, A.IsCriticalNode i → (criticalPattern A).period i ∣ p := by
  classical
  simp [criticalCyclicity_def, Finset.lcm_dvd_iff]

/-- The period in the critical pattern of a critical node divides the critical cyclicity. -/
theorem period_criticalPattern_dvd_criticalCyclicity {i : n} (hi : A.IsCriticalNode i) :
    (criticalPattern A).period i ∣ criticalCyclicity A :=
  criticalCyclicity_dvd_iff.mp dvd_rfl i hi

/-- The critical cyclicity is positive. -/
theorem criticalCyclicity_pos : 0 < criticalCyclicity A := by
  classical
  rw [Nat.pos_iff_ne_zero, criticalCyclicity_def, Ne, Finset.lcm_eq_zero_iff]
  rintro ⟨i, hi, h0⟩
  exact (period_criticalPattern_pos (mem_filter.mp hi).2).ne' h0

/-- Without critical nodes the critical cyclicity is `1`. -/
theorem criticalCyclicity_eq_one_of_forall_not_isCriticalNode (h : ∀ i, ¬A.IsCriticalNode i) :
    criticalCyclicity A = 1 := by
  classical
  simp [criticalCyclicity_def, h]

end Pattern

/-- The max-plus identity has critical cyclicity one, including on the empty index set. -/
@[simp]
theorem criticalCyclicity_mpOne [AddCommMonoid R] [Preorder R] [Fintype n] [DecidableEq n] :
    (mpOne : Matrix n n (WithBot R)).criticalCyclicity = 1 := by
  refine Nat.dvd_one.mp (criticalCyclicity_dvd_iff.mpr fun i _ ↦ ?_)
  rw [period_eq_one_of_pos (criticalPattern_apply_pos_iff.mpr (isCriticalArc_mpOne_iff.mpr rfl))]

section Period

variable [AddCommMonoid R] [LinearOrder R] [Fintype n] [DecidableEq n]
variable {A : Matrix n n (WithBot R)}

/-- At every index the period of the finite-entry pattern divides the critical pattern period,
since every critical arc has finite weight. -/
theorem period_mpPattern_dvd_period_criticalPattern (A : Matrix n n (WithBot R)) (i : n) :
    A.mpPattern.period i ∣ A.criticalPattern.period i := by
  rw [period_def, period_def]
  refine Nat.setGcd_mono fun k hk ↦ ?_
  obtain ⟨hk, h⟩ := mem_returnLengths.mp hk
  obtain ⟨w, hw, hw', hc⟩ := pow_criticalPattern_apply_pos_iff.mp h
  exact mem_returnLengths.mpr ⟨hk, (pow_apply_pos_iff_exists_walk A.mpPattern_apply_nonneg).mpr
    ⟨w, hw, hw', fun t ↦ (A.mpPattern_apply_pos_iff _ _).mpr (hc t).apply_ne_bot⟩⟩

/-- At a critical node the finite-entry period divides the critical cyclicity, even if
the finite-entry pattern is reducible. -/
theorem period_mpPattern_dvd_criticalCyclicity_of_isCriticalNode {i : n} (hi : A.IsCriticalNode i) :
    A.mpPattern.period i ∣ A.criticalCyclicity :=
  (A.period_mpPattern_dvd_period_criticalPattern i).trans
    (period_criticalPattern_dvd_criticalCyclicity hi)

end Period

section Translate

variable [AddCommMonoid R] [PartialOrder R] [IsOrderedCancelAddMonoid R]
variable {A : Matrix n n (WithBot R)}

/-- Adding a finite constant to every entry keeps the critical pattern. -/
@[simp]
theorem criticalPattern_map_add (a : R) :
    criticalPattern (A.map (· + (a : WithBot R))) = criticalPattern A := by
  classical
  ext i j
  simp [criticalPattern_apply]

/-- Adding a finite constant to every entry keeps the critical cyclicity. -/
@[simp]
theorem criticalCyclicity_map_add [Fintype n] [DecidableEq n] (a : R) :
    criticalCyclicity (A.map (· + (a : WithBot R))) = criticalCyclicity A := by
  classical
  simp [criticalCyclicity_def]

end Translate

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype n] [DecidableEq n]
variable {A : Matrix n n (WithBot R)}

/-- For an irreducible pattern of finite entries, its common period divides the critical
cyclicity (van der Woude and Olsder, Lemma 4.2 and Proposition 7.1). -/
theorem period_mpPattern_dvd_criticalCyclicity (hA : A.mpPattern.IsIrreducible) (i : n) :
    A.mpPattern.period i ∣ A.criticalCyclicity := by
  have : Nonempty n := ⟨i⟩
  obtain ⟨s, hs⟩ :=
    exists_isCriticalNode_iff_cycleMeans_nonempty.mpr (cycleMeans_nonempty_of_isIrreducible hA)
  rw [period_eq_period_of_isIrreducible hA i s]
  exact period_mpPattern_dvd_criticalCyclicity_of_isCriticalNode hs

/-- When the maximum cycle mean is zero, a length-`k` walk of critical arcs exists from
`i` to `j` exactly when the maximum weight of a length-`k` walk from `i` to `j` and some return
weight sum to a nonnegative number. Every index admits a length-zero walk to itself. -/
theorem pow_criticalPattern_apply_pos_iff_exists_mpPow_add_mpPow_nonneg
    (h0 : IsGreatest A.cycleMeans 0) {k : ℕ} {i j : n} :
    0 < (A.criticalPattern ^ k) i j ↔ ∃ l, 0 ≤ A.mpPow k i j + A.mpPow l j i := by
  constructor
  · intro h
    obtain ⟨w, rfl, rfl, hw⟩ := pow_criticalPattern_apply_pos_iff.mp h
    cases k with
    | zero => exact ⟨0, by simp⟩
    | succ k =>
      have hi := isCriticalNode_of_pow_criticalPattern_apply_pos (Nat.succ_ne_zero k) h
      have heq := walkWeight_add_kleenePlus_eq_of_isCriticalArc h0 (w 0) w hw
      rw [(kleenePlus_apply_self_eq_zero_iff h0 _).mpr hi] at heq
      obtain ⟨l, -, -, v, hv, hv', hwt⟩ := A.exists_walkWeight_eq_kleenePlus (w (Fin.last _)) (w 0)
      refine ⟨l, heq.ge.trans (add_le_add ?_ ?_)⟩
      · rw [mpPow_apply]
        exact Finset.le_sup (by simp)
      · rw [← hwt, mpPow_apply]
        exact Finset.le_sup (by simp [hv, hv'])
  · rintro ⟨l, hl⟩
    have hnn := A.criticalPattern_apply_nonneg
    induction k generalizing j l with
    | zero =>
      by_cases hij : i = j
      · simp [hij]
      · simp [hij] at hl
    | succ k ih =>
      rw [mpPow_succ, mpMul_apply, WithBot.finset_sup_add,
        Finset.le_sup_iff (by simp : (⊥ : WithBot R) < 0)] at hl
      obtain ⟨u, -, hu⟩ := hl
      -- Split at the last arc u → j. The prefix i → u closes via that arc and the return
      -- j → i (length 1 + l). The arc closes via the return and the prefix (length l + k).
      rw [pow_succ]
      refine mul_apply_pos_of_pos (pow_apply_nonneg hnn k) hnn (j := u)
        (ih (l := 1 + l) ?_) (criticalPattern_apply_pos_iff.mpr
          (isCriticalArc_of_apply_add_mpPow_nonneg h0.2 (l := l + k) ?_))
      · calc
          0 ≤ A.mpPow k i u + A u j + A.mpPow l j i := hu
          _ = A.mpPow k i u + (A u j + A.mpPow l j i) := add_assoc ..
          _ ≤ A.mpPow k i u + A.mpPow (1 + l) u i := by
            refine add_le_add le_rfl ?_
            simpa only [mpPow_one] using A.mpPow_apply_add_mpPow_apply_le 1 l u j i
      · calc
          0 ≤ A.mpPow k i u + A u j + A.mpPow l j i := hu
          _ = A u j + (A.mpPow l j i + A.mpPow k i u) := by ac_rfl
          _ ≤ A u j + A.mpPow (l + k) j u :=
            add_le_add le_rfl (A.mpPow_apply_add_mpPow_apply_le l k j i u)

/-- If the maximum cycle mean is `0` and `i` is a critical node of period `ρ` in the critical
pattern, the diagonal entry of `mpPow A (ρ * m)` at `i` is `0` for all large `m`: closed walks of
critical arcs at `i` of every large length divisible by `ρ` exist, and they have weight `0`. -/
theorem eventually_mpPow_period_mul_apply_self_eq_zero (h0 : IsGreatest A.cycleMeans 0) {i : n}
    (hi : A.IsCriticalNode i) :
    ∀ᶠ m in atTop, mpPow A ((criticalPattern A).period i * m) i i = 0 := by
  have hρ := period_criticalPattern_pos hi
  filter_upwards [eventually_pos_pow_period_mul_apply_self (criticalPattern_apply_nonneg A) i,
    eventually_ge_atTop 1] with m hm hm1
  obtain ⟨w, hw0, hwl, hw⟩ := pow_criticalPattern_apply_pos_iff.mp hm
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_one.mpr (Nat.mul_pos hρ hm1)
  refine le_antisymm (hK ▸ mpPow_succ_apply_self_nonpos h0.2 K i) ?_
  -- The walk `w` of critical arcs has the weight `0` of the walk of length `0` at `i`.
  have hzero : A.walkWeight w = 0 := by
    simpa using walkWeight_eq_of_isCriticalArc h0 w (fun _ : Fin 1 ↦ i) hw0 hwl hw Fin.elim0
  rw [← hzero, mpPow_apply]
  exact Finset.le_sup (by simp [hw0, hwl])

/-- The normalized case of `Matrix.criticalCyclicity_dvd`, at one critical node. -/
private theorem period_criticalPattern_dvd_of_eventually (h0 : IsGreatest A.cycleMeans 0) {i : n}
    (hi : A.IsCriticalNode i) {p : ℕ} {μ : R}
    (h : ∀ᶠ k in atTop, mpPow A (k + p) i i = mpPow A k i i + ↑(p • μ)) :
    (criticalPattern A).period i ∣ p := by
  set ρ := (criticalPattern A).period i
  have hρ : 0 < ρ := period_criticalPattern_pos hi
  rcases p.eq_zero_or_pos with rfl | hp
  · exact dvd_zero ρ
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  -- Iterating the hypothesis `r` times.
  have hiter (k : ℕ) (hk : N ≤ k) (r : ℕ) :
      mpPow A (k + r * p) i i = mpPow A k i i + ↑((r * p) • μ) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.succ_mul, ← add_assoc, hN _ (by lia), ih]
      simp [add_assoc, add_mul]
  obtain ⟨M, hM⟩ := eventually_atTop.mp (eventually_mpPow_period_mul_apply_self_eq_zero h0 hi)
  set m := max M N
  have hmN : N ≤ ρ * m := (le_max_right M N).trans (Nat.le_mul_of_pos_left m hρ)
  have hm0 : mpPow A (ρ * m) i i = 0 := hM m (le_max_left M N)
  -- Comparing the diagonal entries at the lengths `ρ * m` and `ρ * (m + p)` gives `μ = 0`.
  have hμ : μ = 0 := by
    have h1 := hiter (ρ * m) hmN ρ
    rw [← mul_add, hM (m + p) (by lia), hm0] at h1
    simpa [hρ.ne', hp.ne'] using h1
  -- A closed walk at `i` of length `ρ * m + p` and weight `0` is critical.
  obtain ⟨K, hK⟩ := Nat.exists_eq_add_one.mpr (Nat.add_pos_right (ρ * m) hp)
  have hw : mpPow A (K + 1) i i = 0 := by
    rw [← hK, hN _ hmN, hm0, hμ]
    simp
  obtain ⟨c, hc0, hcw⟩ := A.exists_cycleWeight_eq_mpPow_apply_self K i
  have hcrit : A.IsCriticalCycle c :=
    (isCriticalCycle_iff_cycleWeight_eq_zero h0 c).mpr (hcw.trans hw)
  have hdvd := period_dvd_of_mem_returnLengths
    (succ_mem_returnLengths_criticalPattern_iff.mpr
      ⟨c, hc0, fun t ↦ isCriticalArc_iff.mpr ⟨K, c, hcrit, t, rfl, rfl⟩⟩)
  rw [← hK] at hdvd
  exact (Nat.dvd_add_right (dvd_mul_right ρ m)).mp hdvd

/-- **Every eventual period is a multiple of the critical cyclicity.** If
`mpPow A (k + p) = p • μ + mpPow A k` entrywise for all large `k`, for some `μ`, then the critical
cyclicity of `A` divides `p`. The matrix need not be irreducible. -/
theorem criticalCyclicity_dvd {p : ℕ} {μ : R}
    (h : ∀ᶠ k in atTop, mpPow A (k + p) = (mpPow A k).map (· + ((p • μ : R) : WithBot R))) :
    criticalCyclicity A ∣ p := by
  refine criticalCyclicity_dvd_iff.mpr fun i hi ↦ ?_
  obtain ⟨k, c, hc, -⟩ := isCriticalNode_iff_exists_isCriticalCycle.mp hi
  obtain ⟨ν, hν, -⟩ := hc.exists_isGreatest_cycleMeans
  -- Normalize: subtracting `ν` keeps the critical pattern and turns `μ` into `μ - ν`.
  rw [← criticalPattern_map_add (-ν)]
  refine period_criticalPattern_dvd_of_eventually (isGreatest_cycleMeans_map_add_neg hν)
    ((isCriticalNode_map_add_iff _).mpr hi) (μ := μ - ν) ?_
  filter_upwards [h] with k hk
  rw [mpPow_map_add, mpPow_map_add, map_apply, map_apply, hk, map_apply]
  simp only [← WithBot.coe_nsmul, add_assoc, ← WithBot.coe_add]
  congr 2
  module

end Matrix
